/*
 *
 *    Copyright (c) 2025-2026 Project CHIP Authors
 *
 *    Licensed under the Apache License, Version 2.0 (the "License");
 *    you may not use this file except in compliance with the License.
 *    You may obtain a copy of the License at
 *
 *        http://www.apache.org/licenses/LICENSE-2.0
 *
 *    Unless required by applicable law or agreed to in writing, software
 *    distributed under the License is distributed on an "AS IS" BASIS,
 *    WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 *    See the License for the specific language governing permissions and
 *    limitations under the License.
 */

//! A Linux-specific mDNS implementation based on Avahi.
//!
//! Requires the Avahi daemon to be installed and running.

use core::future::Future;
use core::pin::pin;

use std::collections::{HashMap, HashSet, VecDeque};
use std::io::Write as _;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};

use futures_lite::{Stream, StreamExt};

use zbus::names::UniqueName;
use zbus::proxy::OwnerChangedStream;
use zbus::zvariant::{ObjectPath, OwnedObjectPath};
use zbus::{message, Connection, MatchRule, MessageStream, Proxy};

use crate::error::{Error, ErrorCode};
use crate::network::mdns::{serve_resolve_slots, DottedName, MdnsRemoteService, MAX_RESOLVES};
use crate::network::{MatterLocalService, MatterRemoteService};
use crate::utils::futures::{join, select, select3, select4, Coalesce, Either, Either3};
use crate::utils::storage;
use crate::utils::sync::MultiSignal;
use crate::utils::timers::{Duration, Timer};
use crate::utils::zbus_proxies::avahi::entry_group::EntryGroupProxy;
use crate::utils::zbus_proxies::avahi::record_browser::RecordBrowserProxy;
use crate::utils::zbus_proxies::avahi::server2::Server2Proxy;
use crate::utils::zbus_proxies::avahi::service_browser::ServiceBrowserProxy;
use crate::utils::zbus_proxies::avahi::service_resolver::{Found, ServiceResolverProxy};
use crate::MdnsResponder;
use crate::TransportHost;

/// Frees an Avahi browser or resolver (they are all freed alike) even if the future
/// that owns it is cancelled (dropped) mid-loop, or fails - otherwise the browser
/// leaks on the daemon.
///
/// The normal path calls [`BrowserGuard::free`], releasing the browser
/// asynchronously and disarming the guard. Only a cancellation or an error leaves
/// it armed, in which case `Drop` frees it with a **blocking** call. That call
/// does not wait for the reply: the other signal streams of the connection are
/// not read while it blocks, so a reply could be held up behind them (see
/// [`QueuingStream`]). (The same `block_on`-in-`Drop` idiom is used for D-Bus
/// cleanup elsewhere in the crate, e.g. the NetworkManager and wpa_supplicant
/// controllers.)
///
/// The signal streams of the browser must be dropped before it is freed, so a
/// guard is created before them.
struct BrowserGuard<'b> {
    browser: &'b Proxy<'b>,
    armed: bool,
}

impl<'b> BrowserGuard<'b> {
    fn new(browser: &'b Proxy<'b>) -> Self {
        Self {
            browser,
            armed: true,
        }
    }

    /// Free the browser asynchronously (the non-cancelled path) and disarm the
    /// blocking `Drop` fallback.
    async fn free(mut self) {
        self.armed = false;
        if let Err(e) = self.browser.call_method("Free", &()).await {
            warn!("Failed to free Avahi browser: {:?}", e);
        }
    }
}

impl Drop for BrowserGuard<'_> {
    fn drop(&mut self) {
        if self.armed {
            // Reached only if the future was cancelled or failed before `free` was called.
            let _ = futures_lite::future::block_on(self.browser.call_noreply("Free", &()));
        }
    }
}

/// A signal stream which keeps being read while other calls on its connection
/// are awaited, queueing what arrives meanwhile.
///
/// zbus stops reading a connection while one of its signal streams holds 64
/// unread messages, so a reply arriving after them is never read. A browser
/// signals all the instances it knows at once, and these can be more.
///
/// Only the items `keep` accepts are queued or returned, and at most
/// [`MAX_QUEUED_ITEMS`] of them are queued; more are dropped.
struct QueuingStream<S: Stream, K> {
    stream: S,
    keep: K,
    queued: VecDeque<S::Item>,
    /// Whether an item has been dropped, so as to warn only once
    dropped: bool,
}

impl<S, K> QueuingStream<S, K>
where
    S: Stream + Unpin,
    K: FnMut(&S::Item) -> bool,
{
    fn new(stream: S, keep: K) -> Self {
        Self {
            stream,
            keep,
            queued: VecDeque::new(),
            dropped: false,
        }
    }

    /// The next item: a queued one, or else the next one to arrive.
    async fn next(&mut self) -> Option<S::Item> {
        if let Some(item) = self.queued.pop_front() {
            return Some(item);
        }

        loop {
            let item = self.stream.next().await?;

            if (self.keep)(&item) {
                break Some(item);
            }
        }
    }

    /// Await `fut`, queueing the items which arrive meanwhile.
    async fn queue_during<F: Future>(&mut self, fut: F) -> F::Output {
        let mut fut = pin!(fut);

        loop {
            match select(&mut fut, self.stream.next()).await {
                Either::First(output) => break output,
                Either::Second(Some(item)) => {
                    if !(self.keep)(&item) {
                        continue;
                    }

                    if self.queued.len() < MAX_QUEUED_ITEMS {
                        self.queued.push_back(item);
                    } else if !self.dropped {
                        self.dropped = true;
                        warn!("Too many Avahi browse results to queue: dropping those beyond {MAX_QUEUED_ITEMS}");
                    }
                }
                Either::Second(None) => break fut.await,
            }
        }
    }
}

/// The outcome of the service resolvers of a connection, by their paths: the service, or
/// `None` if it was not found.
///
/// Avahi 0.8 as released looks from when a resolver is prepared, not from when it is
/// started, and signals a service it has in its cache only once. So the signal could come
/// before we listen for the path of that resolver. That is why there is one listener for
/// all resolvers, which is there before them.
struct ResolverSignals(MultiSignal<VecDeque<(OwnedObjectPath, Option<ResolvedService>)>>);

impl ResolverSignals {
    const fn new() -> Self {
        Self(MultiSignal::new(VecDeque::new()))
    }

    /// Listen to the Avahi there is now. Anybody on the bus can send us a signal, so this
    /// goes by the unique name of its connection: `zbus` does not check a well-known one.
    async fn subscribe(connection: &Connection) -> Result<Listener, Error> {
        let avahi = Server2Proxy::new(connection).await?;
        let owners = avahi.inner().receive_owner_changed().await?;

        // Any call will do. It starts Avahi if need be.
        let reply = avahi.inner().call_method("GetVersionString", &()).await?;
        let owner = reply.header().sender().map(|name| name.to_owned());
        let owner = owner.ok_or(ErrorCode::MdnsError)?;

        let rule = MatchRule::builder()
            .msg_type(message::Type::Signal)
            .sender(owner.clone())?
            .interface("org.freedesktop.Avahi.ServiceResolver")?
            .build();

        Ok(Listener {
            signals: MessageStream::for_match_rule(rule, connection, None).await?,
            owners,
            owner,
        })
    }

    /// Notes what the resolvers signal. Reads the signals all the time, as a stream that is
    /// not read holds up the connection (see [`QueuingStream`]).
    ///
    /// Ends when Avahi restarts, which then knows nothing of our resolvers and services.
    async fn run(&self, listener: Listener) -> Result<(), Error> {
        let Listener {
            mut signals,
            mut owners,
            owner,
        } = listener;

        loop {
            let message = match select(signals.next(), owners.next()).await {
                Either::First(Some(message)) => message?,
                Either::Second(Some(Some(now))) if now == owner => continue,
                _ => {
                    warn!("Avahi restarted or went away");
                    return Err(ErrorCode::MdnsError.into());
                }
            };

            let Some(path) = message.header().path().map(|path| path.to_owned()) else {
                continue;
            };

            // Anything but `Found` is a failure.
            let resolved = Found::from_message(message).and_then(|found| {
                let args = found.args().ok()?;

                Some(ResolvedService {
                    name: args.name.to_string(),
                    host: args.host.to_string(),
                    interface: args.interface,
                    ips: vec![args.address.parse().ok()?],
                    port: args.port,
                    txt: args.txt.clone(),
                })
            });

            self.note(path.into(), resolved);
        }
    }

    fn note(&self, path: OwnedObjectPath, resolved: Option<ResolvedService>) {
        self.0.modify(|outcomes| {
            // What a resolver says last is what holds
            outcomes.retain(|(of, _)| *of != path);

            // Some may be left of resolvers which signalled just as they were freed
            if outcomes.len() == MAX_RESOLVER_OUTCOMES {
                outcomes.pop_front();
            }

            outcomes.push_back((path, resolved));

            (true, ())
        });
    }

    /// Wait for the outcome of the resolver with this path.
    async fn wait(&self, path: &OwnedObjectPath) -> Option<ResolvedService> {
        self.0
            .wait(|outcomes| {
                let index = outcomes.iter().position(|(of, _)| of == path)?;

                outcomes.remove(index).map(|(_, resolved)| resolved)
            })
            .await
    }

    fn forget(&self, path: &OwnedObjectPath) {
        self.0.modify(|outcomes| {
            outcomes.retain(|(of, _)| of != path);

            (false, ())
        });
    }
}

/// What [`ResolverSignals`] listens to.
struct Listener {
    signals: MessageStream,
    owners: OwnerChangedStream<'static>,
    /// The connection of Avahi
    owner: UniqueName<'static>,
}

/// Avahi constant for "any interface"
const AVAHI_IF_UNSPEC: i32 = -1;
/// Avahi constant for "any protocol" (IPv4 or IPv6)
const AVAHI_PROTO_UNSPEC: i32 = -1;
/// Avahi constant for IPv4
const AVAHI_PROTO_INET: i32 = 0;
/// Avahi constant for IPv6
const AVAHI_PROTO_INET6: i32 = 1;

/// How long (ms) to wait before looking for a service again.
const RESOLVE_PAUSE_MS: u64 = 250;
/// The most outcomes of resolvers to keep: one for each there can be, of two per slot, and
/// as many again.
const MAX_RESOLVER_OUTCOMES: usize = 4 * MAX_RESOLVES;
/// After how many failures in a row a resolve takes Avahi to be out of order.
const MAX_RESOLVE_FAILURES: usize = 3;

/// The `IN` DNS class.
const DNS_CLASS_IN: u16 = 1;
/// The `A` DNS record type.
const DNS_TYPE_A: u16 = 1;
/// The `AAAA` DNS record type.
const DNS_TYPE_AAAA: u16 = 28;

/// The most addresses to take of one host. Whoever answers for it can claim any number,
/// and to read them all would hold up the resolve.
const MAX_HOST_ADDRS: usize = 16;
/// Upper bound (ms) on reading a host's addresses from Avahi's cache, in case
/// the daemon never signals the end of it.
const HOST_ADDRS_TIMEOUT_MS: u64 = 500;

/// Interval (ms) at which a running browse re-checks whether it is still in
/// flight (first match consumed, or caller timed out / dropped).
const BROWSE_POLL_INTERVAL_MS: u64 = 250;

/// The most browse results a [`QueuingStream`] queues.
const MAX_QUEUED_ITEMS: usize = 64;

/// An mDNS implementation for Matter utilizing the Avahi daemon over DBus.
pub struct AvahiMdns {
    services: HashMap<MatterLocalService, OwnedObjectPath>,
    connection: Connection,
}

impl AvahiMdns {
    /// Create a new instance of the Avahi mDNS implementation.
    pub fn new(connection: Connection) -> Self {
        Self {
            services: HashMap::new(),
            connection,
        }
    }

    /// Run the mDNS responder + querier.
    ///
    /// # Arguments
    /// - `matter`: A reference to the Matter instance to get mDNS services from.
    pub async fn run(&mut self, node: &dyn TransportHost) -> Result<(), Error> {
        let connection = self.connection.clone();

        // Before the first resolve, see `ResolverSignals`.
        let signals = ResolverSignals::new();
        let mut listen = pin!(signals.run(ResolverSignals::subscribe(&connection).await?));

        let responder = node.transport().mdns_responder();
        let mut respond = pin!(self.run_respond(node));
        let mut resolve = pin!(serve_resolve_slots(|slot| Self::run_resolve(
            node,
            &responder,
            &connection,
            &signals,
            slot
        )));
        let mut browse = pin!(Self::run_browse(node, &responder, &connection));

        select4(&mut listen, &mut respond, &mut resolve, &mut browse)
            .coalesce()
            .await
    }

    /// Publish the local Matter services and keep them in sync with the stack.
    async fn run_respond(&mut self, node: &dyn TransportHost) -> Result<(), Error> {
        {
            let avahi = Server2Proxy::new(&self.connection).await?;
            info!("Avahi API version: {}", avahi.get_apiversion().await?);
        }

        loop {
            node.transport().wait_mdns().await;

            let mut services = HashSet::new();
            node.mdns_services(&mut |service| {
                services.insert(service);

                Ok(())
            })?;

            info!("mDNS services changed, updating...");

            self.update_services(node, &services).await?;

            info!("mDNS services updated");
        }
    }

    /// Service the operational-resolve requests in `slot` via Avahi over DBus. All slots
    /// are served side by side.
    async fn run_resolve(
        node: &dyn TransportHost,
        responder: &MdnsResponder<'_>,
        connection: &Connection,
        signals: &ResolverSignals,
        slot: usize,
    ) -> Result<(), Error> {
        loop {
            let service = responder.wait_resolve_request_in(slot).await;

            // A resolver keeps to the interface and the protocol on which it first hears of
            // the service. There is one for each protocol, so what somebody else says on one
            // does not hide the service on the other.
            let resolve = |protocol| {
                Self::resolve_over(
                    node, responder, connection, signals, slot, &service, protocol,
                )
            };
            let (ipv6, ipv4) = join(resolve(AVAHI_PROTO_INET6), resolve(AVAHI_PROTO_INET)).await;

            // One is enough
            ipv6.or(ipv4)?;
        }
    }

    /// Look for `service` over `protocol` for as long as the request in `slot` is in
    /// flight. Fails only if Avahi does so repeatedly, as that may pass, and other
    /// resolves are not to end with this one.
    async fn resolve_over(
        node: &dyn TransportHost,
        responder: &MdnsResponder<'_>,
        connection: &Connection,
        signals: &ResolverSignals,
        slot: usize,
        service: &MatterRemoteService,
        protocol: i32,
    ) -> Result<(), Error> {
        let mut failures = 0;

        while responder.resolve_in_flight_in(slot) {
            let looked = Self::look_over(
                node, responder, connection, signals, slot, service, protocol,
            )
            .await;

            if let Err(e) = looked {
                failures += 1;

                if failures == MAX_RESOLVE_FAILURES {
                    return Err(e);
                }

                warn!("Avahi resolve failed: {:?}", e);
            } else {
                failures = 0;
            }

            let pause = pin!(Timer::after(Duration::from_millis(RESOLVE_PAUSE_MS)));
            select(pin!(responder.wait_resolve_end_in(slot)), pause).await;
        }

        Ok(())
    }

    /// Look for `service` once, and deposit what is found.
    ///
    /// This uses a `ServiceResolver` for the name of the service. It asks the network at
    /// once and then again, and also hears of a service that turns up while it runs, e.g. a
    /// device that has just joined its Thread network. After ~5 s it gives up. Unlike the
    /// `ResolveService` call it can be freed before, so it holds up nothing when nobody
    /// waits for the answer any more.
    ///
    /// A browser would signal every service of its type there is. Anybody on the network
    /// can make these thousands, for each resolve in flight.
    async fn look_over(
        node: &dyn TransportHost,
        responder: &MdnsResponder<'_>,
        connection: &Connection,
        signals: &ResolverSignals,
        slot: usize,
        service: &MatterRemoteService,
        protocol: i32,
    ) -> Result<(), Error> {
        // The full instance name to deposit under, and the label Avahi knows it by
        // (e.g. `<compressed-fabric>-<node-id>`).
        let mut name_buf: storage::String<128> = storage::String::new();
        service.instance_name(&mut name_buf);
        let label = name_buf.split('.').next().unwrap_or(name_buf.as_str());

        let avahi = Server2Proxy::new(connection).await?;
        let resolver_path = avahi
            .service_resolver_prepare(
                AVAHI_IF_UNSPEC,
                protocol,
                label,
                service.service_type(),
                "",
                AVAHI_PROTO_UNSPEC,
                0,
            )
            .await?;
        let resolver = ServiceResolverProxy::builder(connection)
            .path(resolver_path.clone())?
            .build()
            .await?;

        // Frees the resolver on errors and cancellation too (see `BrowserGuard`).
        let guard = BrowserGuard::new(resolver.inner());

        resolver.start().await?;

        let resolved = {
            let end = pin!(responder.wait_resolve_end_in(slot));

            match select(end, pin!(signals.wait(&resolver_path))).await {
                Either::First(()) => None,
                Either::Second(resolved) => resolved,
            }
        };

        guard.free().await;
        signals.forget(&resolver_path);

        let Some(mut resolved) = resolved else {
            return Ok(());
        };

        // All of the peer's addresses, so the transport can rank them.
        resolved.add_cached_host_addrs(connection, &avahi).await;

        debug!("Avahi resolved {}: {:?}", name_buf, resolved.ips);

        let txt_pairs = txt_pairs(&resolved.txt);
        // Deposit under the full requested instance name (the transport matches on it).
        node.transport().try_deposit_mdns_resolve(
            &MdnsRemoteService {
                instance_name: DottedName(name_buf.as_str()),
                port: Some(resolved.port),
                addrs: resolved.ips.iter().copied(),
                txt: txt_pairs.iter().copied(),
                scope_id: resolved.scope_id(),
            },
            // The Avahi daemon owns the host A/AAAA records; this backend never
            // sees the local interface addresses.
            &[],
        );

        Ok(())
    }

    /// Service commissionable-browse requests via Avahi over DBus.
    ///
    /// The filter's most-selective subtype narrows the wire query; each
    /// discovered service is resolved and deposited (the full filter + exclude
    /// checks happen in the deposit). Avahi is async over DBus, so this
    /// interleaves naturally with the Matter transport. Polls the in-flight flag
    /// so it stops as soon as the first match is consumed or the caller gives up.
    async fn run_browse(
        node: &dyn TransportHost,
        responder: &MdnsResponder<'_>,
        connection: &Connection,
    ) -> Result<(), Error> {
        loop {
            let query = responder.wait_browse_request().await;

            let mut service_type: storage::String<64> = storage::String::new();
            query.service_type(&mut service_type, false);

            let avahi = Server2Proxy::new(connection).await?;
            let browser_path = avahi
                .service_browser_prepare(AVAHI_IF_UNSPEC, AVAHI_PROTO_UNSPEC, &service_type, "", 0)
                .await?;
            let browser = ServiceBrowserProxy::builder(connection)
                .path(browser_path)?
                .build()
                .await?;

            // Frees the browser on errors and cancellation too (see `BrowserGuard`).
            let guard = BrowserGuard::new(browser.inner());

            let mut items = QueuingStream::new(browser.receive_item_new().await?, |_| true);
            items.queue_during(browser.start()).await?;

            while node.transport().mdns_browse_in_flight() {
                let tick = Timer::after(Duration::from_millis(BROWSE_POLL_INTERVAL_MS));

                let signal = match select(items.next(), tick).await {
                    Either::First(Some(signal)) => signal,
                    Either::First(None) => break, // browser stream ended
                    Either::Second(_) => continue, // re-check in-flight
                };

                let Ok(args) = signal.args() else { continue };

                if !query.needs_resolve() {
                    node.transport()
                        .try_deposit_mdns_browse(&MdnsRemoteService {
                            instance_name: DottedName(args.name),
                            port: None,
                            addrs: core::iter::empty::<IpAddr>(),
                            txt: core::iter::empty::<(&str, &str)>(),
                            scope_id: 0,
                        });
                    continue;
                }

                // A browse matches on the TXT records; the addresses come from a
                // later resolve.
                let Some(resolved) = items
                    .queue_during(resolve_browsed(
                        &avahi,
                        args.interface,
                        args.protocol,
                        args.name,
                        args.type_,
                        args.domain,
                    ))
                    .await
                else {
                    continue;
                };

                let txt_pairs = txt_pairs(&resolved.txt);
                node.transport()
                    .try_deposit_mdns_browse(&MdnsRemoteService {
                        instance_name: DottedName(&resolved.name),
                        port: Some(resolved.port),
                        addrs: resolved.ips.iter().copied(),
                        txt: txt_pairs.iter().copied(),
                        scope_id: resolved.scope_id(),
                    });
            }

            // Unread items could hold up the reply to `Free`
            drop(items);
            guard.free().await;
        }
    }

    async fn update_services(
        &mut self,
        node: &dyn TransportHost,
        services: &HashSet<MatterLocalService>,
    ) -> Result<(), Error> {
        for service in services {
            if !self.services.contains_key(service) {
                info!("Registering mDNS service: {:?}", service);
                let path = self.register(node, service).await?;
                self.services.insert(service.clone(), path);
            }
        }

        loop {
            let removed = self
                .services
                .iter()
                .find(|(service, _)| !services.contains(service));

            if let Some((service, path)) = removed {
                info!("Deregistering mDNS service: {:?}", service);
                self.deregister(path.as_ref()).await?;
                self.services.remove(&service.clone());
            } else {
                break;
            }
        }

        Ok(())
    }

    async fn register(
        &mut self,
        node: &dyn TransportHost,
        service: &MatterLocalService,
    ) -> Result<OwnedObjectPath, Error> {
        // Scratch buffer for expanding `MatterLocalService` into a `MdnsLocalService` view —
        // the strings (name, subtypes, TXT values) are formatted into this buffer.
        let mut buf = [0u8; 512];
        let (service, _) = service.service(node, &mut buf)?;

        let avahi = Server2Proxy::new(&self.connection).await?;

        let path = avahi.entry_group_new().await?;

        let group = EntryGroupProxy::builder(&self.connection)
            .path(path.clone())?
            .build()
            .await?;

        let mut txt_buf = Vec::new();

        let offsets = service
            .txt_kvs
            .clone()
            .map(|(k, v)| {
                let start = txt_buf.len();

                if v.is_empty() {
                    txt_buf.extend_from_slice(k.as_bytes());
                } else {
                    write_unwrap!(&mut txt_buf, "{}={}", k, v);
                }

                txt_buf.len() - start
            })
            .collect::<Vec<_>>();

        let mut txt_slice = txt_buf.as_slice();
        let mut txt = Vec::new();

        for offset in offsets {
            let (entry, next_slice) = txt_slice.split_at(offset);

            txt.push(entry);

            txt_slice = next_slice;
        }

        group
            .add_service(
                AVAHI_IF_UNSPEC,
                AVAHI_PROTO_UNSPEC,
                0,
                service.name,
                service.service_protocol,
                "",
                "",
                service.port,
                &txt,
            )
            .await?;

        for subtype in service.service_subtypes.clone() {
            // Unclear why, but Avahi wants this very special
            // way of formatting service subtypes
            let avahi_subtype = format!("{}._sub.{}", subtype, service.service_protocol);

            group
                .add_service_subtype(
                    AVAHI_IF_UNSPEC,
                    AVAHI_PROTO_UNSPEC,
                    0,
                    service.name,
                    service.service_protocol,
                    "",
                    &avahi_subtype,
                )
                .await?;
        }

        group.commit().await?;

        Ok(path)
    }

    async fn deregister(&self, path: ObjectPath<'_>) -> Result<(), Error> {
        let group = EntryGroupProxy::builder(&self.connection)
            .path(path)?
            .build()
            .await?;

        group.free().await?;

        Ok(())
    }
}

/// A browsed instance, resolved by [`resolve_browsed`].
struct ResolvedService {
    name: String,
    /// The SRV target host.
    host: String,
    /// The interface the instance was resolved on.
    interface: i32,
    ips: Vec<IpAddr>,
    port: u16,
    txt: Vec<Vec<u8>>,
}

impl ResolvedService {
    /// The IPv6 scope id for a link-local address among `ips`, else `0`.
    fn scope_id(&self) -> u32 {
        if self.interface > 0 && self.ips.iter().any(is_link_local_v6) {
            self.interface as u32
        } else {
            0
        }
    }

    /// Add every address Avahi has cached for the host to `ips`.
    ///
    /// `ResolveService` returns one address, and for a dual-stack peer that is
    /// often the IPv4 one. The host's A/AAAA records came with its SRV record, so
    /// they are cached by now: reading just the cache gets all of them without
    /// waiting, also when the host lacks a family.
    async fn add_cached_host_addrs(&mut self, connection: &Connection, avahi: &Server2Proxy<'_>) {
        for type_ in [DNS_TYPE_AAAA, DNS_TYPE_A] {
            if let Err(e) = self.add_cached_records(connection, avahi, type_).await {
                debug!("Avahi record browse for {} failed: {:?}", self.host, e);
            }
        }
    }

    /// Add the addresses of the host's cached `type_` (A or AAAA) records.
    async fn add_cached_records(
        &mut self,
        connection: &Connection,
        avahi: &Server2Proxy<'_>,
        type_: u16,
    ) -> Result<(), Error> {
        let browser_path = avahi
            .record_browser_prepare(
                self.interface,
                AVAHI_PROTO_UNSPEC,
                &self.host,
                DNS_CLASS_IN,
                type_,
                0,
            )
            .await?;
        let browser = RecordBrowserProxy::builder(connection)
            .path(browser_path)?
            .build()
            .await?;

        // Frees the browser on errors and cancellation too (see `BrowserGuard`).
        let guard = BrowserGuard::new(browser.inner());

        let mut items = QueuingStream::new(browser.receive_item_new().await?, |_| true);
        let mut cache_exhausted_stream = browser.receive_cache_exhausted().await?;
        let mut failure_stream = browser.receive_failure().await?;
        items.queue_during(browser.start()).await?;

        let mut timer = pin!(Timer::after(Duration::from_millis(HOST_ADDRS_TIMEOUT_MS)));

        while self.ips.len() < MAX_HOST_ADDRS {
            // Items go first: the cached ones are signalled before
            // `CacheExhausted`, so they are all queued once it is.
            let item = pin!(items.next());
            let end = pin!(select(cache_exhausted_stream.next(), failure_stream.next()));

            let Either3::First(Some(signal)) = select3(item, end, &mut timer).await else {
                break;
            };

            let Ok(args) = signal.args() else { continue };

            let ip = if let Ok(octets) = <[u8; 16]>::try_from(args.rdata.as_slice()) {
                IpAddr::V6(Ipv6Addr::from(octets))
            } else if let Ok(octets) = <[u8; 4]>::try_from(args.rdata.as_slice()) {
                IpAddr::V4(Ipv4Addr::from(octets))
            } else {
                continue;
            };

            if !self.ips.contains(&ip) {
                self.ips.push(ip);
            }
        }

        // Unread signals could hold up the reply to `Free`
        drop((items, cache_exhausted_stream, failure_stream));
        guard.free().await;

        Ok(())
    }
}

/// Parse Avahi TXT entries (`key=value` / bare `key` byte strings) into borrowed
/// `(key, value)` pairs.
fn txt_pairs(txt: &[Vec<u8>]) -> Vec<(&str, &str)> {
    let mut pairs: Vec<(&str, &str)> = Vec::new();
    for entry in txt {
        if let Ok(s) = core::str::from_utf8(entry) {
            match s.find('=') {
                Some(eq) => pairs.push((&s[..eq], &s[eq + 1..])),
                None => pairs.push((s, "")),
            }
        }
    }
    pairs
}

/// Resolve a *browsed* instance (identified by the browser's
/// `name`/`type_`/`domain`).
///
/// One `ResolveService` with `aprotocol = AVAHI_PROTO_UNSPEC`, rather than one
/// per address family: a family the instance lacks would block for Avahi's ~5 s
/// resolve timeout (a Thread device has no IPv4). It yields a single address;
/// see [`ResolvedService::add_cached_host_addrs`] for the rest.
async fn resolve_browsed(
    avahi: &Server2Proxy<'_>,
    interface: i32,
    protocol: i32,
    name: &str,
    type_: &str,
    domain: &str,
) -> Option<ResolvedService> {
    match avahi
        .resolve_service(
            interface,
            protocol,
            name,
            type_,
            domain,
            AVAHI_PROTO_UNSPEC,
            0,
        )
        .await
    {
        Ok((iface, _proto, rname, _type, _domain, host, _ap, address, port, txt, _fl)) => {
            match address.parse::<IpAddr>() {
                Ok(ip) => Some(ResolvedService {
                    name: rname,
                    host,
                    interface: iface,
                    ips: vec![ip],
                    port,
                    txt,
                }),
                Err(_) => {
                    warn!("Could not parse IP address: {address}");
                    None
                }
            }
        }
        Err(e) => {
            debug!("Avahi resolve (browsed) failed: {e:?}");
            None
        }
    }
}

/// `true` for a unicast link-local IPv6 address (`fe80::/10`) — the only kind
/// that needs an interface scope id to be routable.
fn is_link_local_v6(ip: &IpAddr) -> bool {
    matches!(ip, IpAddr::V6(v6) if v6.is_unicast_link_local())
}
