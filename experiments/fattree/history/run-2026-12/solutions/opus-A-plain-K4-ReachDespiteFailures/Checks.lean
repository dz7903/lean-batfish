import experiments.fattree.runs.trial.Data

/-!
# Boolean checks on the computed data
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model FatTree

def hlocB (st : Bgp.RibSettings) (a b : Route) : Bool :=
  !(st.localOriginationTieBreaker != .noPreference &&
      (a.bgp.getD {}).originMechanism != (b.bgp.getD {}).originMechanism &&
      (a.bgp.getD {}).isTrackableLocal && (b.bgp.getD {}).isTrackableLocal)

/-- `s` beats `c` both ways whatever the IGP costs and arrival order. -/
def beatsB (st : Bgp.RibSettings) (s c : Route) : Bool :=
  hlocB st c s && hlocB st s c && decide (Bgp.prefCmp c s < 0) && decide (Bgp.prefCmp s c > 0)

/-- Facts about router `i` alone. -/
def routerLocalB (i : Nat) : Bool :=
  match N.routers[i]? with
  | none => false
  | some r =>
    r.index == i && r.announcements.isEmpty && r.config.exportBgpFromBgpRib &&
    r.bgpLinks.all (fun l => !l.session.reverse.additionalPaths &&
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
      N.routers[l.sender]?.isSome) &&
    !r.config.generateBgpAggregatesFromMainRib &&
    (match r.bgp with
      | none => false
      | some p =>
        p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath &&
        -- the shortest routes beat every other route for the destination
        (SS i).all (fun s => (UU i).all fun c =>
          c.network != dst || (SS i).contains c || beatsB (Bgp.ribSettings p) s c) &&
        -- a shortest route is sent: it is the router's own, or active in its main RIB
        (SS i).all (fun s =>
          s.bgp.map (·.receivedFrom) == some .self ||
          (!s.nonRouting && (SC i).all fun c =>
            c.network != dst || !Rib.morePreferred (Rib.mainPreference c) (Rib.mainPreference s))))

/-- A next hop `z` resolves at `v` once the connected routes are in its main RIB. -/
def resolvesB (v : Nat) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => (N.routers[v]!.base).any fun c =>
      !c.nonForwarding && !c.nonRouting && c.admin == 0 && c.metric == 0 &&
      (List.range 33).any fun len => c.network == Prefix.make nh ⟨len % 33, Nat.mod_lt _ (by decide)⟩
  | _ => true

/-- The routes `v` gets over links from senders other than `u` come from other neighbors. -/
def rfDistinct (v u : Nat) (z : Route) : Bool :=
  (N.routers[v]!.bgpLinks).all fun l' =>
    l'.sender == u || (UU l'.sender).all fun x0 =>
      x0.network != dst || (sendRoutes N.routers[v]! l' N.routers[l'.sender]! x0).all fun y =>
        y.bgp.map (·.receivedFrom) != z.bgp.map (·.receivedFrom)

/-- The link `l` of router `v`, from `u = l.sender`, carries the shortest routes. -/
def linkGood (v : Nat) (l : BgpLink) : Bool :=
  let u := l.sender
  match N.routers[v]?, N.routers[u]? with
  | some r, some k =>
    v != root &&
    !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
    (UU v).all (fun x => x.network != dst || x.isBgpRoute) &&
    r.bgpLinks.all (fun l' => l'.sender != u ||
      (SC u).all fun x => (sendRoutes r l' k x).all fun y => (SS v).contains y) &&
    (SS u).all fun b =>
      match Bgp.exportRoute k.config l.session.reverse b with
      | .ok (some e) => match Bgp.importRoute r.config l.session e with
        | .ok (some z) => resolvesB v z && rfDistinct v u z
        | _ => false
      | _ => false
  | _, _ => false

def blockB (i : Nat) : Bool := match N.routers[i]? with
  | none => false
  | some r => N.blockRouterCheck blk UU menu r

def allLocalB : Bool := (List.range N.size).all routerLocalB

def allLinksB : Bool := (List.range N.size).all fun v =>
  (N.routers[v]!.bgpLinks).all fun l => dist l.sender + 1 != dist v || linkGood v l

def failedB (a b u v : Nat) : Bool := (u == a && v == b) || (u == b && v == a)

/-- `v` is reached from the root along links where distances grow by one, avoiding `{a, b}`. -/
def chainB (a b : Nat) : Nat → Nat → Bool
  | 0, v => v == root
  | n+1, v => v == root || (N.routers[v]!.bgpLinks).any fun l =>
      dist l.sender + 1 == dist v && !failedB a b l.sender v && chainB a b n l.sender

def allChainsB : Bool := (List.range N.size).all fun a => (List.range N.size).all fun b =>
  (List.range N.size).all fun i => (if h : i < N.size then tier (hostOf N ⟨i, h⟩) != some 0 else true) ||
    chainB a b 20 i

end FatTree.Plain.K4.Sol

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model FatTree

/-- The root originates the destination from its connected route, and learns nothing for it. -/
def rootB : Bool :=
  match N.routers[root]? with
  | none => false
  | some r =>
    r.bgpLinks.all (fun l => (UU l.sender).all fun x0 =>
      x0.network != dst || (sendRoutes r l N.routers[l.sender]! x0).isEmpty) &&
    (UU root).all (fun y => y.network != dst || !y.nonRouting || (SS root).contains y) &&
    match r.bgp with
    | none => false
    | some p => match p.redistributionPolicy.bind r.config.routingPolicies.find? with
      | none => false
      | some pol => (CC root).any fun c => !c.nonRouting && c.admin == 0 && c.metric == 0 &&
          match Bgp.redistribute r.config p pol .redistribute c with
          | .ok (some o) => o.network == dst
          | _ => false

end FatTree.Plain.K4.Sol

namespace FatTree.Plain.K4.Sol

/-- No router has a session with itself. -/
def noSelfB : Bool := (List.range N.size).all fun i => (N.routers[i]!.bgpLinks).all (·.sender != i)

end FatTree.Plain.K4.Sol
