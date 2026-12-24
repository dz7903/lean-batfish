import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Local
import experiments.fattree.runs.trial.Paths

/-!
# Facts about the network's structure, by computation

Facts about the topology and the configuration literals, checked by `native_decide`: router
indices, sessions, the processes the routers run, the configured routes outside the block, the
connected routes of the links' next hops, the WAN sessions of the cores, which interfaces sit
within which, and the valley-freeness of the paths of the interfaces (a fact about strings and
AS numbers). None mentions a route a router learns.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model Std.WP

/-- The block: the destination. -/
def block (p : Prefix) : Bool := p == FatTree.dst

theorem of_all {n : Nat} {p : Fin n → Bool} (h : (List.finRange n).all p = true) (v : Fin n) :
    p v = true := List.all_eq_true.mp h v (List.mem_finRange v)

/-! ## Routers and sessions -/

def rf1 (r : Router) (v : Nat) : Bool :=
  r.index == v && r.bgp.isSome && r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty &&
    r.isisLinks.isEmpty

def rf2 (r : Router) : Bool :=
  r.bgpLinks.all fun l => decide (l.sender < 180) && !l.session.reverse.additionalPaths &&
    l.session.reverse.advertiseInactive &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network)

def rf3 (r : Router) : Bool :=
  r.conditionalStatics.all (outsideB block ·.network) &&
    r.vrf.generatedRoutes.all (outsideB block ·.network) &&
    r.ospfLocal.all (outsideB block ·.network) && r.isisLocal1.all (outsideB block ·.network) &&
    r.isisLocal2.all (outsideB block ·.network) && r.announcements.all (outsideB block ·.network) &&
    (match r.bgp with
      | some p => p.aggregates.all (outsideB block ·.network)
      | none => true)

/-- The connected routes of the links' next hops. -/
def rf4 (r : Router) : Bool :=
  r.bgpLinks.all fun l => r.base.any fun c =>
    c.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ && c.admin == 0 && c.metric == 0 &&
      !c.nonRouting && !c.nonForwarding

/-- The configured routes in the block: the connected route of `edge0_0`. -/
def rf5 (r : Router) (v : Nat) : Bool :=
  r.base.all fun c => !block c.network ||
    (v == 108 && c.bgp.isNone && !c.generated && c.admin == 0 && c.metric == 0 &&
      !c.nonRouting && c.protocol == .connected)

/-- Interfaces: BGP routes, except at `edge0_0`; the configuration is the snapshot's. -/
def rf6 (r : Router) (v : Nat) : Bool :=
  (v == 108 || (ifaceOf v).1 == 2 || (ifaceOf v).1 == 3) &&
    decide (v < snapshot.configs.size) &&
    uniqueHost snapshot (snapshot.configs[v]!).hostname &&
    r.config.hostname == (snapshot.configs[v]!).hostname

def routerFacts (v : Nat) : Bool :=
  let r := network.routers[v]!
  rf1 r v && rf2 r && rf3 r && rf4 r && rf5 r v && rf6 r v

theorem routerFacts_ok : (List.range 180).all routerFacts = true := by native_decide


theorem size_eq : network.size = 180 := by native_decide

theorem e00_facts : ifaceOf 108 = (1, []) ∧ delivPre 108 = (5, []) ∧
    network.routers[108]!.bgp = some bgpE00 ∧ network.routers[108]!.config.exportBgpFromBgpRib = true ∧
    bgpE00.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
    bgpE00.independentNetworkPolicy = none ∧ network.routers[108]!.externalPeers = #[] ∧
    (network.routers[108]!.base.any fun c => c.network == FatTree.dst) = true ∧ isEdge 108 = true := by
  native_decide

/-! ## Links -/

def linkFacts (l : Nat × Nat × Bgp.Session) : Bool :=
  ifaceSub (postOf l.1 l.2.1) (ifaceOf l.2.1) && (!carries l.1 l.2.1 || l.2.1 != 108) &&
    (l.2.1 == 108 || delivPre l.2.1 == ifaceOf l.2.1) &&
    ((!isEdge l.1 && preOf l.1 == ifaceOf l.1) || (isEdge l.1 && l.1 == 108 && preOf l.1 == (1, [])) ||
      (isEdge l.1 && l.1 != 108 && preOf l.1 == (0, [])))

theorem linkFacts_ok : netLinks.all linkFacts = true := by native_decide

def linkFacts2 (l : Nat × Nat × Bgp.Session) : Bool :=
  l.1 != l.2.1 && (l.2.1 != 108 || postOf l.1 l.2.1 == (5, []))

theorem linkFacts2_ok : netLinks.all linkFacts2 = true := by native_decide

/-! ## The WAN -/

def wanOf (v : Nat) : Option Bgp.Session :=
  match v with
  | 72 => some wan72 | 73 => some wan73 | 74 => some wan74 | 75 => some wan75
  | 76 => some wan76 | 77 => some wan77 | 78 => some wan78 | 79 => some wan79
  | 80 => some wan80 | 81 => some wan81 | 82 => some wan82 | 83 => some wan83
  | 84 => some wan84 | 85 => some wan85 | 86 => some wan86 | 87 => some wan87
  | 88 => some wan88 | 89 => some wan89 | 90 => some wan90 | 91 => some wan91
  | 92 => some wan92 | 93 => some wan93 | 94 => some wan94 | 95 => some wan95
  | 96 => some wan96 | 97 => some wan97 | 98 => some wan98 | 99 => some wan99
  | 100 => some wan100 | 101 => some wan101 | 102 => some wan102 | 103 => some wan103
  | 104 => some wan104 | 105 => some wan105 | 106 => some wan106 | 107 => some wan107
  | _ => none

theorem wanOf_none (v : Nat) (hv : v < snapshot.configs.size) (x : Route) (hx : x.network = FatTree.dst)
    (s : Bgp.Session) (hs : wanOf v = some s) :
    Triple (Bgp.importRoute snapshot.configs[v] s x) True (fun o => o = none) (fun _ => True) := by
  unfold wanOf at hs
  split at hs
  all_goals (try cases hs)
  · exact wan72_none x hx
  · exact wan73_none x hx
  · exact wan74_none x hx
  · exact wan75_none x hx
  · exact wan76_none x hx
  · exact wan77_none x hx
  · exact wan78_none x hx
  · exact wan79_none x hx
  · exact wan80_none x hx
  · exact wan81_none x hx
  · exact wan82_none x hx
  · exact wan83_none x hx
  · exact wan84_none x hx
  · exact wan85_none x hx
  · exact wan86_none x hx
  · exact wan87_none x hx
  · exact wan88_none x hx
  · exact wan89_none x hx
  · exact wan90_none x hx
  · exact wan91_none x hx
  · exact wan92_none x hx
  · exact wan93_none x hx
  · exact wan94_none x hx
  · exact wan95_none x hx
  · exact wan96_none x hx
  · exact wan97_none x hx
  · exact wan98_none x hx
  · exact wan99_none x hx
  · exact wan100_none x hx
  · exact wan101_none x hx
  · exact wan102_none x hx
  · exact wan103_none x hx
  · exact wan104_none x hx
  · exact wan105_none x hx
  · exact wan106_none x hx
  · exact wan107_none x hx

set_option maxRecDepth 100000 in
def wanFacts (v : Nat) : Bool :=
  (network.routers[v]!).externalPeers.all fun (_, s) => wanOf v == some s

set_option maxRecDepth 100000 in
theorem wanFacts_ok : (List.range 180).all wanFacts = true := by native_decide


set_option maxRecDepth 100000 in
theorem e00_pol : ∃ pol, snapshot.configs[108].routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" = some pol :=
  Option.isSome_iff_exists.mp (by native_decide)

theorem stepCheck_ok : network.stepCheck = true := by native_decide

end FatTree.Open.K12.Trial
