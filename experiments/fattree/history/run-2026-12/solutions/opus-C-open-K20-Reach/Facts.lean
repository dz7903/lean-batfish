import experiments.fattree.runs.trial.Table

/-!
# Facts about the structure of the network

Checked by computation; none of them is about the routes the network computes: the topology,
the routers' processes and sessions, and their configured (connected) routes.
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The block of the invariant: the destination. -/
def blk (p : Prefix) : Bool := p == dst

/-- The kind of router `i`. -/
def kindAt (i : Nat) : K := kindOf (hostAt i)

/-- The interface of router `i`. -/
def P (i : Nat) : Route → Prop := Pk (kindAt i)

/-- The index of `edge0_0`. -/
def e00 : Nat := 300

/-- A connected route of the router that covers address `ip`. -/
def coversB (c : Route) (ip : Ip) : Bool :=
  c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding &&
    c.network == Prefix.make ip c.network.len

def bIndex (i : Nat) : Bool := (network.routers[i]!).index == i

def bCfg (i : Nat) : Bool :=
  i < snapshot.configs.size &&
  (network.routers[i]!).config.hostname == (snapshot.configs[i]!).hostname &&
  uniqueHost snapshot (snapshot.configs[i]!).hostname

def bProcs (i : Nat) : Bool :=
  let r := network.routers[i]!
  r.ospf.isNone && r.isis.isNone && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty && r.ospfLocal.isEmpty && r.isisLocal1.isEmpty &&
  r.isisLocal2.isEmpty && r.announcements.isEmpty && r.addPathSessions.isEmpty &&
  r.ospfLinks.isEmpty && r.isisLinks.isEmpty

def bBgp (i : Nat) : Bool :=
  match (network.routers[i]!).bgp with
  | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
  | none => false

def bBase (i : Nat) : Bool :=
  (network.routers[i]!).base.all (fun y => !blk y.network ||
    (i == e00 && y.bgp.isNone && y.protocol == .connected && !y.generated && y.admin == 0 &&
      y.metric == 0 && !y.nonRouting))

def bBaseOut (i : Nat) : Bool :=
  i == e00 || (network.routers[i]!).base.all (fun y => !blk y.network)

def bExt (i : Nat) : Bool :=
  let r := network.routers[i]!
  r.externalPeers.all (fun (_, s) =>
    decide ((resolveLink (some dst) r.config r.config s).impPolicy = some (Tree.ret false : Tree Bool)))

def bLinks (i : Nat) : Bool :=
  let r := network.routers[i]!
  r.bgpLinks.all (fun l => decide (l.sender < network.size) && l.sender != i &&
    !l.session.reverse.additionalPaths && l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
    r.base.any (coversB · l.session.remoteIp))

theorem bIndex_all : ∀ i : Fin network.size, bIndex i.val = true := by native_decide
theorem bCfg_all : ∀ i : Fin network.size, bCfg i.val = true := by native_decide
theorem bProcs_all : ∀ i : Fin network.size, bProcs i.val = true := by native_decide
theorem bBgp_all : ∀ i : Fin network.size, bBgp i.val = true := by native_decide
theorem bBase_all : ∀ i : Fin network.size, bBase i.val = true := by native_decide
theorem bBaseOut_all : ∀ i : Fin network.size, bBaseOut i.val = true := by native_decide
theorem bExt_all : ∀ i : Fin network.size, bExt i.val = true := by native_decide
theorem bLinks_all : ∀ i : Fin network.size, bLinks i.val = true := by native_decide

theorem bExp_all : ∀ i : Fin network.size,
    (network.routers[i.val]!).config.exportBgpFromBgpRib = true := by native_decide

theorem e00_base : (network.routers[e00]!).base.any (·.network == dst) = true := by native_decide

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem size_eq : network.size = 500 := by native_decide

theorem e00_lt : e00 < network.size := by rw [size_eq]; decide

theorem kind_e00 : kindAt e00 = .e00 := by native_decide

theorem kind_ne_e00 : ∀ i : Fin network.size, i.val ≠ e00 → kindAt i.val ≠ .e00 := by
  native_decide

/-- `edge0_0`'s BGP process and the policy it originates its routes with. -/
def e00B : Bool :=
  let r := network.routers[e00]!
  r.config.exportBgpFromBgpRib &&
  (match r.bgp with
    | some p => p.routerId == ⟨2886729838⟩ && p.ebgpAdminCost == 20 &&
        p.redistributionPolicy == some "~BGP_REDISTRIBUTION_POLICY:default~" &&
        p.independentNetworkPolicy.isNone
    | none => false) &&
  ((snapshot.configs[e00]!).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").isSome

theorem e00B_ok : e00B = true := by native_decide

end FatTree.Open.K20.Sol
