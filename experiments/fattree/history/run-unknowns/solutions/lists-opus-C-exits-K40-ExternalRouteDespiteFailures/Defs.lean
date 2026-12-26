import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.Iface

/-!
# The invariant and the converged predicates of the CB-graph

* `Inv p S`: the router keeps the block of `p` within its interface `P S` (routes of its
  tier's `Base`, for the tenants `S`), and all its routes are usable for forwarding;
* `Qc p`: `0` the router resolves its BGP neighbors' addresses (and its WAN neighbor's), `1`
  it selected an active route for `p`.
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

set_option maxRecDepth 100000

/-- Router `i`. -/
abbrev R (i : Fin n) : Router := network.routers[i.val]'(by with_reducible exact i.isLt)

/-- The block of the prefix `p`. -/
def block (p : Prefix) : Prefix → Bool := fun q => q == p

/-- The interface of router `i`: a route of its tier, for the tenants `S`. -/
def P (S : List Nat) (i : Nat) (r : Route) : Prop := Base (tierN i) r ∧ ForTenants S r

def Inv (p : Prefix) (S : List Nat) (v : Fin n) (x : RouterState) : Prop :=
  KeepsBlockP (block p) (P S v.val) x ∧ AllFwd x

def Qc (p : Prefix) (v : Fin n) (i : Nat) (x : RouterState) : Prop :=
  if i = 0 then
    (∀ l ∈ (R v).bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp) ∧
    (∀ e ∈ (R v).externalPeers, Bgp.resolvable (Rib.ofRoutes x.main) e.1)
  else ∃ r ∈ x.bgpBest, r.network = p ∧ (Rib.ofRoutes x.main).isActive r = true

/-- The tenants `S`, sorted, each once. -/
def norm (S : List Nat) : List Nat := (List.range 9).filter fun t => S.contains t

/-- The normal forms of one or two tenants. -/
def allNorm : List (List Nat) :=
  ((List.range 8).map fun a => [a + 1]) ++
    ((List.range 8).flatMap fun a => ((List.range 8).filter (a < ·)).map fun b => [a + 1, b + 1])

/-- The targets: *has* at every edge router. -/
def targets : List (Fin n × Nat) :=
  ((List.finRange n).filter fun v => tierN v.val == 0).map fun v => (v, 1)


end FatTree.Exits.K40.Trial
