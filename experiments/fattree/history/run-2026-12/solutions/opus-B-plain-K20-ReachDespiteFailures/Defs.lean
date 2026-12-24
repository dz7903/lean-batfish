import experiments.fattree.runs.trial.Exports
import experiments.fattree.spec.Spec

/-! Definitions: distances, the invariant, the converged predicates, the CB-graph's roots
and edges, and the checks computed on the network. -/

namespace FatTreeRF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The AS of router `i`: the local AS of its first session. -/
def asOf (N : Network) (i : Nat) : Nat :=
  ((N.routers[i]?.bind (·.bgpLinks[0]?)).map (·.session.localAs)).getD 0

/-- The router announcing the destination. -/
def origin (N : Network) : Nat := (N.routers.findIdx? (·.config.hostname == "edge0_0")).getD 0

/-- Hop distances to `origin`, by breadth-first search over the sessions. -/
def bfs (N : Network) : Array Nat := Id.run do
  let n := N.size
  let s := origin N
  let mut d : Array Nat := (Array.replicate n 1000).set! s 0
  let mut q : Array Nat := #[s]
  for i in [0:n] do
    if h : i < q.size then
      let w := q[i]
      for l in (N.routers[w]?.map (·.bgpLinks)).getD #[] do
        let v := l.sender
        if d[v]! == 1000 then
          d := d.set! v (d[w]! + 1)
          q := q.push v
  return d

/-- The parameters: the origin, its AS, and the distance of each AS. -/
structure Ctx where
  e0 : Nat
  a0 : Nat
  tab : Array (Nat × Nat)

def mkCtx (N : Network) : Ctx :=
  let d := bfs N
  { e0 := origin N, a0 := asOf N (origin N)
    tab := (Array.range N.size).map fun i => (asOf N i, d[i]!) }

/-- The distance of the router with AS `a` (0 only for the origin). -/
def D (C : Ctx) (a : Nat) : Nat :=
  if a = C.a0 then 0 else max 1 (((C.tab.find? (·.1 == a)).map (·.2)).getD 1000)

theorem D_zero {C : Ctx} {a : Nat} (h : D C a = 0) : a = C.a0 := by
  unfold D at h; split at h
  · assumption
  · omega

theorem D_a0 (C : Ctx) : D C C.a0 = 0 := by simp [D]

/-- An AS path whose AS at position `j` belongs to a router at distance at most its length
minus `j + 1`, with single-AS segments. -/
def PathOk (C : Ctx) (l : AsPath) : Prop :=
  (∀ s ∈ l, s.confederation = false ∧ s.asns.size = 1) ∧
  ∀ j (h : j < l.size), ∀ a ∈ l[j].asns, D C a + j + 1 ≤ l.size

/-- A good route for the destination at router `v`. -/
def GoodAt (C : Ctx) (N : Network) (v : Nat) (r : Route) : Prop :=
  r.isBgpRoute = true ∧ r.communities = {} ∧ PathOk C r.asPath ∧ D C (asOf N v) ≤ r.asPath.size

def Inv (C : Ctx) (N : Network) (v : Fin N.size) (X : RouterState) : Prop :=
  (∀ r ∈ X.bgp, r.network = FatTree.dst → GoodAt C N v r) ∧
  (∀ r ∈ X.bgpBest, r.network = FatTree.dst → GoodAt C N v r) ∧
  (∀ r ∈ X.main, r.network = FatTree.dst → GoodAt C N v r ∨ r ∈ N.routers[v].base)

inductive Idx
  | conn
  | sel
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- A base route that wins the main RIB. -/
def zeroB (b : Route) : Bool := b.admin == 0 && b.metric == 0 && !b.nonRouting && !b.nonForwarding

def Q (C : Ctx) (N : Network) (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, X => (∃ rs, X.main = mainRib rs) ∧ ∀ b ∈ N.routers[v].base, zeroB b = true → b ∈ X.main
  | .sel, X => (∃ r ∈ X.bgpBest, r.network = FatTree.dst) ∧
      ∀ r ∈ X.bgpBest, r.network = FatTree.dst → r.asPath.size ≤ D C (asOf N v)

def roots (C : Ctx) (N : Network) : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, own := [], concl := .conn }) ++
  (if h : C.e0 < N.size then [{ router := ⟨C.e0, h⟩, own := [.conn], concl := .sel }] else [])

def edgesOf (C : Ctx) (N : Network) (v : Fin N.size) : List (Edge N.size Idx) :=
  N.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size then
      if D C (asOf N v) = D C (asOf N l.sender) + 1 then
        some { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
      else none
    else none

def edges (C : Ctx) (N : Network) : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap (edgesOf C N)

/-! ## Checks -/

def resolvB (r : Router) (ip : Ip) : Bool :=
  r.base.any fun b => zeroB b && (List.finRange 33).any fun len => b.network == Prefix.make ip len

def linkB (C : Ctx) (N : Network) (i : Nat) (r : Router) (l : BgpLink) : Bool :=
  let s := l.session
  if h : l.sender < N.size then
    let k := N.routers[l.sender]
    l.sender != i && s.isEbgp && s.localAs == asOf N i && s.remoteAs == asOf N l.sender &&
    s.localAs != s.remoteAs && s.localEnd.af.importPolicy.isNone &&
    s.remoteEnd.af.capabilities.advertiseInactive &&
    decide (s.remoteEnd.af.capabilities.allowRemoteAsOut = .always) &&
    (match k.config.routingPolicies.find? s.remoteEnd.af.exportPolicy with
      | some P => isAcceptAll k.config P
      | none => false) &&
    k.config.exportBgpFromBgpRib && s.remoteEnd.peer.generatedRoutes.isEmpty && k.bgp.isSome &&
    decide (D C s.localAs ≤ D C s.remoteAs + 1) && resolvB r s.remoteIp
  else false

def originationPolicies (c : Configuration) (p : BgpProcess) : List (Option String × OriginMechanism) :=
  if c.exportBgpFromBgpRib then
    [(p.redistributionPolicy, .redistribute), (p.independentNetworkPolicy, .network)]
  else [(p.redistributionPolicy, .redistribute)]

def goodE0B (y : Route) : Bool :=
  y.bgp.isSome && !y.generated && y.asPath.isEmpty && y.communities == {}

def redistB (r : Router) (p : BgpProcess) : Bool :=
  let c := r.config
  (originationPolicies c p).all (fun (name, mech) =>
    match name.bind c.routingPolicies.find? with
    | none => true
    | some pol => r.base.all fun x => x.network != FatTree.dst ||
        match Bgp.redistribute c p pol mech x with
        | .ok (some y) => goodE0B y
        | _ => true) &&
  r.base.any (fun x => x.network == FatTree.dst && zeroB x &&
    match p.redistributionPolicy.bind c.routingPolicies.find? with
    | some pol => (match Bgp.redistribute c p pol .redistribute x with
        | .ok (some y) => y.network == FatTree.dst
        | _ => false)
    | none => false)

def routerB (C : Ctx) (N : Network) (i : Fin N.size) : Bool :=
  let r := N.routers[i]
  match r.bgp with
  | none => false
  | some p =>
    r.index == i.val && p.aggregates.isEmpty && r.config.exportBgpFromBgpRib &&
    r.announcements.isEmpty && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
    r.ospf.isNone && r.isis.isNone &&
    r.bgpLinks.all (linkB C N i r) &&
    r.bgpLinks.all (fun l => r.bgpLinks.all fun l' =>
      l.session.remoteIp != l'.session.remoteIp || l.sender == l'.sender) &&
    (if i.val = C.e0 then redistB r p else r.base.all (·.network != FatTree.dst))

def allB (C : Ctx) (N : Network) : Bool :=
  decide (C.e0 < N.size) && C.a0 == asOf N C.e0 && (List.finRange N.size).all (routerB C N)

end FatTreeRF
