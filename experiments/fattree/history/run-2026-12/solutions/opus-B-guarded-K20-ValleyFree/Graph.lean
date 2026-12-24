import experiments.fattree.runs.trial.Lemmas
import experiments.fattree.spec.Properties.ValleyFree

/-!
# The CB-graph, for any network that passes the checks

The indices of the converged predicates are booleans: `false` for `conn` (the router's main RIB
has the connected routes its next hops resolve through) and `true` for `sel` (the router
selects a route for the destination that it exports).
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

/-- The block: the destination prefix alone. -/
def blk (n : Prefix) : Bool := n == dst

theorem blk_iff {n : Prefix} : blk n = true ↔ n = dst := by simp [blk]

/-- Why a router exports a best path: it originated it (Cisco) or it is active. -/
def keepB (r : Router) (x : RouterState) (b : Route) : Bool :=
  (r.config.exportBgpFromBgpRib && (b.bgp.map (·.receivedFrom)) == some .self) ||
    (Rib.ofRoutes x.main).isActive b

/-- The data of the proof: the routes for the destination each router may hold (`U`), the
next hops it must resolve (`NH`) and the connected routes it must hold (`C`). -/
structure Data where
  U : Nat → Array Route
  NH : Nat → Array Ip
  C : Nat → Array Route

variable (N : Network) (D : Data)

def Inv (v : Fin N.size) (x : RouterState) : Prop := KeepsBlock blk (D.U v) x

def Q (v : Fin N.size) : Bool → RouterState → Prop
  | false, x => (∀ ip ∈ D.NH v, Bgp.resolvable (Rib.ofRoutes x.main) ip = true) ∧
      ∀ c ∈ D.C v, c ∈ x.main
  | true, x => ∃ b ∈ x.bgpBest, b.network = dst ∧ b.protocol ≠ .connected ∧
      keepB N.routers[v] x b = true

/-! ## The checks -/

def goodConn (c : Route) : Bool :=
  c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding

def connCheck (v : Fin N.size) : Bool :=
  (D.NH v).all (fun ip => N.routers[v].base.any fun c =>
      goodConn c && c.network == Prefix.make ip c.network.len) &&
    (D.C v).all (fun c => N.routers[v].base.contains c && goodConn c)

def sameKey (us : Array Route) : Bool :=
  us.all fun b => !blk b.network ||
    us.all fun b' => !blk b'.network || Rib.mainPreference b == Rib.mainPreference b'

/-- The checks on a router that does not originate the destination. -/
def plainCheck (v : Fin N.size) : Bool :=
  N.routers[v].base.all (outsideB blk ·.network) &&
  (match N.routers[v].bgp with | some p => !(Bgp.ribSettings p).multipath | none => false) &&
  (D.U v).all (fun b => !blk b.network || (b.protocol != .connected && !b.nonRouting)) &&
  sameKey (D.U v)

def nhOk (v : Nat) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => (D.NH v).contains nh
  | _ => true

/-- A route exported by `k` and imported by `r` over the link `l`. -/
def transfer (k r : Router) (l : BgpLink) (b : Route) : Option Route :=
  match Bgp.exportRoute k.config l.session.reverse b with
  | .ok (some e) =>
    match Bgp.importRoute r.config l.session e with
    | .ok (some z) => some z
    | _ => none
  | _ => none

theorem transfer_spec {k r : Router} {l : BgpLink} {b z : Route} (h : transfer k r l b = some z) :
    ∃ e, Bgp.exportRoute k.config l.session.reverse b = .ok (some e) ∧
      Bgp.importRoute r.config l.session e = .ok (some z) := by
  unfold transfer at h
  split at h
  · rename_i e he
    split at h
    · rename_i z' hz
      cases h
      exact ⟨e, he, hz⟩
    · cases h
  · cases h

def linkOk (u v : Fin N.size) (l : BgpLink) : Bool :=
  l.sender == u.val && !l.session.reverse.additionalPaths &&
  (D.U u).all fun b => !blk b.network || b.protocol == .connected ||
    match transfer N.routers[u] N.routers[v] l b with
    | some z => blk z.network && nhOk D v z
    | none => false

def edgeCheck (u v : Fin N.size) : Bool :=
  u != v && N.routers[u].bgp.isSome && plainCheck N D v &&
    N.routers[v].bgpLinks.any (linkOk N D u v)

def originCheck (o : Fin N.size) : Bool :=
  N.routers[o].announcements.isEmpty &&
  match N.routers[o].bgp with
  | some p => p.aggregates.isEmpty &&
    (D.C o).any (fun c => (bgpOrigination N.routers[o].config p).any fun (name, mech) =>
      match name.bind N.routers[o].config.routingPolicies.find? with
      | some pol =>
        match Bgp.redistribute N.routers[o].config p pol mech c with
        | .ok (some y) => blk y.network
        | _ => false
      | none => false) &&
    (D.U o).all (fun b => !blk b.network || b.protocol == .connected ||
      (N.routers[o].config.exportBgpFromBgpRib && (b.bgp.map (·.receivedFrom)) == some .self))
  | none => false

/-- A list that climbs, then descends. -/
def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin N.size) (r : Route) : Bool :=
  match pathTiers N i r with
  | some l => upThenDownB l
  | none => false

/-! ## The graph -/

def mkEdge (uv : Fin N.size × Fin N.size) : IndexedCBGraph.Edge N.size Bool :=
  { src := uv.1, prem := true, dst := uv.2, own := [false], concl := true }

/-- Candidate edges: every BGP session, from the sender to the receiver. -/
def pairs : List (Fin N.size × Fin N.size) :=
  (List.finRange N.size).flatMap fun v =>
    N.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < N.size then some (⟨l.sender, h⟩, v) else none

def edges : List (IndexedCBGraph.Edge N.size Bool) :=
  ((pairs N).filter fun uv => edgeCheck N D uv.1 uv.2).map (mkEdge N)

def roots (o : Fin N.size) : List (IndexedCBGraph.Root N.size Bool) :=
  { router := o, own := [false], concl := true } ::
    (List.finRange N.size).map fun v => { router := v, concl := false }

/-- All the checks, computed at once. -/
def allChecks (o : Fin N.size) (rounds : Nat) : Bool :=
  let cl := IndexedCBGraph.closure (roots N o) (edges N D) rounds
  N.stepCheck &&
  (List.finRange N.size).all (fun v =>
    N.routers[v].index == v.val &&
    N.blockRouterCheck blk D.U (fun _ _ => #[]) N.routers[v] &&
    connCheck N D v &&
    (D.U v).all (fun b => !blk b.network || vfB N v b) &&
    decide ((v, true) ∈ cl)) &&
  originCheck N D o

end FatTree.Guarded.K20.Trial

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model

/-- `allChecks` for the origin given by its index. -/
def allChecksAt (N : Network) (D : Data) (o rounds : Nat) : Bool :=
  if h : o < N.size then allChecks N D ⟨o, h⟩ rounds else false

theorem allChecksAt_spec {N : Network} {D : Data} {o rounds : Nat}
    (h : allChecksAt N D o rounds = true) : ∃ o', allChecks N D o' rounds = true := by
  unfold allChecksAt at h
  split at h
  · exact ⟨_, h⟩
  · cases h

end FatTree.Guarded.K20.Trial
