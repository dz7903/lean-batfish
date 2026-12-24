import experiments.fattree.runs.trial.Edge
import experiments.fattree.runs.trial.Parse

/-!
# The converges-before graph of the fat tree

* Invariant: `Inv` (the interfaces, `KeepsBlockP`).
* Converged predicates: `Qconn` (neighbors resolve), `Qorig` (`edge0_0`'s connected route),
  `Qbest` (a shortest best path).
* CB-roots: `Qconn` at every router; `Qorig` and `Qbest` (given `Qorig`) at `edge0_0`.
* CB-edges: `Qbest` over each link along which shortest routes move (`Label.up`: `edge0_0` to
  the aggregation routers of pod 0, those to the cores and to the other edge routers of pod 0,
  the cores to the aggregation routers, those to the edge routers), given the receiver's
  `Qconn`.

Each edge router other than `edge0_0` ends 10 link-disjoint chains (one through each
aggregation router of pod 0), checked by `chainsOk` on certificates found by `findChains`; so
`Qbest` stays connected when any 9 links fail (`eventuallyStable_chains`).
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory
open IndexedCBGraph

/-- The converged predicates of a router. -/
inductive Pr where
  | conn | orig | best
  deriving DecidableEq, Repr, Hashable

def Q (v : Fin network.size) : Pr → RouterState → Prop
  | .conn, X => Qconn network v X
  | .orig, X => Qorig X
  | .best, X => Qbest (roleOf v) X

@[irreducible] def roots : List (Root network.size Pr) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
  ((List.finRange network.size).filter (fun (v : Fin network.size) => roleOf v == .e00)).flatMap
    (fun v => [{ router := v, concl := .orig }, { router := v, own := [.orig], concl := .best }])

/-- The CB-edge over the link `l` into router `v`, if shortest routes move along it. -/
def edgeOf (v : Fin network.size) (l : BgpLink) : Option (Edge network.size Pr) :=
  if h : l.sender < network.size then
    if (Label.mk (roleOf l.sender) (roleOf v)).up then
      some { src := ⟨l.sender, h⟩, prem := .best, dst := v, own := [.conn], concl := .best }
    else none
  else none

@[irreducible] def edges : List (Edge network.size Pr) :=
  (List.finRange network.size).flatMap fun v =>
    (network.routers[v.val]!.bgpLinks.toList).filterMap (edgeOf v)

/-- The edge routers, whose `Qbest` the property needs. -/
@[irreducible] def targets : List (Fin network.size × Pr) :=
  ((List.finRange network.size).filter
    (fun (v : Fin network.size) => roleOf v == .e00 || roleOf v == .e0 || roleOf v == .e)).map
    (·, .best)

/-- The certificates: link-disjoint chains, found by search (not trusted; `chainsOk` checks
them). -/
def cert (f : Fin network.size × Pr) : List Chain := findChains roots edges 10 f.1 f.2

theorem chains_check :
    targets.all (fun f => chainsOk roots edges 9 f.1 f.2 (cert f)) = true := by
  native_decide

theorem mem_edges {e : Edge network.size Pr} (he : e ∈ edges) :
    ∃ v : Fin network.size, ∃ l ∈ network.routers[v.val]!.bgpLinks, ∃ h : l.sender < network.size,
      (Label.mk (roleOf l.sender) (roleOf v)).up = true ∧
      e = { src := ⟨l.sender, h⟩, prem := .best, dst := v, own := [.conn], concl := .best } := by
  unfold edges at he
  obtain ⟨v, -, he⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp he
  unfold edgeOf at he
  split at he
  · rename_i h
    split at he
    · rename_i hup
      exact ⟨v, l, Array.mem_toList_iff.mp hl, h, hup, (Option.some.inj he).symm⟩
    · cases he
  · cases he

theorem edge_best' (N : Network) (hN : N = network) (u v : Fin N.size) {l : BgpLink}
    (hl : l ∈ N.routers[v.val]!.bgpLinks) (hsu : l.sender = u.val)
    (hup : (Label.mk (roleOf u) (roleOf v)).up = true)
    (Y : Fin N.size → RouterState) (x : Input) (hx : x = #[])
    (hY : ∀ w : Fin N.size, Inv w (Y w)) (hQu : Qbest (roleOf u) (Y u))
    (hQv : Qconn N v (Y v)) : Qbest (roleOf v) (N.system.update v Y x) := by
  rw [getElem!_pos N.routers v.val v.isLt] at hl
  exact edge_best N hN u v hl hsu hup Y x hx hY hQu hQv

theorem no_self_link' (N : Network) (hN : N = network) (v : Fin N.size) {l : BgpLink}
    (hl : l ∈ N.routers[v.val]!.bgpLinks) : l.sender ≠ v.val := by
  rw [getElem!_pos N.routers v.val v.isLt] at hl
  exact no_self_link N hN v l hl

/-- **The CB-graph.** -/
def G : SystemCBGraph network.system (Quiet network) Pr {} where
  Inv v X := Inv v X
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨v, l, hl, h, -, rfl⟩ := mem_edges he
    intro heq
    have := congrArg Fin.val heq
    exact no_self_link' network rfl v hl this
  inv_empty _ := ⟨keepsBlockP_empty, allFwd_empty⟩
  inv_update v Y x hx hY := inv_update network rfl v Y x hx hY
  root_update r hr Y x hx hY hown := by
    unfold roots at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      exact root_conn network rfl v Y x hx hY
    · obtain ⟨v, hv, hr⟩ := List.mem_flatMap.mp hr
      have hv' : roleOf v = .e00 := by simpa using (List.mem_filter.mp hv).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact root_orig network rfl v hv' Y x hx hY
      · have h := hown .orig (by simp)
        show Qbest (roleOf v) _
        rw [hv']
        exact root_best_e00 network rfl v hv' Y x hx hY h
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨v, l, hl, h, hup, rfl⟩ := mem_edges he
    exact edge_best' network rfl ⟨l.sender, h⟩ v hl rfl hup Y x hx hY hsrc (hown .conn (by simp))

end FatTree.Plain.K20.Sol
