import experiments.fattree.runs.trial.VCs
import experiments.fattree.spec.Properties.Reach

/-!
# The CB-graph

For a network that passes the checks (`networkB`), with a router `origin` that originates the
destination (`originB`): the CB-roots, the CB-edges, and the CB-graph (`SystemCBGraph`), whose
verification conditions are the lemmas of `VCs`.
-/

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

variable (N : Network)

/-- The CB-roots: `conn` at every router, `reach` at `origin`. -/
def rootsOf (origin : Fin N.size) : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, own := [], concl := .conn }) ++
    [{ router := origin, own := [.conn], concl := .reach }]

/-- The CB-edges into one router: over each session from a neighbor one hop closer. -/
def edgesInto (v : Fin N.size) : List (Edge N.size Idx) :=
  N.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size then
      if distR N l.sender + 1 = distR N v then
        some { src := ⟨l.sender, h⟩, prem := .reach, dst := v, own := [.conn], concl := .reach }
      else none
    else none

def edgesOf : List (Edge N.size Idx) := (List.finRange N.size).flatMap (edgesInto N)

variable {N}

theorem mem_edgesOf {e : Edge N.size Idx} (he : e ∈ edgesOf N) :
    ∃ v : Fin N.size, ∃ l ∈ N.routers[v].bgpLinks, ∃ h : l.sender < N.size,
      distR N l.sender + 1 = distR N v ∧
      e = { src := ⟨l.sender, h⟩, prem := .reach, dst := v, own := [.conn], concl := .reach } := by
  rw [edgesOf, List.mem_flatMap] at he
  obtain ⟨v, _, he⟩ := he
  rw [edgesInto, List.mem_filterMap] at he
  obtain ⟨l, hl, he⟩ := he
  split at he
  · rename_i h
    split at he
    · rename_i hd
      exact ⟨v, l, Array.mem_toList_iff.mp hl, h, hd, (Option.some.inj he).symm⟩
    · cases he
  · cases he

theorem mem_rootsOf {origin : Fin N.size} {r : Root N.size Idx} (hr : r ∈ rootsOf N origin) :
    (∃ v, r = { router := v, own := [], concl := .conn }) ∨
      r = { router := origin, own := [.conn], concl := .reach } := by
  rw [rootsOf, List.mem_append, List.mem_map, List.mem_singleton] at hr
  rcases hr with ⟨v, _, rfl⟩ | rfl
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr rfl

/-- **The CB-graph.** -/
def graphOf (hN : networkB N = true) (origin : Fin N.size) (ho : originB N origin = true) :
    SystemCBGraph N.system (Quiet N) Idx {} where
  Inv := Inv N
  Q := Q N
  roots := rootsOf N origin
  edges := edgesOf N
  edge_ne e he := by
    obtain ⟨v, l, _, h, hd, rfl⟩ := mem_edgesOf he
    intro heq
    have : l.sender = (v : Nat) := congrArg Fin.val heq
    rw [this] at hd
    omega
  inv_empty v := ⟨by simp, by simp⟩
  inv_update v Y x hx hY := by
    have hx : x = #[] := hx
    subst hx
    exact inv_update hN v Y hY
  root_update r hr Y x hx hY hown := by
    have hx : x = #[] := hx
    subst hx
    rcases mem_rootsOf hr with ⟨v, rfl⟩ | rfl
    · exact conn_update hN v Y
    · exact origin_update hN origin Y hY (hown .conn (by simp)) (origin_of ho)
  edge_update e he Y x hx hY hsrc hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨v, l, hl, h, hd, rfl⟩ := mem_edgesOf he
    exact link_update hN v hl h hd Y hY hsrc (hown .conn (by simp))

/-- The predicates to reach: `reach` at every router. -/
def targetsOf (N : Network) : List (Fin N.size × Idx) :=
  (List.finRange N.size).map fun v => (v, .reach)

/-- What the converged predicates give: every router selects a route for the destination. -/
theorem requirement_of (hN : networkB N = true) (origin : Fin N.size)
    (ho : originB N origin = true) (Y : Fin N.size → RouterState)
    (hQ : ∀ f ∈ targetsOf N, (graphOf hN origin ho).Q f.1 f.2 (Y f.1)) :
    FatTree.Reach.Requirement N Y := by
  intro i
  obtain ⟨_, b, hb, hbn⟩ := hQ (i, .reach) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  exact ⟨b, hb, hbn⟩

/-- The targets are connected, by chains checked with `chainsOk`. -/
theorem connected_of_chains (hN : networkB N = true) (origin : Fin N.size)
    (ho : originB N origin = true) (cert : Fin N.size × Idx → List Chain)
    (hc : (targetsOf N).all (fun f =>
      chainsOk (rootsOf N origin) (edgesOf N) 0 f.1 f.2 (cert f)) = true) :
    ∀ f ∈ targetsOf N, Connected (graphOf hN origin ho).roots (graphOf hN origin ho).edges
      f.1 f.2 := by
  intro f hf
  have h := List.all_eq_true.mp hc f hf
  have := connected_of_chainsOk (F := []) h [] (by simp) (by simp)
  simp only [avoiding_nil] at this
  exact this

end FatTree.Plain.K20.Proof
