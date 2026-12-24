import experiments.fattree.runs.trial.CB

/-!
# The CB-graph of the network and its chains

The CB-roots and CB-edges of `CB.lean` as a `SystemCBGraph`, and, for every edge router, two
link-disjoint chains from the CB-roots to its predicate `Q v 0` (checked by computation).
-/

namespace FatTree.Irregular.K4.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- The CB-roots: `Q v 1` for every router, `Q 12 2`, and `Q 12 0` from `Q 12 2`. -/
def rootList : List (Root network.size Nat) :=
  (List.finRange network.size).map (fun v => { router := v, concl := 1 }) ++
    [{ router := v12, concl := 2 }, { router := v12, own := [2], concl := 0 }]

/-- The CB-edges: over every link the destination takes, from `Q u 0` of the sender and
`Q v 1` of the receiver to `Q v 0`. -/
def edgeList : List (Edge network.size Nat) :=
  (List.finRange network.size).flatMap fun v =>
    network.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < network.size ∧ wanted l.sender v.val = true then
        some { src := ⟨l.sender, h.1⟩, prem := 0, dst := v, own := [1], concl := 0 }
      else none

theorem mem_edgeList {e : Edge network.size Nat} (he : e ∈ edgeList) :
    ∃ v l, l ∈ network.routers[v].bgpLinks ∧ ∃ h : l.sender < network.size,
      wanted l.sender v.val = true ∧
      e = { src := ⟨l.sender, h⟩, prem := 0, dst := v, own := [1], concl := 0 } := by
  simp only [edgeList, List.mem_flatMap, List.mem_filterMap] at he
  obtain ⟨v, -, l, hl, hs⟩ := he
  split at hs
  · rename_i h
    cases hs
    exact ⟨v, l, Array.mem_toList_iff.mp hl, h.1, h.2, rfl⟩
  · cases hs

/-- **The CB-graph.** -/
def graph : SystemCBGraph network.system (Quiet network) Nat ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := rootList
  edges := edgeList
  edge_ne := by
    intro e he
    obtain ⟨v, l, hl, h, _, rfl⟩ := mem_edgeList he
    intro heq
    exact (link_facts hl).2.2.2.2 (congrArg Fin.val heq)
  inv_empty := fun _ => keepsBlockP_empty
  inv_update := fun v Y x hx hY => by
    obtain ⟨st, -, heq, hinv⟩ := step_inv v Y x hx hY
    rw [heq]
    exact hinv
  root_update := by
    intro r hr Y x hx hY hown
    simp only [rootList, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with ⟨v, -, rfl⟩ | rfl | rfl
    · exact conn_update v Y x hx hY
    · exact base_update Y x hx hY
    · exact sel12_update Y x hx hY (hown 2 (by simp))
  edge_update := by
    intro e he Y x hx hY hsrc hown
    obtain ⟨v, l, hl, h, hw, rfl⟩ := mem_edgeList he
    exact edge_update ⟨l.sender, h⟩ v hl rfl hw Y x hx hY hsrc (hown 1 (by simp))

/-- The targets: `Q v 0` of every edge router. -/
def targets : List (Fin network.size × Nat) :=
  (List.finRange network.size).filterMap fun i => if 12 ≤ i.val then some (i, 0) else none

/-- The chains, found by search (not trusted: `chainsOk` checks them). -/
def cert (f : Fin network.size × Nat) : List Chain := findChains rootList edgeList 2 f.1 f.2

/-- Every target ends two link-disjoint chains. -/
theorem chains_ok : ∀ f ∈ targets, chainsOk rootList edgeList 1 f.1 f.2 (cert f) = true := by
  native_decide

/-- The edge routers are the routers 12 to 19. -/
theorem edge_ge : ∀ i : Fin network.size, tier (hostOf network i) = some 0 → 12 ≤ i.val := by
  native_decide

end FatTree.Irregular.K4.VF
