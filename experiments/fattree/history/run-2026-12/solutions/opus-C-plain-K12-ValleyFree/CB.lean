import experiments.fattree.runs.trial.Root

/-! # The converges-before graph of the fat tree, for the destination -/

namespace FatTree.Plain.K12.Proof

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- The CB-roots: every router's connected routes; `edge0_0`'s own route. -/
def rootsL : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
    [{ router := e00, own := [.conn], concl := .dst }]

/-- The edge over link `l` of router `v`, if its sender is one closer to `edge0_0`. -/
def edgeOf (v : Fin network.size) (l : BgpLink) : Option (Edge network.size Idx) :=
  if h : l.sender < network.size ∧ dist (role v) = dist (role l.sender) + 1 then
    some { src := ⟨l.sender, h.1⟩, prem := .dst, dst := v, own := [.conn], concl := .dst }
  else none

/-- The CB-edges: from each neighbor one closer to `edge0_0`. -/
def edgesL : List (Edge network.size Idx) :=
  (List.finRange network.size).flatMap fun v =>
    ((network.routers[v.val]'v.isLt).bgpLinks.toList).filterMap (edgeOf v)

theorem mem_edgesL {e : Edge network.size Idx} (he : e ∈ edgesL) :
    ∃ v : Fin network.size, ∃ l ∈ (network.routers[v.val]'v.isLt).bgpLinks,
      ∃ hs : l.sender < network.size, dist (role v) = dist (role l.sender) + 1 ∧
      e = { src := ⟨l.sender, hs⟩, prem := .dst, dst := v, own := [.conn], concl := .dst } := by
  obtain ⟨v, -, he⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp he
  unfold edgeOf at hle
  split at hle
  · rename_i h
    exact ⟨v, l, Array.mem_toList_iff.mp hl, h.1, h.2, (Option.some.inj hle).symm⟩
  · cases hle

theorem edge_ne_of {v : Fin network.size} {l : BgpLink}
    (hl : l ∈ (network.routers[v.val]'v.isLt).bgpLinks) : l.sender ≠ v.val := by
  have hf := edge_facts v
  unfold edgeFactsOf at hf
  simp only [Bool.and_eq_true] at hf
  have := Array.all_eq_true'.mp hf.1.2 l hl
  simpa using this

/-- **The CB-graph.** -/
def cbGraph : SystemCBGraph network.system (FatTree.Quiet network) Idx {} where
  Inv := Inv
  Q := Q
  roots := rootsL
  edges := edgesL
  edge_ne := by
    intro e he
    obtain ⟨v, l, hl, hs, -, rfl⟩ := mem_edgesL he
    intro h
    exact edge_ne_of hl (congrArg Fin.val h)
  inv_empty := fun _ => keepsBlockP_empty
  inv_update := fun v Y x hx hY => inv_update v Y x hx hY
  root_update := by
    intro r hr Y x hx hY hown
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      exact conn_root v Y x hx
    · simp only [List.mem_singleton] at hr
      subst hr
      exact e00_root Y x hx hY (hown .conn (by simp))
  edge_update := by
    intro e he Y x hx hY hsrc hown
    obtain ⟨v, l, hl, hs, hd, rfl⟩ := mem_edgesL he
    exact edge_core v hl hs hd Y x hx hY hsrc (hown .conn (by simp))

/-- Every router's predicate `dst` is derived, in a few rounds. -/
def allConnected : Bool :=
  let cl := closure rootsL edgesL 8
  (List.finRange network.size).all fun v => decide ((v, Idx.dst) ∈ cl)

theorem allConnected_ok : allConnected = true := by native_decide

theorem connected_dst (v : Fin network.size) : Connected rootsL edgesL v .dst := by
  have h := allConnected_ok
  unfold allConnected at h
  have := List.all_eq_true.mp h v (List.mem_finRange v)
  exact connected_of_mem_closure (of_decide_eq_true this)

end FatTree.Plain.K12.Proof
