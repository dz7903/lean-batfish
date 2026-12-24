import experiments.fattree.runs.trial.Main

/-!
# The converges-before graph

* Roots: index 0 at every router (its connected routes); index 1 at `edge0_0` (its own route,
  once its connected route is in its main RIB).
* Edges: index 1 along the tree of shortest paths (`parentLink`), with the receiver's index 0.
-/

namespace FatTree.Plain.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

@[irreducible] def roots : List (Root n Nat) :=
  (List.finRange n).map (fun v => { router := v, concl := 0 }) ++
    [{ router := e00, own := [0], concl := 1 }]

@[irreducible] def edges : List (Edge n Nat) :=
  (List.finRange n).filterMap fun v =>
    match parentLink (R v.val) with
    | some l => if h : l.sender < n then
        some { src := ⟨l.sender, h⟩, prem := 1, dst := v, own := [0], concl := 1 } else none
    | none => none

theorem mem_edges {e : Edge n Nat} (he : e ∈ edges) :
    ∃ l, parentLink (R e.dst.val) = some l ∧ e.src.val = l.sender ∧ e.prem = 1 ∧
      e.own = [0] ∧ e.concl = 1 := by
  unfold edges at he
  obtain ⟨v, -, hv⟩ := List.mem_filterMap.mp he
  revert hv
  split
  · rename_i l hl
    split
    · intro hv; cases hv; exact ⟨l, hl, rfl, rfl, rfl, rfl⟩
    · intro hv; cases hv
  · intro hv; cases hv

/-- Every router's index 1 is derived in 7 rounds. -/
theorem connected_all : (List.finRange n).all
    (fun v => decide ((v, 1) ∈ closure roots edges 7)) = true := by native_decide

/-- The CB-graph. -/
def G : SystemCBGraph network.system (Quiet network) Nat ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne := by
    intro e he heq
    obtain ⟨l, hpl, hsrc, -⟩ := mem_edges he
    have hl := (parentLink_spec hpl).1
    have := (links_ok e.dst.val e.dst.isLt hl).2.1
    exact this (by rw [← hsrc, heq])
  inv_empty := fun _ => keepsBlockP_empty
  inv_update := by
    intro v Y x hx hY
    obtain ⟨st, -, hup, hinv⟩ := inv_step v Y x hx hY
    rw [hup]; exact hinv
  root_update := by
    intro r hr Y x hx hY hown
    unfold roots at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      show Q v 0 _
      simp only [Q, ↓reduceIte]
      exact conn_update v Y x hx hY
    · simp only [List.mem_singleton] at hr
      subst hr
      show Q e00 1 _
      have h0 := hown 0 (by simp)
      simp only [Q, ↓reduceIte] at h0
      simp only [Q, Nat.one_ne_zero, ↓reduceIte]
      exact e00_update Y x hx hY h0
  edge_update := by
    intro e he Y x hx hY hsrc hown
    obtain ⟨l, hpl, hs, hprem, hown', hconcl⟩ := mem_edges he
    rw [hprem] at hsrc
    rw [hown'] at hown
    rw [hconcl]
    have h0 := hown 0 (by simp)
    simp only [Q, ↓reduceIte] at h0
    simp only [Q, Nat.one_ne_zero, ↓reduceIte] at hsrc ⊢
    have hlt : l.sender < n := hs ▸ e.src.isLt
    have hes : e.src = ⟨l.sender, hlt⟩ := Fin.ext hs
    rw [hes] at hsrc
    exact edge_update e.dst hpl hlt Y x hx hY hsrc h0

theorem reach_proof :
    network.system.EventuallyStable (Quiet network) network.init (Reach.Requirement network) := by
  have hX : ∀ v, G.Inv v (network.init v) := fun _ => keepsBlockP_empty
  refine G.eventuallyStable hX
    ((List.finRange n).map fun v => (v, 1)) ?_ _ ?_
  · intro f hf
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hf
    have h := List.all_eq_true.mp connected_all v (List.mem_finRange v)
    have h' : (v, 1) ∈ closure roots edges 7 := of_decide_eq_true h
    exact connected_of_mem_closure (R := G.roots) (E := G.edges) h'
  · intro Y _ hQ i
    have h := hQ (i, 1) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    change Q i 1 (Y i) at h
    simp only [Q, Nat.one_ne_zero, ↓reduceIte] at h
    obtain ⟨⟨r, hr, hrn, -⟩, -⟩ := h
    exact ⟨r, hr, hrn⟩

end FatTree.Plain.K12.Trial
