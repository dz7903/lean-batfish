import experiments.fattree.runs.trial.Root
import experiments.fattree.runs.trial.Paths

/-!
# The converges-before graph of the fat tree

Predicates: `0` is `Qc` (connected routes in place), `1` is `Qs` (selects a shortest route).
Roots: every router reaches `Qc` in any update; `edge0_0` reaches `Qs` from its own `Qc`.
Edges: a router reaches `Qs` from a neighbor one step closer to `edge0_0` in `Qs` and its own `Qc`.
-/

namespace FatTree.Plain.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

def Q (v : Fin network.size) : Nat → RouterState → Prop
  | 0 => Qc v
  | _ => Qs v

def cbRoots : List (Root network.size Nat) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := 0 }) ++
  (if h : 12 < network.size then [{ router := ⟨12, h⟩, own := [0], concl := 1 }] else [])

def cbEdges : List (Edge network.size Nat) :=
  (List.finRange network.size).flatMap fun v =>
    network.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < network.size then
        if role l.sender + 1 = role v.val then
          some { src := ⟨l.sender, h⟩, prem := 1, dst := v, own := [0], concl := 1 }
        else none
      else none

theorem mem_cbEdges {e : Edge network.size Nat} (he : e ∈ cbEdges) :
    ∃ v l, l ∈ network.routers[v].bgpLinks ∧ ∃ h : l.sender < network.size,
      role l.sender + 1 = role v.val ∧
      e = { src := ⟨l.sender, h⟩, prem := 1, dst := v, own := [0], concl := 1 } := by
  obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp hv
  split at hle
  · rename_i h
    split at hle
    · rename_i hr
      exact ⟨v, l, Array.mem_toList_iff.mp hl, h, hr, (Option.some.inj hle).symm⟩
    · cases hle
  · cases hle

theorem conn : ∀ v : Fin network.size, connected cbRoots cbEdges v 1 = true := by native_decide

/-- The CB-graph, with its verification conditions. -/
def graph : SystemCBGraph network.system (FatTree.Quiet network) Nat ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := cbRoots
  edges := cbEdges
  edge_ne e he := by
    obtain ⟨v, l, hl, h, _, rfl⟩ := mem_cbEdges he
    intro heq
    have := (link_parts v l (Array.mem_toList_iff.mpr hl)).2.1
    exact this (congrArg Fin.val heq)
  inv_empty := inv_empty
  inv_update := inv_update
  root_update r hr Y x hx hY hown := by
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      exact qc_root v Y x hx hY
    · simp only [size_eq] at hr
      simp at hr
      subst hr
      exact qs_root12 _ rfl Y x hx hY (hown 0 (by simp))
  edge_update e he Y x hx hY hprem hown := by
    obtain ⟨v, l, hl, h, hr, rfl⟩ := mem_cbEdges he
    exact qs_edge v hl hr h Y x hx hY hprem (hown 0 (by simp))

end FatTree.Plain.K4.Trial
