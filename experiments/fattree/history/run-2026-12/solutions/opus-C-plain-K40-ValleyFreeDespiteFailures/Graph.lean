import experiments.fattree.runs.trial.Edge
import experiments.fattree.runs.trial.Valley

/-!
# The CB-graph of the fat tree

Two predicates per router (`Bool`): `Conn` (`false`), a CB-root of every router, and `Sel`
(`true`), a CB-root at `edge0_0` and a CB-edge over every link away from `edge0_0`.
-/

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory
open LeanBatfish.Theory.IndexedCBGraph

attribute [local irreducible] network snapshot

/-- The converged predicates. -/
def Q (v : Fin network.size) : Bool → RouterState → Prop
  | false => Conn v
  | true => Sel v

/-- The CB-roots: `Conn` everywhere, and `Sel` at `edge0_0` from its own `Conn`. -/
def roots : List (Root network.size Bool) :=
  (List.finRange network.size).map (fun v => ({ router := v, concl := false } : Root _ _)) ++
    [{ router := o, own := [false], concl := true }]

/-- The CB-edges into router `v`: from its neighbors one step closer to `edge0_0`. -/
def edgesOf (v : Fin network.size) : List (Edge network.size Bool) :=
  network.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size then
      if dist (kind v.val) = dist (kind l.sender) + 1 then
        some { src := ⟨l.sender, h⟩, prem := true, dst := v, own := [false], concl := true }
      else none
    else none

def edges : List (Edge network.size Bool) := (List.finRange network.size).flatMap edgesOf

theorem mem_edges {e : Edge network.size Bool} (he : e ∈ edges) :
    ∃ l ∈ network.routers[e.dst].bgpLinks, l.sender = e.src.val ∧
      dist (kind e.dst.val) = dist (kind e.src.val) + 1 ∧ e.prem = true ∧ e.own = [false] ∧
      e.concl = true := by
  obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp hv
  split at hle
  · rename_i h
    split at hle
    · rename_i hd
      cases hle
      exact ⟨l, Array.mem_toList_iff.mp hl, rfl, hd, rfl, rfl, rfl⟩
    · cases hle
  · cases hle

theorem mem_roots {r : Root network.size Bool} (hr : r ∈ roots) :
    (r.own = [] ∧ r.concl = false) ∨ (r.router = o ∧ r.own = [false] ∧ r.concl = true) := by
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨rfl, rfl⟩
  · simp only [List.mem_singleton] at h
    subst h
    exact Or.inr ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- **The CB-graph.** -/
def G : SystemCBGraph network.system (Quiet network) Bool {} where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨l, hl, hs, -⟩ := mem_edges he
    intro h
    exact (f_links e.dst l hl).2.1 (by rw [hs, h])
  inv_empty v := keepsBlockP_empty
  inv_update v Y x hx hY := by
    obtain ⟨st, hst, hu⟩ := step_of v Y x hx
    rw [hu]
    exact inv_step v Y hY hst
  root_update r hr Y x hx hY hown := by
    obtain ⟨st, hst, hu⟩ := step_of r.router Y x hx
    rw [hu]
    rcases mem_roots hr with ⟨-, hc⟩ | ⟨hro, hown', hc⟩
    · rw [hc]; exact conn_step r.router Y hst
    · rw [hc]
      have hC : Conn r.router (Y r.router) := hown false (by rw [hown']; simp)
      rw [hro] at hst hC ⊢
      exact sel_o Y hY hC hst
  edge_update e he Y x hx hY hprem hown := by
    obtain ⟨st, hst, hu⟩ := step_of e.dst Y x hx
    rw [hu]
    obtain ⟨l, hl, hs, hd, hp, ho, hc⟩ := mem_edges he
    rw [hc]
    rw [hp] at hprem
    have hC : Conn e.dst (Y e.dst) := hown false (by rw [ho]; simp)
    exact sel_edge e.src e.dst hl hs hd Y hY hprem hC hst

end FatTree.Plain.K40.Sol
