import experiments.fattree.runs.trial.Conv

/-!
# The CB-graph of the fat tree

Predicates: `false` is `Base`, `true` is `Conv`. CB-roots: `Base` at every router (needs
nothing), `Conv` at `edge0_0` (needs its own `Base`). CB-edges: `Conv` from `u` to `v` for each
BGP link with `dist v = dist u + 1` (needs `v`'s own `Base`).
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-- The converged predicates. -/
def Q (v : Fin network.size) : Bool → RouterState → Prop
  | false => Base v
  | true => Conv v

def r12 : Fin network.size := ⟨12, by rw [size_eq]; decide⟩

def roots : List (Root network.size Bool) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := false }) ++
    [{ router := r12, own := [false], concl := true }]

/-- The CB-edges of router `v`, one per neighbor closer to `edge0_0`. -/
def edgesOf (v : Fin network.size) : List (Edge network.size Bool) :=
  network.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size then
      if dist v.val = dist l.sender + 1 then
        some { src := ⟨l.sender, h⟩, prem := true, dst := v, own := [false], concl := true }
      else none
    else none

def edges : List (Edge network.size Bool) := (List.finRange network.size).flatMap edgesOf

theorem mem_edges {e : Edge network.size Bool} (he : e ∈ edges) :
    ∃ v l, l ∈ network.routers[v].bgpLinks ∧ e.src.val = l.sender ∧ e.dst = v ∧
      dist v.val = dist l.sender + 1 ∧ e.prem = true ∧ e.own = [false] ∧ e.concl = true := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and] at he
  obtain ⟨v, he⟩ := he
  simp only [edgesOf, List.mem_filterMap] at he
  obtain ⟨l, hl, he⟩ := he
  split at he
  · split at he
    · rename_i h hd
      simp only [Option.some.injEq] at he
      subst he
      exact ⟨v, l, Array.mem_toList_iff.mp hl, rfl, rfl, hd, rfl, rfl, rfl⟩
    · cases he
  · cases he

/-- **The CB-graph.** -/
def graph : SystemCBGraph network.system (Quiet network) Bool ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne := by
    intro e he
    obtain ⟨v, l, hl, hs, hd, -⟩ := mem_edges he
    intro h
    have := (link_checks v l hl).2.1
    rw [← hs, h, hd] at this
    exact this rfl
  inv_empty := fun _ => keepsBlockP_empty
  inv_update := inv_update
  root_update := by
    intro r hr Y x hx hY hown
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · exact base_update v Y x hx
    · exact origin_conv rfl Y x hx hY (hown false (by simp))
  edge_update := by
    intro e he Y x hx hY hprem hown
    obtain ⟨v, l, hl, hs, hdst, hdist, hpr, how, hco⟩ := mem_edges he
    subst hdst
    rw [hpr] at hprem
    rw [hco]
    rw [how] at hown
    have hu : (⟨l.sender, by rw [← hs]; exact e.src.isLt⟩ : Fin network.size) = e.src := Fin.ext hs.symm
    rw [← hu] at hprem
    exact edge_conv hl rfl hdist Y x hx hY hprem (hown false (by simp))

end FatTree.Plain.K4.Sol
