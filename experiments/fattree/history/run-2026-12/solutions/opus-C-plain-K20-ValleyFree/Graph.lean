import experiments.fattree.runs.trial.Roots

/-!
# The CB-graph

Predicates indexed by `Bool`: `false` is `Qconn` (next hops resolve), `true` is `Qsel` (a
shortest route for `dst` is selected and sent).

* roots: `Qconn v` for every router `v`; `Qsel` of `edge0_0` from its own `Qconn`;
* edges: for every other router `v`, one link from a neighbor one step closer to `edge0_0`:
  `Qsel` of the neighbor and `Qconn v` give `Qsel v`.
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory
open IndexedCBGraph

instance : DecidableEq net.system.State := inferInstanceAs (DecidableEq RouterState)

def Q (v : Fin n) : Bool → RouterState → Prop
  | false => Qconn v
  | true => Qsel v

def roots : List (Root n Bool) :=
  (List.finRange n).map (fun v => { router := v, own := [], concl := false }) ++
    [{ router := e300, own := [false], concl := true }]

/-- The edge into `v`: over its first link from a router one step closer to `edge0_0`. -/
def edgesOf (v : Fin n) : List (Edge n Bool) :=
  (net.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < n ∧ Label.down (roleOf l.sender, roleOf v.val) = true then
      some { src := ⟨l.sender, h.1⟩, prem := true, dst := v, own := [false], concl := true }
    else none).take 1

def edges : List (Edge n Bool) := (List.finRange n).flatMap edgesOf

theorem mem_edges {e : Edge n Bool} (he : e ∈ edges) :
    ∃ v : Fin n, ∃ l ∈ net.routers[v].bgpLinks, ∃ h : l.sender < n,
      Label.down (roleOf l.sender, roleOf v.val) = true ∧
      e = { src := ⟨l.sender, h⟩, prem := true, dst := v, own := [false], concl := true } := by
  unfold edges at he
  obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp he
  unfold edgesOf at hv
  have hv := List.mem_of_mem_take hv
  obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp hv
  split at hle
  · rename_i h
    exact ⟨v, l, Array.mem_toList_iff.mp hl, h.1, h.2, (Option.some.inj hle).symm⟩
  · cases hle

def G : SystemCBGraph net.system (FatTree.Quiet net) Bool {} where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne := by
    intro e he
    obtain ⟨v, l, hl, hu, _, rfl⟩ := mem_edges he
    intro h
    exact (f_link v hl).2.1 (congrArg Fin.val h)
  inv_empty := inv_empty
  inv_update := fun v Y x hx hY => inv_update v Y x hx hY
  root_update := by
    intro r hr Y x hx hY hown
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
      exact conn_update v Y x hx hY
    · simp only [List.mem_singleton] at h
      subst h
      exact sel300_update Y x hx hY (hown false (by simp))
  edge_update := by
    intro e he Y x hx hY hsrc hown
    obtain ⟨v, l, hl, hu, hd, rfl⟩ := mem_edges he
    exact sel_of_link v hl hu hd Y x hx hY hsrc (hown false (by simp))

/-- The predicates `Qsel v`, all derived in six rounds. -/
theorem closure_ok : (List.finRange n).all (fun v =>
    decide ((v, true) ∈ closure roots edges 6)) = true := by
  native_decide

theorem connected_all (v : Fin n) : Connected roots edges v true := by
  have h := List.all_eq_true.mp closure_ok v (List.mem_finRange v)
  exact connected_of_mem_closure (of_decide_eq_true h)

end FatTree.Plain.K20.Sol
