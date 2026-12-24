import experiments.fattree.runs.trial.Root

/-!
# The CB-graph, and the property from it, for any network that passes the checks (`Hyps`)
-/

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning FatTree
  IndexedCBGraph

section
variable {N : Network} {U Rr : Nat → Array Route} {e00 : Fin N.size}
  {E : List (IndexedCBGraph.Edge N.size Bool)}

theorem inv_init (v : Fin N.size) : Inv N U v ({} : RouterState) :=
  ⟨keepsBlock_empty, by simp [AllFwd, RouterState.routes, Every], #[], by
    rfl⟩

/-- The CB-graph: roots give every router its own predicate (`QF`) and `edge0_0` its route;
edges carry routes from router to router. -/
def graph (H : Hyps N U Rr e00 E) :
    SystemCBGraph N.system (Quiet N) Bool ({} : RouterState) where
  Inv := Inv N U
  Q := Q N Rr
  roots := rootsL N e00
  edges := E
  edge_ne e he := (H.edges e he).2.2.2.2.1
  inv_empty v := inv_init v
  inv_update v Y x hx hY := by
    obtain ⟨st, hst, heq⟩ := update_step H v Y hx
    show Inv N U v (N.system.update v Y x)
    rw [heq]; exact inv_step H hx hY hst
  root_update r hr Y x hx hY hown := by
    simp only [rootsL, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with rfl | ⟨v, rfl⟩
    · have hq : QF N Rr e00 (Y e00) := by
        have := hown false (by simp)
        simpa [Q] using this
      show Q N Rr e00 true (N.system.update e00 Y x)
      simp only [Q, ite_true]
      exact root_qt H hx hY hq
    · show Q N Rr v false (N.system.update v Y x)
      obtain ⟨st, hst, heq⟩ := update_step H v Y hx
      simp only [Q, Bool.false_eq_true, ite_false]
      rw [heq]; exact qf_step H hx hY hst
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨hprem, hconcl, hownl, hs⟩ := H.edges e he
    have hq : QF N Rr e.dst (Y e.dst) := by
      have := hown false (by simp [hownl])
      simpa [Q] using this
    have hp : QT N e.src (Y e.src) := by
      have := hsrc; simp only [Q, hprem, ite_true] at this; exact this
    show Q N Rr e.dst e.concl (N.system.update e.dst Y x)
    simp only [Q, hconcl, ite_true]
    exact edge_qt H hs hx hY hp hq

/-- **The property**, for a network that passes the checks and whose CB-graph connects every
router's route to the roots. -/
theorem valleyFree_of (H : Hyps N U Rr e00 E)
    (hconn : ∀ v : Fin N.size, Connected (rootsL N e00) E v true) :
    N.system.EventuallyStable (Quiet N) N.init (ValleyFree.Requirement N) := by
  refine (graph H).eventuallyStable (fun v => inv_init v)
    ((List.finRange N.size).map fun v => (v, true)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    exact hconn v
  · intro Y hY hQ i
    have hq : QT N i (Y i) := by
      have := hQ (i, true) (by simp)
      simpa [graph, Q] using this
    obtain ⟨r, hr, hrd, _⟩ := hq
    refine ⟨⟨r, hr, hrd⟩, fun r' hr' => ?_⟩
    have hU : r' ∈ U i := (Every.ofKeeps (hY i).1).2.2.1 r' hr'.1 (inBlock_dst hr'.2)
    exact H.vf i r' hU hr'.2

end

end FatTree.Irregular.K12.Sol
