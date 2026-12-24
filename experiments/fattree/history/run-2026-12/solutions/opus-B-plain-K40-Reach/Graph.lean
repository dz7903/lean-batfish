import experiments.fattree.runs.trial.Conditions

/-!
# The CB-graph, and `Reach` from it

`cbGraph` is the system CB-graph of a network that passes `allChecks`; `reach_of_checks`
concludes eventual stability of `Reach` from it with `SystemCBGraph.eventuallyStable`, the
connectivity of the targets coming from chains checked by `chainsCheck`.
-/

namespace FatTree.PlainReach

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

variable {N : Network} {P : Params}

theorem facts_of_checks (hall : allChecks N P = true) :
    N.stepCheck = true ∧ ∀ v, RouterFacts N P v := by
  simp only [allChecks, Bool.and_eq_true, List.all_eq_true] at hall
  exact ⟨hall.1, fun v => routerFacts (hall.2 v (List.mem_finRange v))⟩

theorem inv_init (v : Fin N.size) : Inv N P v {} := by
  refine ⟨allFwd_empty, ?_, ?_⟩ <;> simp

theorem mem_edges {e : Edge N.size Idx} (he : e ∈ edges N P) :
    ∃ v : Fin N.size, ∃ h : v.val ≠ P.o ∧ P.parent v.val < N.size,
      e = { src := ⟨P.parent v.val, h.2⟩, prem := .sel, dst := v, own := [.conn], concl := .sel } := by
  simp only [edges, List.mem_filterMap, List.mem_finRange, true_and] at he
  obtain ⟨v, hv⟩ := he
  split at hv
  · rename_i h
    exact ⟨v, h, (Option.some.inj hv).symm⟩
  · cases hv

/-- **The CB-graph** of a network that passes the checks. -/
def cbGraph (ho : P.o < N.size) (hall : allChecks N P = true) :
    SystemCBGraph N.system (Quiet N) Idx ({} : RouterState) where
  Inv := Inv N P
  Q := Q N P
  roots := roots P ho
  edges := edges N P
  edge_ne e he := by
    obtain ⟨v, h, rfl⟩ := mem_edges he
    obtain ⟨_, l, _, hl1, hl2⟩ := ((facts_of_checks hall).2 v).other h.1
    intro heq
    have := congrArg Fin.val heq
    simp only at this
    rw [hl1, this] at hl2
    omega
  inv_empty v := inv_init v
  inv_update v Y x hx hY := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, hst, heq⟩ := update_step (facts_of_checks hall).1 v Y
    rw [heq]
    exact inv_step (facts_of_checks hall).2 hY hst
  root_update r hr Y x hx hY hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, hst, heq⟩ := update_step (facts_of_checks hall).1 r.router Y
    rw [heq]
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · exact conn_step (facts_of_checks hall).2 hY hst
    · exact sel_origin (facts_of_checks hall).2 hY rfl (hown .conn (by simp)) hst
  edge_update e he Y x hx hY hprem hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨v, h, rfl⟩ := mem_edges he
    obtain ⟨st, hst, heq⟩ := update_step (facts_of_checks hall).1 v Y
    rw [heq]
    obtain ⟨_, l, hl, hl1, hl2⟩ := ((facts_of_checks hall).2 v).other h.1
    exact sel_edge (facts_of_checks hall).2 hY h.1 hl hl1 (by rw [hl2, hl1]) hprem
      (hown .conn (by simp)) hst

instance (N : Network) : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)

/-- **`Reach` is eventually stable** in a network that passes the checks, by the CB-graph. -/
theorem reach_of_checks (ho : P.o < N.size) (hall : allChecks N P = true)
    (hch : chainsCheck P ho = true) :
    N.system.EventuallyStable (Quiet N) N.init (Reach.Requirement N) := by
  refine (cbGraph ho hall).eventuallyStable (X := N.init) (fun v => inv_init v) (targets N)
    (fun f hf => ?_) (Reach.Requirement N) ?_
  · simp only [chainsCheck, List.all_eq_true] at hch
    have := connected_of_chainsOk (F := []) (hch f hf) [] (Nat.le_refl 0) (by simp)
    exact (by simpa using this : Connected (roots P ho) (edges N P) f.1 f.2)

  · intro Y _ hQ i
    have := hQ (i, .sel) (by simp [targets])
    obtain ⟨⟨r, hr, hrd⟩, _⟩ := this
    exact ⟨r, hr, hrd⟩

end FatTree.PlainReach
