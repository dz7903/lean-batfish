import experiments.fattree.runs.trial.Spread
import experiments.fattree.runs.trial.Runs

/-! Runs: the invariant at all times, and routes for the destination spreading. -/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree.Trial

section
variable {N : Network} (hc : allChecks N = true) (F : List (Fin N.size × Fin N.size))
  (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2) (ψ : Schedule N.size)
  (hψ : ψ.FairExcept (FatTree.bothWays N F)) (env : N.system.Env)
  (henv : ∀ t i, FatTree.Quiet N i (env t i))

include hc henv in
theorem inv_always : ∀ t (i : Fin N.size), Inv N i (N.system.run ψ env N.init t i) := by
  refine N.system.run_invariant_adm (FatTree.Quiet N) (fun i x => Inv N i x) N.init
    (fun i => inv_empty i) ?_ ψ env henv
  intro i Y x hx hY
  have hx : x = #[] := hx
  subst hx
  exact inv_update hc i Y hY

theorem mem_bothWays {x : Fin N.size × Fin N.size} (h : x ∈ FatTree.bothWays N F) :
    ∃ y ∈ F, x = y ∨ x = (y.2, y.1) := by
  unfold FatTree.bothWays at h
  obtain ⟨⟨a, b⟩, hy, hx⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  exact ⟨(a, b), hy, hx⟩

include hc hF in
theorem self_not_failed (i : Fin N.size) : (i, i) ∉ FatTree.bothWays N F := by
  intro h
  obtain ⟨y, hy, hxy⟩ := mem_bothWays F h
  obtain ⟨-, -, -, -, -, hper, -⟩ := checks_parts hc
  have hl := hF y hy
  have : y.1 = i ∧ y.2 = i := by
    rcases hxy with h | h
    · exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
    · exact ⟨(congrArg Prod.snd h).symm, (congrArg Prod.fst h).symm⟩
  obtain ⟨h1, h2⟩ := this
  rw [h1, h2] at hl
  obtain ⟨l, hl, hs⟩ := hl
  exact (per_parts (hper i)).2.1 l hl hs

/-- Router `i` selects a route for the destination from some time on. -/
def R (i : Fin N.size) : Prop :=
  ∃ T, ∀ t, T ≤ t → HasRoute (N.system.run ψ env N.init t i)

include hc hF hψ henv in
theorem q0_eventually (i : Fin N.size) :
    ∃ T, ∀ s, T ≤ s → Q0 N i (N.system.run ψ env N.init (ψ.dataTime s i i) i) := by
  refine fresh_reads N.system ψ env N.init (hψ.2 i i (self_not_failed hc F hF i)) ?_
  refine eventually_forever N.system ψ env N.init i (Q0 N i) 0 (hψ.1 i) fun s _ _ => ?_
  have hx : env (s + 1) i = #[] := henv _ _
  rw [hx]
  exact q0_update hc i _

include hc hF hψ henv in
theorem e_live (i : Fin N.size) (hi : i.val = E) : R ψ env i := by
  obtain ⟨T, hT⟩ := q0_eventually hc F hF ψ hψ env henv i
  refine eventually_forever N.system ψ env N.init i HasRoute T (hψ.1 i) fun s hle _ => ?_
  have hx : env (s + 1) i = #[] := henv _ _
  rw [hx]
  exact e_update hc i hi _ (hT _ (by omega))

include hc hF hψ henv in
theorem hop_live {k i : Fin N.size} (hk : R ψ env k) {l : BgpLink}
    (hl : l ∈ N.routers[i].bgpLinks) (hs : l.sender = k.val)
    (hg : goodLinkIn N.routers N.routers[i] l = true) (hnf : (k, i) ∉ FatTree.bothWays N F) :
    R ψ env i := by
  obtain ⟨T1, hT1⟩ := fresh_reads N.system ψ env N.init (hψ.2 k i hnf) hk
  obtain ⟨T2, hT2⟩ := q0_eventually hc F hF ψ hψ env henv i
  refine eventually_forever N.system ψ env N.init i HasRoute (max T1 T2) (hψ.1 i) fun s hle _ => ?_
  have hx : env (s + 1) i = #[] := henv _ _
  rw [hx]
  have hks : l.sender < N.size := hs ▸ k.isLt
  have hkk : (⟨l.sender, hks⟩ : Fin N.size) = k := Fin.ext hs
  refine hop_update hc i _ (fun j => inv_always hc ψ env henv _ j) (hT2 _ (by omega)) hl hg hks ?_
  rw [hkk]
  exact hT1 _ (by omega)

end

end FatTree.Guarded.K12.Trial
