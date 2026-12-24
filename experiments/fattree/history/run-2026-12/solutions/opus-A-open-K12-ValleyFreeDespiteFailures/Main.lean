import experiments.fattree.runs.trial.Step
import experiments.fattree.runs.trial.Chains
import experiments.fattree.runs.trial.Live

/-!
# The property, for any network that passes the checks
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

variable {N : Network} {UU : Array (Array Route)}

theorem upDown_of {l : List Nat} (h : upDownB l = true) : FatTree.UpThenDown l := by
  simp only [upDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, -, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem vf_of (hv : vfCheck N UU = true) (i : Fin N.size) {r : Route} (hr : r ∈ U UU i.val)
    (hn : r.network = FatTree.dst) : FatTree.ValleyFree N i r := by
  simp only [vfCheck, List.all_eq_true, Array.all_eq_true'] at hv
  have := hv i (List.mem_finRange i) r hr
  simp only [blk_iff.mpr hn, Bool.not_true, Bool.false_or] at this
  unfold vfB at this
  split at this
  · exact ⟨_, ‹_›, upDown_of this⟩
  · cases this

theorem ev_list {n : Nat} (Q : Fin n → Nat → Prop) :
    ∀ L : List (Fin n), (∀ i ∈ L, ∃ T, ∀ t, T ≤ t → Q i t) → ∃ T, ∀ t, T ≤ t → ∀ i ∈ L, Q i t
  | [], _ => ⟨0, fun _ _ _ h => by cases h⟩
  | a :: L, h => by
    obtain ⟨T1, h1⟩ := h a List.mem_cons_self
    obtain ⟨T2, h2⟩ := ev_list Q L (fun i hi => h i (List.mem_cons_of_mem _ hi))
    refine ⟨max T1 T2, fun t ht i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h1 t (by omega)
    · exact h2 t (by omega) i hi

theorem main (h1 : allChecksB N UU = true) (h2 : vfCheck N UU = true) (h3 : chainCheck N UU = true)
    (h4 : originCheck N = true) (F : List (Fin N.size × Fin N.size))
    (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2) (hk : F.length ≤ 5) :
    N.system.EventuallyStableExcept (FatTree.bothWays N F) (FatTree.Open N) N.init
      (FatTree.ValleyFreeDespiteFailures.Requirement N) := by
  intro ψ hψ env henv
  obtain ⟨hlive, hfresh⟩ := hψ
  let run := N.system.run ψ env N.init
  have hinv : ∀ t k, Inv N UU k (run t k) :=
    N.system.run_invariant_adm (FatTree.Open N) (Inv N UU) N.init (fun _ => keepsBlock_empty)
      (fun i Y x hx hY => inv_update h1 i Y hx hY) ψ env henv
  have hself : ∀ i, ψ.Fresh i i := by
    intro i
    apply hfresh i i
    intro hm
    simp only [FatTree.bothWays, List.mem_flatMap] at hm
    obtain ⟨⟨u, v⟩, hl, hm⟩ := hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    have hlink := hF (u, v) hl
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      obtain ⟨l, hlm, hls⟩ := hlink
      obtain ⟨hshape, -, -⟩ := (checks_of h1).2 i
      exact ((shapeFacts hshape).links l hlm).1 hls
  have hshape : ∀ i, ∃ T, ∀ t, T ≤ t → Shape N i (run t i) := fun i =>
    N.system.eventually_of_step ψ env N.init i (hlive i) [] (by simp) (fun _ _ => True) 0
      (by simp) (Shape N i) (fun t _ => shape_update h1 i _ (henv _ _))
  -- one link of a chain
  have hstep : ∀ (i j : Fin N.size) (l : BgpLink), l ∈ N.routers[i].bgpLinks →
      propB N UU j.val N.routers[i] l = true → ψ.Fresh i j →
      (∃ T, ∀ t, T ≤ t → Shape N j (run t j) ∧ Has (run t j)) →
      ∃ T, ∀ t, T ≤ t → Shape N i (run t i) ∧ Has (run t i) := by
    intro i j l hl hprop hij ⟨T1, hT1⟩
    obtain ⟨T2, hT2⟩ := hshape i
    refine N.system.eventually_of_step ψ env N.init i (hlive i) [i, j] ?_
      (fun k x => Shape N k x ∧ (k = j → Has x)) (max T1 T2) ?_ (fun x => Shape N i x ∧ Has x) ?_
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact hself k
      · exact hij
    · intro k hk t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · refine ⟨hT2 t (by omega), fun hkj => ?_⟩
        subst hkj; exact (hT1 t (by omega)).2
      · exact ⟨(hT1 t (by omega)).1, fun _ => (hT1 t (by omega)).2⟩
    · intro t hR
      have hi := hR i (by simp)
      have hj := hR j (by simp)
      exact ⟨shape_update h1 i _ (henv _ _),
        has_update h1 i _ (henv _ _) (fun k => hinv _ k) j l hl hprop hj.1 (hj.2 rfl) hi.1⟩
  -- the origin
  unfold originCheck at h4
  split at h4
  case h_2 => cases h4
  rename_i o ho
  have hEo : ∃ T, ∀ t, T ≤ t → Shape N o (run t o) ∧ Has (run t o) := by
    obtain ⟨T2, hT2⟩ := hshape o
    refine N.system.eventually_of_step ψ env N.init o (hlive o) [o] ?_ (fun k x => Shape N k x) T2
      ?_ (fun x => Shape N o x ∧ Has x) ?_
    · intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk; exact hself k
    · intro k hk t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk
      exact hT2 t ht
    · intro t hR
      exact ⟨shape_update h1 o _ (henv _ _), origin_update h1 o _ (henv _ _) h4 (hR o (by simp))⟩
  -- along a chain
  have hpath : ∀ (vs : List (Fin N.size)) (v : Fin N.size),
      (∀ ab ∈ linksOf (v :: vs), (∃ l ∈ N.routers[ab.2].bgpLinks,
        propB N UU ab.1.val N.routers[ab.2] l = true) ∧ ψ.Fresh ab.2 ab.1) →
      (∃ T, ∀ t, T ≤ t → Shape N v (run t v) ∧ Has (run t v)) →
      ∀ w, (v :: vs).getLast? = some w → ∃ T, ∀ t, T ≤ t → Shape N w (run t w) ∧ Has (run t w) := by
    intro vs
    induction vs with
    | nil => intro v _ hv w hw; simp at hw; subst hw; exact hv
    | cons v' vs ih =>
      intro v hl hv w hw
      have h0 := hl (v, v') (by simp [linksOf])
      obtain ⟨⟨l, hlm, hp⟩, hfr⟩ := h0
      refine ih v' (fun ab hab => hl ab ?_) (hstep v' v l hlm hp hfr hv) w ?_
      · show ab ∈ (v, v') :: linksOf (v' :: vs)
        exact List.mem_cons_of_mem _ hab
      · simpa [List.getLast?_cons_cons] using hw
  -- every edge router
  have hedge : ∀ i, FatTree.IsEdge N i → ∃ T, ∀ t, T ≤ t → Has (run t i) := by
    intro i hi
    simp only [chainCheck, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      Bool.and_eq_true, decide_eq_true_eq] at h3
    rcases h3 i (List.mem_finRange i) with h | ⟨⟨hlen, hall⟩, hdisj⟩
    · exact absurd hi h
    obtain ⟨p, hp, hsurv⟩ := exists_survivor (chainsOf N i) hdisj F (by omega)
    have hpc := hall p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hpc
    obtain ⟨hok, hlast⟩ := hpc
    simp only [pathOkB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Array.any_eq_true'] at hok
    obtain ⟨hhead, hlinks⟩ := hok
    match p, hhead, hlast, hsurv, hlinks with
    | v :: vs, hhead, hlast, hsurv, hlinks =>
      have hvo : v = o := by
        rw [ho] at hhead; simp at hhead; exact Fin.ext hhead
      subst hvo
      obtain ⟨w, hw, hwi⟩ : ∃ w, (v :: vs).getLast? = some w ∧ w = i := by
        cases h : (v :: vs).getLast? with
        | none => simp at h
        | some w => rw [h] at hlast; simp at hlast; exact ⟨w, rfl, Fin.ext hlast⟩
      subst hwi
      obtain ⟨T, hT⟩ := hpath vs v (fun ab hab => ⟨hlinks ab hab,
        hfresh ab.1 ab.2 (not_mem_bothWays_of_surv hsurv hab)⟩) hEo w hw
      exact ⟨T, fun t ht => (hT t ht).2⟩
  obtain ⟨T, hT⟩ := ev_list (fun i t => FatTree.IsEdge N i → Has (run t i)) (List.finRange N.size)
    (fun i _ => by
      by_cases hi : FatTree.IsEdge N i
      · obtain ⟨T, hT⟩ := hedge i hi
        exact ⟨T, fun t ht _ => hT t ht⟩
      · exact ⟨0, fun t _ h => absurd h hi⟩)
  refine ⟨T, fun t ht => ⟨fun i hi => ?_, fun i r hr => ?_⟩⟩
  · obtain ⟨r, hr, hrn⟩ := hT t ht i (List.mem_finRange i) hi
    exact ⟨r, hr, hrn⟩
  · exact vf_of h2 i ((Every.ofKeeps (hinv t i)).2.2.1 r hr.1 (blk_iff.mpr hr.2)) hr.2

theorem main_of_fullCheck (h : fullCheck N = true) (F : List (Fin N.size × Fin N.size))
    (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2) (hk : F.length ≤ 5) :
    N.system.EventuallyStableExcept (FatTree.bothWays N F) (FatTree.Open N) N.init
      (FatTree.ValleyFreeDespiteFailures.Requirement N) := by
  simp only [fullCheck, Bool.and_eq_true] at h
  exact main h.1.1.1 h.1.1.2 h.1.2 h.2 F hF hk

end FatTreeProof
