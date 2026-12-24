import experiments.fattree.runs.trial.Live
import experiments.fattree.runs.trial.Temporal
import experiments.fattree.runs.trial.Topo

/-! Assembly: every edge router eventually selects a dst route, despite failed links. -/

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

/-- Routers reached from `edge0_0` over working links, each one hop farther from it. -/
inductive Good (N : Network) (F : List (Fin N.size × Fin N.size)) : Nat → Prop
  | e00 : Good N F 300
  | step {v : Nat} (hv : v < N.size) {l : BgpLink} (hl : l ∈ (N.routers[v]'hv).bgpLinks)
      (hlt : l.sender < N.size) (hD : D N v = D N l.sender + 1)
      (hF : ((⟨l.sender, hlt⟩ : Fin N.size), (⟨v, hv⟩ : Fin N.size)) ∉ FatTree.bothWays N F)
      (hg : Good N F l.sender) : Good N F v

section
variable {N : Network} (hN : allOkB N = true) (hS : N.stepCheck = true) (he : e00OkB N = true)
  {F : List (Fin N.size × Fin N.size)} {ψ : Schedule N.size}
  (hψ : ψ.FairExcept (FatTree.bothWays N F)) {env : N.system.Env} (henv : ∀ t i, env t i = #[])
  (hself : ∀ v, (v, v) ∉ FatTree.bothWays N F)
include hN hS henv

theorem inv_always : ∀ t j, Inv N j (N.system.run ψ env N.init t j) := by
  refine N.system.run_invariant_adm (fun i x => x = #[]) (Inv N) N.init ?_ ?_ ψ env henv
  · intro i; exact ⟨by simp [Network.init], by simp [Network.init]⟩
  · intro i Y x hx hY; subst hx; exact inv_update hN hS i Y hY

include hψ in
theorem conn_ev (v : Fin N.size) : EvFor N.system ψ env N.init v (Conn N v) :=
  evFor_of_reads N.system (Inv N) (inv_always hN hS henv) v [] (fun k => Conn N k) (Conn N v)
    (by simp) (by simp) (hψ.1 v) (fun Y t _ _ => by rw [henv]; exact conn_update hN hS v Y)

include he hψ hself in
theorem good_sel {v : Nat} (hg : Good N F v) (hv : v < N.size) :
    EvFor N.system ψ env N.init ⟨v, hv⟩ (Sel N ⟨v, hv⟩) := by
  induction hg with
  | e00 =>
    refine evFor_of_reads N.system (Inv N) (inv_always hN hS henv) ⟨300, hv⟩ [⟨300, hv⟩]
      (fun k => Conn N k) _ (by simpa using conn_ev hN hS hψ henv ⟨300, hv⟩)
      (by simpa using hψ.2 _ _ (hself _)) (hψ.1 _) (fun Y t hY hQ => ?_)
    rw [henv]
    exact sel_e00 hN hS he hv Y hY (hQ _ (by simp))
  | step hv' hl hlt hD hF hg ih =>
    rename_i v' l
    have hne : v' ≠ l.sender := by intro h; rw [h] at hD; omega
    let kk : Fin N.size := ⟨l.sender, hlt⟩
    refine evFor_of_reads N.system (Inv N) (inv_always hN hS henv) ⟨v', hv⟩ [⟨v', hv⟩, kk]
      (fun k x => if k.val = l.sender then Sel N k x else Conn N k x) _ ?_ ?_ (hψ.1 _)
      (fun Y t hY hQ => ?_)
    · intro k hk
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
      rcases hk with rfl | rfl
      · have := conn_ev hN hS hψ henv ⟨v', hv⟩
        obtain ⟨T, hT⟩ := this
        exact ⟨T, fun t ht => by simp only [hne, ite_false]; exact hT t ht⟩
      · obtain ⟨T, hT⟩ := ih hlt
        exact ⟨T, fun t ht => by simp only [kk, ite_true]; exact hT t ht⟩
    · intro k hk
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
      rcases hk with rfl | rfl
      · exact hψ.2 _ _ (hself _)
      · exact hψ.2 _ _ hF
    · rw [henv]
      have h1 := hQ ⟨v', hv⟩ (by simp)
      have h2 := hQ kk (by simp)
      simp only [hne, ite_false] at h1
      simp only [kk, ite_true] at h2
      exact sel_update hN hS ⟨v', hv⟩ hl hlt hD Y hY h1 h2

end

end FatTree.Plain.K20.Proof

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

theorem pigeon (L : List Nat) (hL : L.length < 10) : ∃ j, j < 10 ∧ j ∉ L := by
  apply Classical.byContradiction
  intro h
  have hsub : List.range 10 ⊆ L := by
    intro j hj
    have hj := List.mem_range.mp hj
    apply Classical.byContradiction
    intro hn
    exact h ⟨j, hj, hn⟩
  have := List.Nodup.length_le_of_subset List.nodup_range hsub
  simp at this
  omega

theorem linkB_spec {N : Network} {a b : Nat} (hb : b < N.size) (h : linkB N a b = true) :
    ∃ l ∈ (N.routers[b]'hb).bgpLinks, l.sender = a := by
  unfold linkB at h
  rw [Array.getElem?_eq_getElem hb] at h
  simp only [Array.any_eq_true, beq_iff_eq] at h
  obtain ⟨i, hi, he⟩ := h
  exact ⟨_, Array.getElem_mem hi, he⟩

theorem not_mem_bothWays {N : Network} {F : List (Fin N.size × Fin N.size)} {j : Nat}
    (hj : ∀ p ∈ F, lab N p.1 p.2 ≠ j) {a b : Fin N.size} (hab : lab N a b = j)
    (hba : lab N b a = j) : (a, b) ∉ FatTree.bothWays N F := by
  intro h
  unfold FatTree.bothWays at h
  simp only [List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at h
  obtain ⟨⟨x, y⟩, hxy, h⟩ := h
  rcases h with h | h
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hj _ hxy hab
  · simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hj _ hxy hba

/-- Along a path of working links each one hop farther, every router is `Good`. -/
theorem chain_good {N : Network} {F : List (Fin N.size × Fin N.size)} {j : Nat}
    (hj : ∀ p ∈ F, lab N p.1 p.2 ≠ j) :
    ∀ (P : List Nat) (a : Nat), chainB N j (a :: P) = true → Good N F a →
      ∀ x ∈ a :: P, Good N F x
  | [], a, _, ha, x, hx => by simp at hx; subst hx; exact ha
  | b :: P, a, h, ha, x, hx => by
    simp only [chainB, stepB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hlk, hD⟩, hab⟩, hba⟩, hb⟩, ha'⟩, hrest⟩ := h
    obtain ⟨l, hl, rfl⟩ := linkB_spec hb hlk
    have hgb : Good N F b := Good.step hb hl ha' hD
      (not_mem_bothWays (a := ⟨l.sender, ha'⟩) (b := ⟨b, hb⟩) hj hab hba) ha
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact chain_good hj P b hrest hgb x hx

/-- Every edge router is `Good` when at most 9 links fail. -/
theorem edge_good {N : Network} (hp : pathsOkB N = true) {F : List (Fin N.size × Fin N.size)}
    (hk : F.length ≤ 9) (e : Fin N.size) (he : FatTree.IsEdge N e) : Good N F e := by
  obtain ⟨j, hj10, hjL⟩ := pigeon (F.map fun p => lab N p.1 p.2) (by simp; omega)
  have hj : ∀ p ∈ F, lab N p.1 p.2 ≠ j := by
    intro p hp' heq; exact hjL (List.mem_map.mpr ⟨p, hp', heq⟩)
  have h := all_range (n := N.size) (f := pathOkAt N) hp e.val e.isLt
  unfold pathOkAt at h
  rw [Array.getElem?_eq_getElem e.isLt] at h
  have hed : FatTree.tier (N.routers[e.val]'e.isLt).config.hostname = some 0 := he
  simp only [hed, bne_self_eq_false, Bool.false_or, List.all_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hhead, hlast⟩, hchain⟩ := h j hj10
  generalize pathOf N e j = P at hhead hlast hchain
  cases P with
  | nil => simp at hhead
  | cons a P =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    exact chain_good hj P 300 hchain Good.e00 e (List.mem_of_getLast? hlast)

end FatTree.Plain.K20.Proof

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

theorem no_self {N : Network} (hns : noSelfB N = true) {F : List (Fin N.size × Fin N.size)}
    (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2) (v : Fin N.size) : (v, v) ∉ FatTree.bothWays N F := by
  intro h
  unfold FatTree.bothWays at h
  simp only [List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at h
  obtain ⟨⟨x, y⟩, hxy, h⟩ := h
  have hxy' : x = y := by
    rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> rw [← h.1, ← h.2]
  subst hxy'
  obtain ⟨l, hl, hs⟩ := hF _ hxy
  have h := all_range (n := N.size) (f := noSelfAt N) hns x.val x.isLt
  unfold noSelfAt at h
  rw [Array.getElem?_eq_getElem x.isLt] at h
  simp only [Array.all_eq_true', bne_iff_ne, ne_eq] at h
  exact h l hl hs

/-- The theorem, for any network that passes the checks. -/
theorem reach_of_checks (N : Network) (hN : allOkB N = true) (hS : N.stepCheck = true)
    (he : e00OkB N = true) (hp : pathsOkB N = true) (hns : noSelfB N = true)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2)
    (hk : F.length ≤ 9) :
    N.system.EventuallyStableExcept (FatTree.bothWays N F) (FatTree.Quiet N) N.init
      (FatTree.ReachDespiteFailures.Requirement N) := by
  intro ψ hψ env henv
  have henv' : ∀ t i, env t i = #[] := henv
  have hself := no_self hns hF
  obtain ⟨T, hT⟩ := evFor_all N.system (List.finRange N.size)
    (fun i x => FatTree.IsEdge N i → ∃ r, FatTree.Selects x r) (fun i _ => by
      by_cases hi : FatTree.IsEdge N i
      · obtain ⟨T, hT⟩ := good_sel hN hS he hψ henv' hself (edge_good hp hk i hi) i.isLt
        refine ⟨T, fun t ht _ => ?_⟩
        obtain ⟨_, ⟨r, hr, hrd, _⟩, _⟩ := hT t ht
        exact ⟨r, hr, hrd⟩
      · exact ⟨0, fun _ _ h => absurd h hi⟩)
  exact ⟨T, fun t ht i hi => hT i (List.mem_finRange i) t ht hi⟩

end FatTree.Plain.K20.Proof
