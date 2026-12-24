import experiments.fattree.runs.trial.Steps

/-!
# Runs: from single updates to eventually stable selection
-/

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

attribute [local irreducible] network

/-! ## Chains and failed links -/

def hitB (f : Nat × Nat) (c : List Nat) : Bool :=
  (links c).any fun (a, b) => (f.1 == a && f.2 == b) || (f.1 == b && f.2 == a)

theorem hit_disj {f : Nat × Nat} {c d : List Nat} (h1 : hitB f c = true) (h2 : hitB f d = true) :
    disjB c d = false := by
  unfold hitB at h1 h2
  rw [List.any_eq_true] at h1 h2
  obtain ⟨⟨a, b⟩, hab, h1⟩ := h1
  obtain ⟨⟨a', b'⟩, hab', h2⟩ := h2
  rw [Bool.eq_false_iff]
  intro hd
  unfold disjB at hd
  rw [List.all_eq_true] at hd
  have := hd (a, b) hab
  rw [List.all_eq_true] at this
  have := this (a', b') hab'
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_iff_ne, ne_eq] at h1 h2 this
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq] at this
  omega

theorem pwB_cons {c : List Nat} {cs : List (List Nat)} :
    pwB (c :: cs) = true ↔ cs.all (disjB c) = true ∧ pwB cs = true := by
  simp [pwB]

theorem pwB_filter (p : List Nat → Bool) : ∀ Cs : List (List Nat), pwB Cs = true →
    pwB (Cs.filter p) = true := by
  intro Cs
  induction Cs with
  | nil => simp [pwB]
  | cons c cs ih =>
    intro h
    rw [pwB_cons] at h
    rw [List.filter_cons]
    split
    · rw [pwB_cons]
      refine ⟨?_, ih h.2⟩
      rw [List.all_eq_true] at h ⊢
      intro d hd
      exact h.1 d (List.mem_filter.mp hd).1
    · exact ih h.2

theorem filter_len (f : Nat × Nat) : ∀ Cs : List (List Nat), pwB Cs = true →
    Cs.length ≤ (Cs.filter (fun c => !hitB f c)).length + 1 := by
  intro Cs
  induction Cs with
  | nil => simp
  | cons c cs ih =>
    intro h
    rw [pwB_cons] at h
    rw [List.filter_cons]
    by_cases hc : hitB f c = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have : cs.filter (fun c => !hitB f c) = cs := by
        rw [List.filter_eq_self]
        intro d hd
        rw [List.all_eq_true] at h
        have hdj := h.1 d hd
        cases hdh : hitB f d
        · rfl
        · rw [hit_disj hc hdh] at hdj; cases hdj
      rw [this]; exact Nat.le_refl _
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.not_false, ↓reduceIte, List.length_cons]
      have := ih h.2
      omega

theorem pigeon : ∀ (F : List (Nat × Nat)) (Cs : List (List Nat)), pwB Cs = true →
    F.length < Cs.length → ∃ c ∈ Cs, ∀ f ∈ F, hitB f c = false := by
  intro F
  induction F with
  | nil =>
    intro Cs _ hl
    match Cs, hl with
    | c :: _, _ => exact ⟨c, by simp, by simp⟩
  | cons f F ih =>
    intro Cs hpw hl
    have h1 := filter_len f Cs hpw
    obtain ⟨c, hc, hcF⟩ := ih (Cs.filter (fun c => !hitB f c)) (pwB_filter _ Cs hpw)
      (by simp only [List.length_cons] at hl; omega)
    have hc' := List.mem_filter.mp hc
    refine ⟨c, hc'.1, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · simpa using hc'.2
    · exact hcF g hg

/-! ## Dynamics -/

section
variable (F : List (Fin n × Fin n)) (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2)
  (ψ : Schedule n) (hψ : ψ.FairExcept (FatTree.bothWays network F))
  (env : network.system.Env) (henv : ∀ t i, FatTree.Quiet network i (env t i))

/-- The states at time `t`. -/
abbrev X (t : Nat) : Fin n → RouterState := network.system.run ψ env network.init t

theorem run_succ (t : Nat) (i : Fin n) :
    X ψ env (t + 1) i = if ψ.active (t + 1) i then
      network.system.update i (fun k => X ψ env (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else X ψ env t i := by
  exact congrFun (System.run.eq_2 network.system ψ env network.init t) i

theorem persist (i : Fin n) (Q : RouterState → Prop) (t0 : Nat) (h0 : ψ.active t0 i = true)
    (hpos : 0 < t0)
    (hstep : ∀ s, t0 ≤ s + 1 → ψ.active (s + 1) i = true →
      Q (network.system.update i (fun k => X ψ env (ψ.dataTime (s + 1) i k) k) (env (s + 1) i))) :
    ∀ t, t0 ≤ t → Q (X ψ env t i) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro ht
    rw [run_succ]
    split
    · rename_i ha; exact hstep t ht ha
    · rename_i hna
      apply ih
      rcases Nat.lt_or_ge t t0 with hlt | hge
      · have : t0 = t + 1 := by omega
        subst this; rw [h0] at hna; exact absurd rfl hna
      · exact hge

include henv in
theorem env_empty (t : Nat) (i : Fin n) : env t i = #[] := henv t i

include henv in
theorem inv_all : ∀ t i, Inv i (X ψ env t i) :=
  System.run_invariant_adm _ (FatTree.Quiet network) Inv network.init (fun i => inv_empty i)
    (fun i Y x hx hY => update_inv i Y x hx hY) ψ env henv

include hψ henv in
theorem ev_ok (i : Fin n) : ∃ T, ∀ t, T ≤ t → StateOk i (X ψ env t i) := by
  obtain ⟨t0, ht0, ha⟩ := hψ.1 i 0
  refine ⟨t0, persist ψ env i (StateOk i) t0 ha ht0 (fun s _ _ => ?_)⟩
  rw [env_empty env henv]
  exact update_stateOk i _

include hF in
theorem self_ok (i : Fin n) : (i, i) ∉ FatTree.bothWays network F := by
  intro h
  unfold FatTree.bothWays at h
  rw [List.mem_flatMap] at h
  obtain ⟨⟨u, v⟩, hf, hm⟩ := h
  have huv : u = i ∧ v = i := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.symm, h2.symm⟩
    · exact ⟨h2.symm, h1.symm⟩
  rw [huv.1, huv.2] at hf
  obtain ⟨l, hl, hs⟩ := hF _ hf
  have hr := routerCheck_of i
  simp only [routerCheck, Bool.and_eq_true, Array.all_eq_true', bne_iff_ne, ne_eq] at hr
  exact hr.2 l hl (by rw [index_eq]; exact hs)

/-- Router `a` eventually always selects a route for the destination. -/
def EvSel (a : Nat) : Prop := ∃ T, ∀ t, T ≤ t → Sel (network.states (X ψ env t) a)

/-- The link from `p.1` to `p.2` has not failed. -/
def Avoid (p : Nat × Nat) : Prop :=
  ∀ (ha : p.1 < n) (hb : p.2 < n), ((⟨p.1, ha⟩ : Fin n), (⟨p.2, hb⟩ : Fin n)) ∉ FatTree.bothWays network F

include hF hψ henv in
theorem ev_step {a b : Nat} (hab : stepOkB a b = true) (hfresh : Avoid F (a, b))
    (hev : EvSel ψ env a) : EvSel ψ env b := by
  unfold stepOkB at hab
  split at hab
  · rename_i r hr
    obtain ⟨hb, hrb⟩ := Array.getElem?_eq_some_iff.mp hr
    subst hrb
    let ib : Fin n := ⟨b, hb⟩
    rw [Array.any_eq_true'] at hab
    obtain ⟨l, hl, hlab⟩ := hab
    simp only [Bool.and_eq_true, beq_iff_eq] at hlab
    obtain ⟨hsend, hlink⟩ := hlab
    obtain ⟨_, _, _, k, hk, _, _⟩ := linkOk_spec hlink
    have ha : a < n := by
      rw [← hsend]; exact (Array.getElem?_eq_some_iff.mp hk).1
    let ia : Fin n := ⟨a, ha⟩
    have hfr : ψ.Fresh ib ia := hψ.2 ia ib (hfresh ha hb)
    have hself : ψ.Fresh ib ib := hψ.2 ib ib (self_ok F hF ib)
    obtain ⟨T0, hT0⟩ := ev_ok F ψ hψ env henv ib
    obtain ⟨Ta, hTa⟩ := hev
    obtain ⟨t1, ht1⟩ := hself T0
    obtain ⟨t2, ht2⟩ := hfr Ta
    obtain ⟨t3, ht3, hact⟩ := hψ.1 ib (max t1 t2)
    refine ⟨t3, fun t ht => ?_⟩
    have e : network.states (X ψ env t) b = X ψ env t ib := states_fin _ ib
    rw [e]
    refine persist ψ env ib Sel t3 hact (by omega) (fun s hs _ => ?_) t ht
    rw [env_empty env henv]
    refine sel_update ib hl hlink _ (fun j => inv_all ψ env henv _ j)
      (hT0 _ (ht1 (s + 1) (by omega))) ?_
    rw [hsend]
    have e2 : network.states (fun k => X ψ env (ψ.dataTime (s + 1) ib k) k) a =
        X ψ env (ψ.dataTime (s + 1) ib ia) ia := states_fin _ ia
    rw [e2]
    have := hTa _ (ht2 (s + 1) (by omega))
    have e3 : network.states (X ψ env (ψ.dataTime (s + 1) ib ia)) a =
        X ψ env (ψ.dataTime (s + 1) ib ia) ia := states_fin _ ia
    rwa [e3] at this
  · cases hab

include hF hψ henv in
theorem ev_origin : EvSel ψ env origin := by
  have ho : origin < n := by show 108 < network.size; rw [size_eq]; decide
  let io : Fin n := ⟨origin, ho⟩
  have hself : ψ.Fresh io io := hψ.2 io io (self_ok F hF io)
  obtain ⟨T0, hT0⟩ := ev_ok F ψ hψ env henv io
  obtain ⟨t1, ht1⟩ := hself T0
  obtain ⟨t3, ht3, hact⟩ := hψ.1 io t1
  refine ⟨t3, fun t ht => ?_⟩
  have e : network.states (X ψ env t) origin = X ψ env t io := states_fin _ io
  rw [e]
  refine persist ψ env io Sel t3 hact (by omega) (fun s hs _ => ?_) t ht
  rw [env_empty env henv]
  exact sel_origin io rfl _ (hT0 _ (ht1 (s + 1) (by omega)))

include hF hψ henv in
theorem ev_chain : ∀ (rest : List Nat) (a : Nat), EvSel ψ env a → stepsOkB (a :: rest) = true →
    (∀ p ∈ links (a :: rest), Avoid F p) →
    EvSel ψ env ((a :: rest).getLast (List.cons_ne_nil _ _)) := by
  intro rest
  induction rest with
  | nil => intro a h _ _; simpa using h
  | cons b rest ih =>
    intro a h hs hav
    simp only [stepsOkB, Bool.and_eq_true] at hs
    have hb := ev_step F hF ψ hψ env henv hs.1 (hav (a, b) (by simp [links])) h
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    exact ih b hb hs.2 (fun p hp => hav p (by simp only [links]; exact List.mem_cons_of_mem _ hp))

theorem avoid_of_nohit (c : List Nat)
    (h : ∀ f ∈ F.map (fun f => (f.1.val, f.2.val)), hitB f c = false) :
    ∀ p ∈ links c, Avoid F p := by
  intro p hp ha hb hmem
  unfold FatTree.bothWays at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨⟨u, v⟩, hf, hm⟩ := hmem
  have hh := h (u.val, v.val) (List.mem_map.mpr ⟨(u, v), hf, rfl⟩)
  rw [Bool.eq_false_iff] at hh
  apply hh
  unfold hitB
  rw [List.any_eq_true]
  refine ⟨p, hp, ?_⟩
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e1 := congrArg Fin.val h1; have e2 := congrArg Fin.val h2
    simp only at e1 e2
    simp [e1, e2]
  · have e1 := congrArg Fin.val h1; have e2 := congrArg Fin.val h2
    simp only at e1 e2
    simp [e1, e2]

end

theorem ev_list {P : Fin n → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∀ L : List (Fin n), ∃ T, ∀ t, T ≤ t → ∀ i ∈ L, P i t := by
  intro L
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons i L ih =>
    obtain ⟨T1, h1⟩ := h i
    obtain ⟨T2, h2⟩ := ih
    refine ⟨max T1 T2, fun t ht j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact h1 t (by omega)
    · exact h2 t (by omega) j hj

end FatTree.Irregular.K12.Proof
