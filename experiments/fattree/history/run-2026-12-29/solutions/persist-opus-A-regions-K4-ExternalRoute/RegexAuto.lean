import experiments.fattree.runs.trial.RegexSem

/-!
# Matching from left to right

Antimirov's partial derivatives (`pd`), with the anchors `^` and `$`, give a left-to-right
simulation of `Regex.find` (`simStep`, `simFinal`), proved equal to it on strings of digits and
spaces (`find_sim`).
-/

namespace Company.Trial.Rx

open LeanBatfish

deriving instance DecidableEq for Regex

/-- Every repetition has a body that never matches the empty string. -/
def Good : Regex → Bool
  | .seq a b => Good a && Good b
  | .alt a b => Good a && Good b
  | .rep a _ _ => nn a && Good a
  | _ => true

theorem good_of_sup : ∀ r, Sup r = true → Good r
  | .seq a b, h => by simp only [Sup, Good, Bool.and_eq_true] at h ⊢; exact ⟨good_of_sup a h.1, good_of_sup b h.2⟩
  | .alt a b, h => by simp only [Sup, Good, Bool.and_eq_true] at h ⊢; exact ⟨good_of_sup a h.1, good_of_sup b h.2⟩
  | .rep a _ _, h => by
    simp only [Sup, Good, Bool.and_eq_true] at h ⊢; exact ⟨h.1.2, good_of_sup a h.1.1⟩
  | .empty, _ => rfl
  | .chars _, _ => rfl
  | .start, _ => rfl
  | .finish, _ => rfl

def nullable (atStart atEnd : Bool) : Regex → Bool
  | .empty => true
  | .chars _ => false
  | .seq a b => nullable atStart atEnd a && nullable atStart atEnd b
  | .alt a b => nullable atStart atEnd a || nullable atStart atEnd b
  | .rep _ mn _ => mn == 0
  | .start => atStart
  | .finish => atEnd

def pd (atStart : Bool) (c : Char) : Regex → List Regex
  | .empty => []
  | .chars cc => if cc.contains c then [.empty] else []
  | .seq a b => (pd atStart c a).map (fun a' => .seq a' b) ++
      (if nullable atStart false a then pd atStart c b else [])
  | .alt a b => pd atStart c a ++ pd atStart c b
  | .rep a mn mx => if mx == some 0 then [] else
      (pd atStart c a).map (fun a' => .seq a' (.rep a (mn - 1) (mx.map (· - 1))))
  | .start => []
  | .finish => []

theorem nn_not {s : Array Char} {r : Regex} {i : Nat} (hn : nn r = true) : ¬ M s r i i := by
  intro h; have := nn_lt h hn; omega

theorem null_iff {s : Array Char} : ∀ (r : Regex), Good r = true → ∀ i,
    (M s r i i ↔ nullable (i == 0) (i == s.size) r = true)
  | .empty, _, i => by simp [nullable]; exact .empty i
  | .chars c, _, i => by
    simp only [nullable, Bool.false_eq_true, iff_false]
    intro h; cases h
  | .seq a b, hg, i => by
    simp only [Good, Bool.and_eq_true] at hg
    simp only [nullable, Bool.and_eq_true, ← null_iff a hg.1 i, ← null_iff b hg.2 i]
    constructor
    · intro h; cases h with
      | seq _ _ _ k _ ha hb =>
        have := M_mono ha; have := M_mono hb
        have : k = i := by omega
        subst this; exact ⟨ha, hb⟩
    · intro ⟨ha, hb⟩; exact .seq a b i i i ha hb
  | .alt a b, hg, i => by
    simp only [Good, Bool.and_eq_true] at hg
    simp only [nullable, Bool.or_eq_true, ← null_iff a hg.1 i, ← null_iff b hg.2 i]
    constructor
    · intro h; cases h with
      | altL _ _ _ _ h => exact Or.inl h
      | altR _ _ _ _ h => exact Or.inr h
    · rintro (h | h)
      · exact .altL a b i i h
      · exact .altR a b i i h
  | .rep a mn mx, hg, i => by
    simp only [Good, Bool.and_eq_true] at hg
    simp only [nullable, beq_iff_eq]
    constructor
    · intro h; cases h with
      | repZero => rfl
      | repStep _ _ _ _ k _ _ ha hr =>
        have := nn_lt ha hg.1; have := M_mono hr; omega
    · intro h; subst h; exact .repZero a mx i
  | .start, _, i => by
    simp only [nullable, beq_iff_eq]
    constructor
    · intro h; cases h; rfl
    · intro h; subst h; exact .start
  | .finish, _, i => by
    simp only [nullable, beq_iff_eq]
    constructor
    · intro h; cases h; rfl
    · intro h; subst h; exact .finish

theorem good_pd {atStart : Bool} {c : Char} : ∀ (r : Regex), Good r = true → ∀ r' ∈ pd atStart c r, Good r' = true
  | .empty, _, r', h => by simp [pd] at h
  | .chars cc, _, r', h => by
    simp only [pd] at h; split at h
    · simp at h; subst h; rfl
    · simp at h
  | .seq a b, hg, r', h => by
    simp only [Good, Bool.and_eq_true] at hg
    simp only [pd, List.mem_append, List.mem_map] at h
    rcases h with ⟨a', ha', rfl⟩ | h
    · simp only [Good, Bool.and_eq_true]; exact ⟨good_pd a hg.1 a' ha', hg.2⟩
    · split at h
      · exact good_pd b hg.2 r' h
      · simp at h
  | .alt a b, hg, r', h => by
    simp only [Good, Bool.and_eq_true] at hg
    simp only [pd, List.mem_append] at h
    rcases h with h | h
    · exact good_pd a hg.1 r' h
    · exact good_pd b hg.2 r' h
  | .rep a mn mx, hg, r', h => by
    simp only [Good, Bool.and_eq_true] at hg
    simp only [pd] at h
    split at h
    · simp at h
    · simp only [List.mem_map] at h
      obtain ⟨a', ha', rfl⟩ := h
      simp only [Good, Bool.and_eq_true]
      exact ⟨good_pd a hg.2 a' ha', hg.1, hg.2⟩
  | .start, _, r', h => by simp [pd] at h
  | .finish, _, r', h => by simp [pd] at h

/-- **Derivatives.** A match of `r` from `i` either is empty, or continues as a match of one
of the derivatives of `r` by the character at `i`, from `i + 1`. -/
theorem pd_iff {s : Array Char} : ∀ (r : Regex), Good r = true → ∀ i (hi : i < s.size) j,
    (M s r i j ↔ (j = i ∧ M s r i i) ∨ ∃ r' ∈ pd (i == 0) s[i] r, M s r' (i + 1) j)
  | .empty, _, i, hi, j => by
    simp only [pd, List.not_mem_nil, false_and, exists_false, or_false]
    constructor
    · intro h; cases h; exact ⟨rfl, .empty i⟩
    · rintro ⟨rfl, h⟩; exact h
  | .chars c, _, i, hi, j => by
    simp only [pd]
    constructor
    · intro h; cases h with
      | chars _ _ _ hc => right; simp only [hc, ite_true, List.mem_singleton, exists_eq_left]; exact .empty _
    · rintro (⟨rfl, h⟩ | ⟨r', hr', h⟩)
      · exact h
      · split at hr'
        · rename_i hc; simp at hr'; subst hr'; cases h; exact .chars c i hi hc
        · simp at hr'
  | .seq a b, hg, i, hi, j => by
    simp only [Good, Bool.and_eq_true] at hg
    have hnull : nullable (i == 0) false a = true ↔ M s a i i := by
      rw [null_iff a hg.1 i]
      have : (i == s.size) = false := by simp; omega
      rw [this]
    constructor
    · intro h
      cases h with
      | seq _ _ _ k _ ha hb =>
        by_cases hk : k = i
        · subst hk
          rcases (pd_iff b hg.2 k hi j).mp hb with ⟨rfl, hbb⟩ | ⟨b', hb', hb''⟩
          · exact Or.inl ⟨rfl, .seq a b _ _ _ ha hbb⟩
          · right
            refine ⟨b', ?_, hb''⟩
            simp only [pd, List.mem_append]
            right; rw [if_pos (hnull.mpr ha)]; exact hb'
        · rcases (pd_iff a hg.1 i hi k).mp ha with ⟨rfl, _⟩ | ⟨a', ha', ha''⟩
          · exact absurd rfl hk
          · right
            refine ⟨.seq a' b, ?_, .seq a' b _ _ _ ha'' hb⟩
            simp only [pd, List.mem_append, List.mem_map]
            exact Or.inl ⟨a', ha', rfl⟩
    · rintro (⟨rfl, h⟩ | ⟨r', hr', h⟩)
      · exact h
      · simp only [pd, List.mem_append, List.mem_map] at hr'
        rcases hr' with ⟨a', ha', rfl⟩ | hr'
        · cases h with
          | seq _ _ _ k _ ha hb =>
            exact .seq a b i k j ((pd_iff a hg.1 i hi k).mpr (Or.inr ⟨a', ha', ha⟩)) hb
        · split at hr'
          · rename_i hn
            exact .seq a b i i j (hnull.mp hn) ((pd_iff b hg.2 i hi j).mpr (Or.inr ⟨r', hr', h⟩))
          · simp at hr'
  | .alt a b, hg, i, hi, j => by
    simp only [Good, Bool.and_eq_true] at hg
    constructor
    · intro h
      cases h with
      | altL _ _ _ _ h =>
        rcases (pd_iff a hg.1 i hi j).mp h with ⟨rfl, h'⟩ | ⟨r', hr', h'⟩
        · exact Or.inl ⟨rfl, .altL a b _ _ h'⟩
        · exact Or.inr ⟨r', by simp [pd, hr'], h'⟩
      | altR _ _ _ _ h =>
        rcases (pd_iff b hg.2 i hi j).mp h with ⟨rfl, h'⟩ | ⟨r', hr', h'⟩
        · exact Or.inl ⟨rfl, .altR a b _ _ h'⟩
        · exact Or.inr ⟨r', by simp [pd, hr'], h'⟩
    · rintro (⟨rfl, h⟩ | ⟨r', hr', h⟩)
      · exact h
      · simp only [pd, List.mem_append] at hr'
        rcases hr' with hr' | hr'
        · exact .altL a b i j ((pd_iff a hg.1 i hi j).mpr (Or.inr ⟨r', hr', h⟩))
        · exact .altR a b i j ((pd_iff b hg.2 i hi j).mpr (Or.inr ⟨r', hr', h⟩))
  | .rep a mn mx, hg, i, hi, j => by
    simp only [Good, Bool.and_eq_true] at hg
    constructor
    · intro h
      cases h with
      | repZero => exact Or.inl ⟨rfl, .repZero a mx i⟩
      | repStep _ _ _ _ k _ hne ha hr =>
        right
        rcases (pd_iff a hg.2 i hi k).mp ha with ⟨rfl, h'⟩ | ⟨a', ha', ha''⟩
        · exact absurd h' (nn_not hg.1)
        · refine ⟨.seq a' (.rep a (mn - 1) (mx.map (· - 1))), ?_, .seq _ _ _ _ _ ha'' hr⟩
          simp only [pd]
          have : (mx == some 0) = false := by simpa using hne
          rw [this]
          simp only [Bool.false_eq_true, ite_false, List.mem_map]
          exact ⟨a', ha', rfl⟩
    · rintro (⟨rfl, h⟩ | ⟨r', hr', h⟩)
      · exact h
      · simp only [pd] at hr'
        split at hr'
        · simp at hr'
        · rename_i hne
          simp only [List.mem_map] at hr'
          obtain ⟨a', ha', rfl⟩ := hr'
          cases h with
          | seq _ _ _ k _ ha hr =>
            exact .repStep a mn mx i k j (by simpa using hne)
              ((pd_iff a hg.2 i hi k).mpr (Or.inr ⟨a', ha', ha⟩)) hr
  | .start, _, i, hi, j => by
    simp only [pd, List.not_mem_nil, false_and, exists_false, or_false]
    constructor
    · intro h; cases h; exact ⟨rfl, .start⟩
    · rintro ⟨rfl, h⟩; exact h
  | .finish, _, i, hi, j => by
    simp only [pd, List.not_mem_nil, false_and, exists_false, or_false]
    constructor
    · intro h; cases h; omega
    · rintro ⟨rfl, h⟩; exact h

/-! ## The simulation -/

structure SimSt where
  atStart : Bool
  T : List Regex
  f : Bool
  deriving DecidableEq

def simInit : SimSt := ⟨true, [], false⟩

def simStep (r : Regex) (st : SimSt) (c : Char) : SimSt :=
  ⟨false, ((r :: st.T).flatMap (pd st.atStart c)).eraseDups,
    st.f || (r :: st.T).any (nullable st.atStart false)⟩

def simFinal (r : Regex) (st : SimSt) : Bool := st.f || (r :: st.T).any (nullable st.atStart true)

def Inv (s : Array Char) (r : Regex) (i : Nat) (st : SimSt) : Prop :=
  st.atStart = (i == 0) ∧ (∀ t ∈ st.T, Good t = true) ∧
  (∀ j, i ≤ j → ((∃ t ∈ st.T, M s t i j) ↔ ∃ p < i, M s r p j)) ∧
  (st.f = true ↔ ∃ p q, p ≤ q ∧ q < i ∧ M s r p q)

theorem inv_init (s : Array Char) (r : Regex) : Inv s r 0 simInit := by
  refine ⟨rfl, by simp [simInit], fun j _ => by simp [simInit], by simp [simInit]⟩

theorem mem_cons_good {r : Regex} {T : List Regex} (hr : Good r = true) (hT : ∀ t ∈ T, Good t = true) :
    ∀ t ∈ r :: T, Good t = true := by
  intro t ht; rcases List.mem_cons.mp ht with rfl | ht
  · exact hr
  · exact hT t ht

theorem inv_step {s : Array Char} {r : Regex} (hr : Good r = true) {i : Nat} (hi : i < s.size) {st : SimSt}
    (h : Inv s r i st) : Inv s r (i + 1) (simStep r st s[i]) := by
  obtain ⟨h0, hg, hT, hf⟩ := h
  have hg' := mem_cons_good hr hg
  -- matches through `r :: T` from `i`
  have hRT : ∀ j, i ≤ j → ((∃ t ∈ r :: st.T, M s t i j) ↔ ∃ p < i + 1, M s r p j) := by
    intro j hj
    constructor
    · rintro ⟨t, ht, hm⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨i, by omega, hm⟩
      · obtain ⟨p, hp, hm'⟩ := (hT j hj).mp ⟨t, ht, hm⟩; exact ⟨p, by omega, hm'⟩
    · rintro ⟨p, hp, hm⟩
      by_cases hpi : p = i
      · subst hpi; exact ⟨r, List.mem_cons_self, hm⟩
      · obtain ⟨t, ht, hm'⟩ := (hT j hj).mpr ⟨p, by omega, hm⟩
        exact ⟨t, List.mem_cons_of_mem _ ht, hm'⟩
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro t ht
    simp only [simStep, List.mem_eraseDups, List.mem_flatMap] at ht
    obtain ⟨u, hu, ht⟩ := ht
    exact good_pd u (hg' u hu) t ht
  · intro j hj
    simp only [simStep, List.mem_eraseDups, List.mem_flatMap]
    rw [← hRT j (by omega)]
    rw [h0]
    constructor
    · rintro ⟨t, ⟨u, hu, ht⟩, hm⟩
      exact ⟨u, hu, (pd_iff u (hg' u hu) i hi j).mpr (Or.inr ⟨t, ht, hm⟩)⟩
    · rintro ⟨u, hu, hm⟩
      rcases (pd_iff u (hg' u hu) i hi j).mp hm with ⟨rfl, _⟩ | ⟨t, ht, hm'⟩
      · omega
      · exact ⟨t, ⟨u, hu, ht⟩, hm'⟩
  · simp only [simStep, Bool.or_eq_true, List.any_eq_true, hf, h0]
    have hne : (i == s.size) = false := by simp; omega
    constructor
    · rintro (⟨p, q, hpq, hq, hm⟩ | ⟨u, hu, hn⟩)
      · exact ⟨p, q, hpq, by omega, hm⟩
      · have hn' : nullable (i == 0) (i == s.size) u = true := by rw [hne]; exact hn
        have hm := (null_iff u (hg' u hu) i).mpr hn'
        obtain ⟨p, hp, hm'⟩ := (hRT i (Nat.le_refl _)).mp ⟨u, hu, hm⟩
        exact ⟨p, i, by omega, by omega, hm'⟩
    · rintro ⟨p, q, hpq, hq, hm⟩
      by_cases hqi : q = i
      · subst hqi
        right
        obtain ⟨u, hu, hm'⟩ := (hRT q (Nat.le_refl _)).mpr ⟨p, by omega, hm⟩
        refine ⟨u, hu, ?_⟩
        have := (null_iff u (hg' u hu) q).mp hm'
        rw [hne] at this; exact this
      · left; exact ⟨p, q, hpq, by omega, hm⟩

theorem final_iff {s : Array Char} {r : Regex} (hr : Good r = true) {st : SimSt} (h : Inv s r s.size st) :
    simFinal r st = true ↔ ∃ p q, p ≤ q ∧ q ≤ s.size ∧ M s r p q := by
  obtain ⟨h0, hg, hT, hf⟩ := h
  have hg' := mem_cons_good hr hg
  simp only [simFinal, Bool.or_eq_true, List.any_eq_true, hf, h0]
  constructor
  · rintro (⟨p, q, hpq, hq, hm⟩ | ⟨u, hu, hn⟩)
    · exact ⟨p, q, hpq, by omega, hm⟩
    · have hn' : nullable (s.size == 0) (s.size == s.size) u = true := by simpa using hn
      have hm := (null_iff u (hg' u hu) s.size).mpr hn'
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨s.size, s.size, by omega, by omega, hm⟩
      · obtain ⟨p, hp, hm'⟩ := (hT s.size (Nat.le_refl _)).mp ⟨u, hu, hm⟩
        exact ⟨p, s.size, by omega, by omega, hm'⟩
  · rintro ⟨p, q, hpq, hq, hm⟩
    by_cases hqs : q = s.size
    · subst hqs
      right
      by_cases hps : p = s.size
      · rw [hps] at hm
        exact ⟨r, List.mem_cons_self, by simpa using (null_iff r hr s.size).mp hm⟩
      · obtain ⟨u, hu, hm'⟩ := (hT s.size (Nat.le_refl _)).mpr ⟨p, by omega, hm⟩
        exact ⟨u, List.mem_cons_of_mem _ hu, by simpa using (null_iff u (hg u hu) s.size).mp hm'⟩
    · left; exact ⟨p, q, hpq, by omega, hm⟩

theorem inv_run {s : Array Char} {r : Regex} (hr : Good r = true) :
    ∀ i, i ≤ s.size → Inv s r i ((s.toList.take i).foldl (simStep r) simInit) := by
  intro i
  induction i with
  | zero => intro _; simp only [List.take_zero, List.foldl_nil]; exact inv_init s r
  | succ i ih =>
    intro hi
    have h := inv_step hr (by omega : i < s.size) (ih (by omega))
    rw [List.take_succ, List.foldl_append]
    have : s.toList[i]? = some s[i] := by simp
    rw [this]
    simpa using h

theorem find_sim (r : Regex) (hsup : Sup r = true) (Z : String) (hok : ∀ c ∈ Z.toList, okChar c = true) :
    Regex.find r Z = simFinal r (Z.toList.foldl (simStep r) simInit) := by
  have hr := good_of_sup r hsup
  have hs : OkS Z.toList.toArray := by
    intro i h; exact hok _ (by simp)
  have hinv := inv_run (s := Z.toList.toArray) hr Z.toList.toArray.size (Nat.le_refl _)
  simp only [List.size_toArray, List.toList_toArray, List.take_length] at hinv
  have hF := final_iff hr hinv
  rw [find_eq]
  apply Bool.eq_iff_iff.mpr
  rw [hF]
  simp only [List.any_eq_true, List.mem_range, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
  constructor
  · rintro ⟨i, hi, j, hj⟩
    have hm := (ends_iff hs r hsup i (by omega) j).mp hj
    exact ⟨i, j, M_mono hm, M_le hm (by omega), hm⟩
  · rintro ⟨p, q, hpq, hq, hm⟩
    exact ⟨p, by omega, q, (ends_iff hs r hsup p (by omega) q).mpr hm⟩

end Company.Trial.Rx
