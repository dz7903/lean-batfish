import experiments.fattree.runs.trial.Step

/-!
# Runs: invariants hold always, good routers stay good, goodness spreads along working links
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree FatTree.Trial

theorem run_succ' {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X0 : S.States) (t : Nat)
    (i : Fin n) : S.run ψ env X0 (t + 1) i = if ψ.active (t + 1) i then
      S.update i (fun k => S.run ψ env X0 (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else S.run ψ env X0 t i := by
  rw [System.run]

section
variable {N : Network} (F : Facts N) (ψ : Schedule N.size) (env : N.system.Env)
  (henv : ∀ t i, Quiet N i (env t i))

/-- The states of the run. -/
abbrev X (t : Nat) : Fin N.size → RouterState := N.system.run ψ env N.init t

include henv in
theorem run_succ (t : Nat) (i : Fin N.size) :
    X ψ env (t + 1) i = if ψ.active (t + 1) i then
      N.system.update i (fun k => X ψ env (ψ.dataTime (t + 1) i k) k) #[] else X ψ env t i := by
  have : env (t + 1) i = #[] := henv _ _
  rw [← this]
  exact run_succ' N.system ψ env N.init t i

include F henv in
theorem inv_all : ∀ t (j : Fin N.size), Inv j.val (X ψ env t j) := by
  intro t j
  exact N.system.run_invariant_adm (Quiet N) (fun j x => Inv j.val x) N.init
    (fun _ => ⟨keepsBlock_empty, allFwd_empty⟩)
    (fun i Y x hx hY => by
      have : x = #[] := hx
      subst this
      exact inv_update F hY i) ψ env henv t j

include henv in
/-- A property that every update after time `T` gives holds from the first such update on. -/
theorem stays (Q : RouterState → Prop) (i : Fin N.size) (T : Nat)
    (hQ : ∀ t, T < t → ψ.active t i = true → Q (X ψ env t i)) (a : Nat) (ha : T < a)
    (hact : ψ.active a i = true) : ∀ t, a ≤ t → Q (X ψ env t i) := by
  intro t hat
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hs : ψ.active (t + 1) i = true
    · exact hQ _ (by omega) hs
    · have hle : a ≤ t := by
        rcases Nat.lt_or_ge t a with h | h
        · have : a = t + 1 := by omega
          subst this; exact absurd hact hs
        · exact h
      rw [run_succ ψ env henv, if_neg hs]
      exact ih hle

/-- Eventually always. -/
def EvF (P : Nat → Prop) : Prop := ∃ T, ∀ t, T ≤ t → P t

include F henv in
theorem upd_ev (hlive : ∀ i, ψ.Live i) (i : Fin N.size) : EvF fun t => Upd N i (X ψ env t i) := by
  obtain ⟨a, ha, hact⟩ := hlive i 0
  refine ⟨a, stays ψ env henv _ i 0 (fun t ht hs => ?_) a ha hact⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [run_succ ψ env henv, if_pos hs]
  exact upd_update F _ i

theorem read_ev {Q : RouterState → Prop} {i k : Fin N.size} (hf : ψ.Fresh i k)
    (hQ : EvF fun t => Q (X ψ env t k)) : EvF fun s => Q (X ψ env (ψ.dataTime s i k) k) := by
  obtain ⟨T, hT⟩ := hQ
  obtain ⟨T', hT'⟩ := hf T
  exact ⟨T', fun s hs => hT _ (hT' s hs)⟩

include F henv in
/-- Goodness spreads over a working link `k → i`. -/
theorem good_hop (hlive : ∀ i, ψ.Live i) (i k : Fin N.size) (hi : i.val ≠ e00)
    (hfk : ψ.Fresh i k) (hfi : ψ.Fresh i i) (hhop : hopOK N i.val k.val = true)
    (hk : EvF fun t => Good (X ψ env t k)) : EvF fun t => Good (X ψ env t i) := by
  obtain ⟨T1, h1⟩ := read_ev ψ env hfk hk
  obtain ⟨T2, h2⟩ := read_ev ψ env hfi (upd_ev F ψ env henv hlive i)
  obtain ⟨a, ha, hact⟩ := hlive i (max T1 T2)
  refine ⟨a, stays ψ env henv _ i (max T1 T2) (fun t ht hs => ?_) a ha hact⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [run_succ ψ env henv, if_pos hs]
  exact good_update F (fun j => inv_all F ψ env henv _ j) i k hi
    (h2 _ (by omega)) (h1 _ (by omega)) hhop

include F henv in
theorem good_e00 (hlive : ∀ i, ψ.Live i) (hfi : ψ.Fresh ⟨e00, F.e00Lt⟩ ⟨e00, F.e00Lt⟩) :
    EvF fun t => Good (X ψ env t ⟨e00, F.e00Lt⟩) := by
  obtain ⟨T2, h2⟩ := read_ev ψ env hfi (upd_ev F ψ env henv hlive ⟨e00, F.e00Lt⟩)
  obtain ⟨a, ha, hact⟩ := hlive ⟨e00, F.e00Lt⟩ T2
  refine ⟨a, stays ψ env henv _ _ T2 (fun t ht hs => ?_) a ha hact⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [run_succ ψ env henv, if_pos hs]
  exact good_update_e00 F (fun j => inv_all F ψ env henv _ j) (h2 _ (by omega))

theorem hop_lt {i k : Nat} (h : hopOK N i k = true) : i < N.size ∧ k < N.size := by
  unfold hopOK at h
  split at h
  · rename_i ri rk hi hk
    exact ⟨(Array.getElem?_eq_some_iff.mp hi).1, (Array.getElem?_eq_some_iff.mp hk).1⟩
  · cases h

/-- Router `n` is eventually always good. -/
def GoodN (n : Nat) : Prop := ∃ h : n < N.size, EvF fun t => Good (X ψ env t ⟨n, h⟩)

include F henv in
/-- Goodness spreads along a path of working links. -/
theorem good_path (hlive : ∀ i, ψ.Live i) (hself : ∀ i : Fin N.size, ψ.Fresh i i) :
    ∀ (rest : List Nat) (a : Nat), GoodN ψ env a →
      (∀ h ∈ hops (a :: rest), hopOK N h.2 h.1 = true ∧
        ∀ (hk : h.1 < N.size) (hi : h.2 < N.size), ψ.Fresh ⟨h.2, hi⟩ ⟨h.1, hk⟩) →
      GoodN ψ env ((a :: rest).getLast (by simp)) := by
  intro rest
  induction rest with
  | nil => intro a ha _; simpa using ha
  | cons b rest ih =>
    intro a ha hh
    have hab := hh (a, b) (by simp [hops])
    obtain ⟨hlb, hla⟩ := hop_lt hab.1
    have hb : GoodN ψ env b := by
      obtain ⟨hlt, hev⟩ := ha
      refine ⟨hlb, ?_⟩
      by_cases hbe : b = e00
      · subst hbe; exact good_e00 F ψ env henv hlive (hself _)
      · exact good_hop F ψ env henv hlive ⟨b, hlb⟩ ⟨a, hlt⟩ hbe (hab.2 hlt hlb) (hself _) hab.1 hev
    have := ih b hb (fun h hm => hh h (by simp only [hops]; exact List.mem_cons_of_mem _ hm))
    simpa using this

end

end FatTree.Guarded.K20.Trial
