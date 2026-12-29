import experiments.fattree.runs.trial.NetLive
import experiments.fattree.runs.trial.Temporal

/-!
# The theorem, from the checks
-/

namespace Company.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

section
variable (hnet : netCheck = true) (hr : readyCheck = true) (has : asCheck = true)
  (hacl : aclTable.all (fun x => verifyAcl x.1 x.2) = true)

include hnet in
theorem run_inv {t : Nat} {p : Prefix} (hp : External p) (ψ : Schedule N.size) (env : N.system.Env)
    (henv : ∀ s i, Announced N p t i (env s i)) : ∀ s i, Inv t p i (N.system.run ψ env N.init s i) :=
  System.run_invariant_adm N.system (Announced N p t) (Inv t p) N.init (fun i => inv_init t p i)
    (fun i Y x hx hY => inv_update hnet hp i Y x hx hY) ψ env henv

include hnet hr in
theorem run_ready {t : Nat} {p : Prefix} (ψ : Schedule N.size) (hψ : ψ.Fair) (env : N.system.Env)
    (henv : ∀ s i, Announced N p t i (env s i)) :
    ∃ T, ∀ s, T ≤ s → ∀ i, Ready i (N.system.run ψ env N.init s i) := by
  have hall : ∀ i, ∃ T, ∀ s, T ≤ s → Ready i (N.system.run ψ env N.init s i) := fun i =>
    eventually_update N.system ψ hψ env N.init i (Ready i) (fun _ _ => True) ⟨0, fun _ _ _ => trivial⟩
      (fun Y s _ => ready_update hnet hr i Y (env s i) (henv s i))
  obtain ⟨T, hT⟩ := fin_bound (fun i T => ∀ s, T ≤ s → Ready i (N.system.run ψ env N.init s i))
    (fun _ _ _ h1 h2 s hs => h2 s (Nat.le_trans h1 hs)) hall
  exact ⟨T, fun s hs i => hT i s hs⟩

include hnet hr has hacl in
theorem run_has {t : Nat} (hl : liveCheck t = true) (ht1 : 1 ≤ t) (ht6 : t ≤ 6) {p : Prefix} (hp : External p)
    (ψ : Schedule N.size) (hψ : ψ.Fair) (env : N.system.Env) (henv : ∀ s i, Announced N p t i (env s i)) :
    ∀ d, d ≤ 3 → ∃ T, ∀ s, T ≤ s → ∀ i, 3 - d ≤ tierR N.routers[i] → HasP p (N.system.run ψ env N.init s i) := by
  obtain ⟨TR, hTR⟩ := run_ready hnet hr ψ hψ env henv
  have hinv := run_inv hnet hp ψ env henv
  intro d
  induction d with
  | zero =>
    intro _
    suffices hall : ∀ i, ∃ T, ∀ s, T ≤ s → 3 - 0 ≤ tierR N.routers[i] → HasP p (N.system.run ψ env N.init s i) by
      obtain ⟨T, hT⟩ := fin_bound (fun i T => ∀ s, T ≤ s → 3 - 0 ≤ tierR N.routers[i] → HasP p (N.system.run ψ env N.init s i))
        (fun _ _ _ h1 h2 s hs => h2 s (Nat.le_trans h1 hs)) hall
      exact ⟨T, fun s hs i => hT i s hs⟩
    intro i
    by_cases hg : tierR N.routers[i] = 3
    · obtain ⟨T, hT⟩ := eventually_update N.system ψ hψ env N.init i (HasP p) (fun k st => Ready k st)
        ⟨TR, fun s hs k => hTR s hs k⟩
        (fun Y s hY => gw_live hnet hr has hl hacl ht1 ht6 hp i hg Y (env s i) (henv s i) (hY i))
      exact ⟨T, fun s hs _ => hT s hs⟩
    · refine ⟨0, fun s _ h3 => absurd (by have := tierR_le N.routers[i]; omega) hg⟩
  | succ d ih =>
    intro hd
    obtain ⟨TI, hTI⟩ := ih (by omega)
    suffices hall : ∀ i, ∃ T, ∀ s, T ≤ s → 3 - (d + 1) ≤ tierR N.routers[i] → HasP p (N.system.run ψ env N.init s i) by
      obtain ⟨T, hT⟩ := fin_bound (fun i T => ∀ s, T ≤ s → 3 - (d + 1) ≤ tierR N.routers[i] →
        HasP p (N.system.run ψ env N.init s i)) (fun _ _ _ h1 h2 s hs => h2 s (Nat.le_trans h1 hs)) hall
      exact ⟨T, fun s hs i => hT i s hs⟩
    intro i
    by_cases hti : 3 - d ≤ tierR N.routers[i]
    · exact ⟨TI, fun s hs _ => hTI s hs i hti⟩
    · by_cases hge : 3 - (d + 1) ≤ tierR N.routers[i]
      rotate_left
      · exact ⟨0, fun s _ h => absurd h hge⟩
      by_cases hg : tierR N.routers[i] = 3
      · exact absurd (by omega) hti
      · obtain ⟨l, hl', hll⟩ := (live_router hl i).2 hg
        have hll' := hll
        simp only [liveLink] at hll'
        split at hll'
        · rename_i k hk
          obtain ⟨hs, hkeq⟩ := getElem?_some hk
          simp only [Bool.and_eq_true, beq_iff_eq] at hll'
          have htk : tierR N.routers[(⟨l.sender, hs⟩ : Fin N.size)] = tierR N.routers[i] + 1 := by
            have e : N.routers[(⟨l.sender, hs⟩ : Fin N.size)] = k := hkeq
            rw [e]; exact hll'.1.1.1
          obtain ⟨T, hT⟩ := eventually_update N.system ψ hψ env N.init i (HasP p)
            (fun k st => Ready k st ∧ Inv t p k st ∧ (3 - d ≤ tierR N.routers[k] → HasP p st))
            ⟨max TR TI, fun s hs k => ⟨hTR s (by omega) k, hinv s k, hTI s (by omega) k⟩⟩
            (fun Y s hY => child_live hnet has hacl ht1 ht6 hp i hl' hll Y (env s i) (henv s i)
              (fun k => (hY k).2.1) (hY i).1 hs ((hY ⟨l.sender, hs⟩).2.2 (by omega)))
          exact ⟨T, fun s hs _ => hT s hs⟩
        · cases hll'

include hnet hr has hacl in
theorem main {t : Nat} (hl : liveCheck t = true) (ht1 : 1 ≤ t) (ht6 : t ≤ 6) {p : Prefix} (hp : External p) :
    N.system.EventuallyStable (Announced N p t) N.init (External.Requirement N p t) := by
  intro ψ hψ env henv
  obtain ⟨T, hT⟩ := run_has hnet hr has hacl hl ht1 ht6 hp ψ hψ env henv 3 (Nat.le_refl _)
  have hinv := run_inv hnet hp ψ env henv
  refine ⟨T, fun s hs => ⟨fun i _ => ?_, fun i r hsel => ?_⟩⟩
  · obtain ⟨b, hb, hbn⟩ := hT s hs i (by omega)
    exact ⟨b, hb, hbn⟩
  · obtain ⟨hrb, hrn⟩ := hsel
    obtain ⟨g1, _, _, _, _, _, _, pre, asns, g8, g9, g10, g11, _⟩ := (hinv s i).2.1 r hrb hrn
    refine ⟨g1, fun u hu1 hu6 => ?_⟩
    have hu : u ∈ [1, 2, 3, 4, 5, 6] := by simp; omega
    have hc : checkStrs [classRegex u] [classRegex u] (fun _ z w => z == w) = true := by
      have := netCheck_cls hnet; simp only [classChecks, List.all_eq_true] at this; exact this u hu
    unfold InClass
    rw [g8, regexFind_eq _ (class_parse (netCheck_cls hnet) hu), class_check u hc pre asns g9 g10]
    have := g11 u hu1 hu6
    simpa using this

end

end Company.Trial
