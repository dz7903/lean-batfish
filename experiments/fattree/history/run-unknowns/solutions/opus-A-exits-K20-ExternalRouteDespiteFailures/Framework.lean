import LeanBatfish.Theory.Dynamics
import LeanBatfishLib.Lemmas.Theory.Dynamics

/-!
# Eventually-stable reachability from per-update facts

Generic facts about runs of a routing system (`LeanBatfish.Theory.System`) under schedules that
are fair except on some links:

* a router that updates infinitely often, and whose every update after some time gives a state
  satisfying `P`, satisfies `P` from some time on (`eventually_of_updates`);
* what a router reads of a neighbor over a working link is eventually as recent as one wants
  (`eventually_read`);
* so a property that a router's update produces from a property of a neighbor's state (a
  *relay*) spreads along working links (`relay`).
-/

namespace FatTreeProof

open LeanBatfish.Theory

variable {n : Nat} (S : System n)

theorem run_succ_active {ψ : Schedule n} {env : S.Env} {X : S.States} {s : Nat} {i : Fin n}
    (h : ψ.active (s + 1) i = true) :
    S.run ψ env X (s + 1) i =
      S.update i (fun k => S.run ψ env X (ψ.dataTime (s + 1) i k) k) (env (s + 1) i) := by
  rw [System.run]; simp [h]

theorem run_succ_inactive {ψ : Schedule n} {env : S.Env} {X : S.States} {s : Nat} {i : Fin n}
    (h : ψ.active (s + 1) i = false) : S.run ψ env X (s + 1) i = S.run ψ env X s i := by
  rw [System.run]; simp [h]

/-- A router that updates infinitely often, and whose updates after `T` all give states
satisfying `P`, satisfies `P` from some time on. -/
theorem eventually_of_updates {ψ : Schedule n} {env : S.Env} {X : S.States} {i : Fin n}
    {P : S.State → Prop} (hlive : ψ.Live i) (T : Nat)
    (h : ∀ s, T ≤ s → ψ.active (s + 1) i = true → P (S.run ψ env X (s + 1) i)) :
    ∃ T', ∀ t, T' ≤ t → P (S.run ψ env X t i) := by
  obtain ⟨t', hlt, hact⟩ := hlive T
  refine ⟨t', fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, t = t' + d := ⟨t - t', by omega⟩
  induction d with
  | zero =>
    obtain ⟨s, rfl⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
    exact h s (by omega) hact
  | succ d ih =>
    cases hb : ψ.active (t' + d + 1) i with
    | true => exact h (t' + d) (by omega) hb
    | false => rw [← Nat.add_assoc, run_succ_inactive S hb]; exact ih (by omega)

/-- Over a working link, what a router reads is eventually as recent as one wants. -/
theorem eventually_read {ψ : Schedule n} {v u : Fin n} (hf : ψ.Fresh v u) {Q : Nat → Prop}
    (hQ : ∃ T, ∀ t, T ≤ t → Q t) : ∃ T, ∀ s, T ≤ s → Q (ψ.dataTime s v u) := by
  obtain ⟨T, hT⟩ := hQ
  obtain ⟨t', ht'⟩ := hf T
  exact ⟨t', fun s hs => hT _ (ht' s hs)⟩

/-- The setting of a run: a schedule fair except on `F`, an admissible environment, and
an invariant of every router. -/
structure Setting (Adm : Fin n → S.Input → Prop) (X : S.States) (Inv : Fin n → S.State → Prop)
    (F : List (Fin n × Fin n)) (ψ : Schedule n) (env : S.Env) : Prop where
  fair : ψ.FairExcept F
  adm : ∀ t i, Adm i (env t i)
  inv : ∀ t i, Inv i (S.run ψ env X t i)

/-- A property every update produces (such as having the router's own connected routes). -/
theorem warm_eventually {Adm : Fin n → S.Input → Prop} {X : S.States}
    {Inv : Fin n → S.State → Prop} {F : List (Fin n × Fin n)} {ψ : Schedule n} {env : S.Env}
    (hs : Setting S Adm X Inv F ψ env) (Warm : Fin n → S.State → Prop)
    (hW : ∀ i Y x, Adm i x → Warm i (S.update i Y x)) (i : Fin n) :
    ∃ T, ∀ t, T ≤ t → Warm i (S.run ψ env X t i) := by
  refine eventually_of_updates S (hs.fair.1 i) 0 fun s _ hact => ?_
  rw [run_succ_active S hact]
  exact hW _ _ _ (hs.adm _ _)

/-- A router whose update produces `P` from its own (warm) state, whatever it reads of the
others, satisfies `P` from some time on, if its link to itself works. -/
theorem source {Adm : Fin n → S.Input → Prop} {X : S.States}
    {Inv : Fin n → S.State → Prop} {F : List (Fin n × Fin n)} {ψ : Schedule n} {env : S.Env}
    (hs : Setting S Adm X Inv F ψ env) (Warm : Fin n → S.State → Prop)
    (hW : ∀ i Y x, Adm i x → Warm i (S.update i Y x)) (P : S.State → Prop) (c : Fin n)
    (hself : (c, c) ∉ F)
    (hc : ∀ Y x, Adm c x → (∀ k, Inv k (Y k)) → Warm c (Y c) → P (S.update c Y x)) :
    ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t c) := by
  obtain ⟨T, hT⟩ := eventually_read (hs.fair.2 c c hself) (warm_eventually S hs Warm hW c)
  refine eventually_of_updates S (hs.fair.1 c) T fun s hsT hact => ?_
  rw [run_succ_active S hact]
  exact hc _ _ (hs.adm _ _) (fun k => hs.inv _ k) (hT _ (by omega))

/-- A *relay*: if `v`'s update produces `P v` whenever it reads a state of `u` satisfying
`P u`, and `u` satisfies `P u` from some time on, so does `v`, if the links from `u` to `v` and
from `v` to itself work. -/
theorem relay {Adm : Fin n → S.Input → Prop} {X : S.States}
    {Inv : Fin n → S.State → Prop} {F : List (Fin n × Fin n)} {ψ : Schedule n} {env : S.Env}
    (hs : Setting S Adm X Inv F ψ env) (Warm : Fin n → S.State → Prop)
    (hW : ∀ i Y x, Adm i x → Warm i (S.update i Y x)) (Pu Pv : S.State → Prop) (u v : Fin n)
    (hself : (v, v) ∉ F) (hlink : (u, v) ∉ F)
    (hv : ∀ Y x, Adm v x → (∀ k, Inv k (Y k)) → Warm v (Y v) → Pu (Y u) → Pv (S.update v Y x))
    (hu : ∃ T, ∀ t, T ≤ t → Pu (S.run ψ env X t u)) :
    ∃ T, ∀ t, T ≤ t → Pv (S.run ψ env X t v) := by
  obtain ⟨T1, hT1⟩ := eventually_read (hs.fair.2 v v hself) (warm_eventually S hs Warm hW v)
  obtain ⟨T2, hT2⟩ := eventually_read (hs.fair.2 u v hlink) hu
  refine eventually_of_updates S (hs.fair.1 v) (max T1 T2) fun s hsT hact => ?_
  rw [run_succ_active S hact]
  exact hv _ _ (hs.adm _ _) (fun k => hs.inv _ k) (hT1 _ (by omega)) (hT2 _ (by omega))

/-- From some time on for each of finitely many routers, so from some time on for all. -/
theorem eventually_all {P : Fin n → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ i t, T ≤ t → P i t := by
  suffices ∀ m, m ≤ n → ∃ T, ∀ i : Fin n, i.val < m → ∀ t, T ≤ t → P i t by
    obtain ⟨T, hT⟩ := this n (Nat.le_refl _)
    exact ⟨T, fun i t ht => hT i i.isLt t ht⟩
  intro m
  induction m with
  | zero => intro _; exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨T, hT⟩ := ih (by omega)
    obtain ⟨T', hT'⟩ := h ⟨m, by omega⟩
    refine ⟨max T T', fun i hi t ht => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact hT i hi t (by omega)
    · obtain ⟨iv, hiv⟩ := i
      simp only at hi; subst hi; exact hT' t (by omega)

/-! ## Counting failures -/

/-- Four pairwise distinct members of a list of length at most 3: impossible. -/
theorem four_distinct {α : Type} {l : List α} (hl : l.length ≤ 3) {a b c d : α}
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hd : d ∈ l) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  match l, hl with
  | [], _ => simp at ha
  | [x], _ =>
    simp only [List.mem_singleton] at *; subst ha; subst hb; exact hab rfl
  | [x, y], _ =>
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at *
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      simp_all
  | [x, y, z], _ =>
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at *
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> simp_all
  | _ :: _ :: _ :: _ :: _, h => simp at h

end FatTreeProof
