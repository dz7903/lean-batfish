import LeanBatfish

/-!
# Eventually-always facts from predecessors

Generic results about runs of a routing system (`LeanBatfish.Theory.System`) under a fair
schedule: if what a router reads eventually always satisfies `R`, and an update from states
satisfying `R` (and an invariant) gives a state satisfying `Q`, then the router eventually
always satisfies `Q`. With a rank on routers that decreases along what an update needs, every
router eventually always satisfies its property.
-/

namespace Trial

open LeanBatfish.Theory

variable {n : Nat} (S : System n)

/-- From some time on, router `i` satisfies `Q`. -/
def EvAlways (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n) (Q : S.State → Prop) :
    Prop :=
  ∃ T, ∀ t, T ≤ t → Q (S.run ψ env X t i)

/-- A common bound for finitely many eventually-always facts. -/
theorem bound_fin {A : Fin n → Nat → Prop} (h : ∀ k, ∃ T, ∀ t, T ≤ t → A k t) :
    ∃ T, ∀ k, ∀ t, T ≤ t → A k t := by
  let f : Fin n → Nat := fun k => Classical.choose (h k)
  have hf : ∀ k, ∀ t, f k ≤ t → A k t := fun k => Classical.choose_spec (h k)
  let T := (List.finRange n).foldr (fun k m => max (f k) m) 0
  have hle : ∀ (l : List (Fin n)) k, k ∈ l → f k ≤ l.foldr (fun k m => max (f k) m) 0 := by
    intro l
    induction l with
    | nil => intro k hk; cases hk
    | cons a l ih =>
      intro k hk
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hk with rfl | hk
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih k hk) (Nat.le_max_right _ _)
  exact ⟨T, fun k t ht => hf k t (Nat.le_trans (hle _ k (List.mem_finRange k)) ht)⟩

theorem run_active {ψ : Schedule n} {env : S.Env} {X : S.States} {t : Nat} {i : Fin n}
    (h : ψ.active (t + 1) i = true) :
    S.run ψ env X (t + 1) i =
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i) := by
  rw [System.run]; simp [h]

theorem run_inactive {ψ : Schedule n} {env : S.Env} {X : S.States} {t : Nat} {i : Fin n}
    (h : ψ.active (t + 1) i = false) : S.run ψ env X (t + 1) i = S.run ψ env X t i := by
  rw [System.run]; simp [h]

/-- **One router.** Under a fair schedule, if every router eventually always satisfies `R`,
the invariant `Inv` holds at all times, and an update of `i` from states satisfying `Inv` and
`R` gives a state satisfying `Q`, then `i` eventually always satisfies `Q`. -/
theorem evAlways_of_reads {ψ : Schedule n} (hψ : ψ.Fair) {env : S.Env} {X : S.States}
    (Adm : Fin n → S.Input → Prop) (henv : ∀ t i, Adm i (env t i))
    (Inv : Fin n → S.State → Prop) (hInv : ∀ t k, Inv k (S.run ψ env X t k))
    (R : Fin n → S.State → Prop) (hR : ∀ k, EvAlways S ψ env X k (R k))
    (i : Fin n) (Q : S.State → Prop)
    (hupd : ∀ (Y : S.States) x, Adm i x → (∀ k, Inv k (Y k)) → (∀ k, R k (Y k)) →
      Q (S.update i Y x)) :
    EvAlways S ψ env X i Q := by
  obtain ⟨T0, hT0⟩ := bound_fin (A := fun k t => R k (S.run ψ env X t k)) hR
  obtain ⟨T1, hT1⟩ := bound_fin (A := fun k s => T0 ≤ ψ.dataTime s i k) fun k => hψ.2 i k T0
  obtain ⟨t2, ht2, hact⟩ := hψ.1 i T1
  have step : ∀ t, T1 ≤ t + 1 → ψ.active (t + 1) i = true → Q (S.run ψ env X (t + 1) i) := by
    intro t ht ha
    rw [run_active S ha]
    exact hupd _ _ (henv _ _) (fun k => hInv _ k) fun k => hT0 k _ (hT1 k _ ht)
  refine ⟨t2, fun t ht => ?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    cases ha : ψ.active (t + 1) i with
    | true => exact step t (by omega) ha
    | false =>
      rw [run_inactive S ha]
      rcases Nat.lt_or_ge t t2 with hlt | hge
      · have : t + 1 = t2 := by omega
        rw [← this] at hact
        rw [hact] at ha; cases ha
      · exact ih hge

theorem EvAlways.and {ψ : Schedule n} {env : S.Env} {X : S.States} {i : Fin n}
    {Q₁ Q₂ : S.State → Prop} (h₁ : EvAlways S ψ env X i Q₁) (h₂ : EvAlways S ψ env X i Q₂) :
    EvAlways S ψ env X i (fun x => Q₁ x ∧ Q₂ x) := by
  obtain ⟨T₁, h₁⟩ := h₁
  obtain ⟨T₂, h₂⟩ := h₂
  exact ⟨max T₁ T₂, fun t ht => ⟨h₁ t (by omega), h₂ t (by omega)⟩⟩

theorem EvAlways.mono {ψ : Schedule n} {env : S.Env} {X : S.States} {i : Fin n}
    {Q₁ Q₂ : S.State → Prop} (h : EvAlways S ψ env X i Q₁) (hq : ∀ x, Q₁ x → Q₂ x) :
    EvAlways S ψ env X i Q₂ := by
  obtain ⟨T, h⟩ := h
  exact ⟨T, fun t ht => hq _ (h t ht)⟩

theorem evAlways_true {ψ : Schedule n} {env : S.Env} {X : S.States} {i : Fin n} :
    EvAlways S ψ env X i (fun _ => True) := ⟨0, fun _ _ => trivial⟩

/-- **All routers, by rank.** Every router eventually always satisfies `Q` (given that every
router eventually always satisfies `Q₀`), if an update of `i` from states where `Inv` and `Q₀`
hold everywhere and `Q` holds at every router of lower rank gives a state satisfying `Q`. -/
theorem evAlways_rank {ψ : Schedule n} (hψ : ψ.Fair) {env : S.Env} {X : S.States}
    (Adm : Fin n → S.Input → Prop) (henv : ∀ t i, Adm i (env t i))
    (Inv : Fin n → S.State → Prop) (hInv : ∀ t k, Inv k (S.run ψ env X t k))
    (Q₀ : Fin n → S.State → Prop) (hQ₀ : ∀ k, EvAlways S ψ env X k (Q₀ k))
    (rank : Fin n → Nat) (Q : Fin n → S.State → Prop)
    (hupd : ∀ i (Y : S.States) x, Adm i x → (∀ k, Inv k (Y k)) → (∀ k, Q₀ k (Y k)) →
      (∀ k, rank k < rank i → Q k (Y k)) → Q i (S.update i Y x)) :
    ∀ i, EvAlways S ψ env X i (Q i) := by
  have key : ∀ m i, rank i = m → EvAlways S ψ env X i (Q i) := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro i hi
      refine evAlways_of_reads S hψ Adm henv Inv hInv
        (fun k y => Q₀ k y ∧ (rank k < rank i → Q k y)) (fun k => ?_) i (Q i)
        (fun Y x hx hI hR => hupd i Y x hx hI (fun k => (hR k).1) fun k hk => (hR k).2 hk)
      refine EvAlways.and S (hQ₀ k) ?_
      by_cases hk : rank k < rank i
      · exact EvAlways.mono S (ih (rank k) (hi ▸ hk) k rfl) fun _ h _ => h
      · exact ⟨0, fun _ _ h => absurd h hk⟩
  exact fun i => key _ i rfl

/-- `Q₀` itself, when any update gives it. -/
theorem evAlways_of_update {ψ : Schedule n} (hψ : ψ.Fair) {env : S.Env} {X : S.States}
    (Adm : Fin n → S.Input → Prop) (henv : ∀ t i, Adm i (env t i))
    (Q₀ : Fin n → S.State → Prop)
    (hupd : ∀ i (Y : S.States) x, Adm i x → Q₀ i (S.update i Y x)) :
    ∀ i, EvAlways S ψ env X i (Q₀ i) := fun i =>
  evAlways_of_reads S hψ Adm henv (fun _ _ => True) (fun _ _ => trivial) (fun _ _ => True)
    (fun _ => evAlways_true S) i (Q₀ i) fun Y x hx _ _ => hupd i Y x hx

end Trial
