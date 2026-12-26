import experiments.fattree.runs.trial.Live
import experiments.fattree.spec.Properties.External

/-!
# The property for any network that passes the checks

Runs from empty tables under a fair schedule: the invariant holds at all times; after every
router has updated once, main RIBs resolve the next hops (`Ready`); then the cores always hold
a route for `p`; once the aggregation routers read those states, they do too; and then the edge
routers. `eventually_stable` puts this together.
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model FatTree LeanBatfish.Theory

/-! ## Runs -/

theorem run_succ {n : Nat} (Sys : System n) (ψ : Schedule n) (env : Sys.Env) (X : Sys.States)
    (t : Nat) (i : Fin n) :
    Sys.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        Sys.update i (fun k => Sys.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else Sys.run ψ env X t i := by
  rw [System.run]

/-- A property that every update from time `T1` on establishes holds from some time on. -/
theorem persist {n : Nat} (Sys : System n) (ψ : Schedule n) (env : Sys.Env) (X : Sys.States)
    (i : Fin n) (Q : Sys.State → Prop) (T1 : Nat) (hlive : ψ.Live i)
    (hupd : ∀ s, T1 ≤ s → ψ.active (s + 1) i = true →
      Q (Sys.update i (fun k => Sys.run ψ env X (ψ.dataTime (s + 1) i k) k) (env (s + 1) i))) :
    ∃ T, ∀ t, T ≤ t → Q (Sys.run ψ env X t i) := by
  obtain ⟨t1, ht1, hact⟩ := hlive T1
  refine ⟨t1, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero =>
    obtain ⟨s, rfl⟩ : ∃ s, t1 = s + 1 := ⟨t1 - 1, by omega⟩
    rw [run_succ, hact]
    exact hupd s (by omega) hact
  | succ d ih =>
    rw [show t1 + (d + 1) = (t1 + d) + 1 by omega, run_succ]
    split
    · rename_i ha; exact hupd _ (by omega) ha
    · exact ih (by omega)

theorem le_foldl_max {α : Type} (g : α → Nat) :
    ∀ (l : List α) (init : Nat), init ≤ l.foldl (fun m x => max m (g x)) init ∧
      ∀ a ∈ l, g a ≤ l.foldl (fun m x => max m (g x)) init := by
  intro l
  induction l with
  | nil => intro init; simp
  | cons b l ih =>
    intro init
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max init (g b))
    refine ⟨by omega, ?_⟩
    rintro a (rfl | ha)
    · omega
    · exact h2 a ha

/-- Finitely many eventual properties hold together from some time on. -/
theorem uniform {n : Nat} (P : Fin n → Nat → Prop) (hmono : ∀ i a b, a ≤ b → P i a → P i b)
    (h : ∀ i, ∃ T, P i T) : ∃ T, ∀ i, P i T := by
  let f := fun i => Classical.choose (h i)
  refine ⟨(List.finRange n).foldl (fun m x => max m (f x)) 0, fun i => ?_⟩
  exact hmono i _ _ ((le_foldl_max f _ 0).2 i (List.mem_finRange i)) (Classical.choose_spec (h i))

/-- From some time on, every router reads states at least as recent as `t`. -/
theorem fresh {n : Nat} {ψ : Schedule n} (hfair : ψ.Fair) (t : Nat) :
    ∃ F, ∀ s, F ≤ s → ∀ i k, t ≤ ψ.dataTime s i k := by
  have h1 : ∀ i, ∃ F, ∀ s, F ≤ s → ∀ k, t ≤ ψ.dataTime s i k := by
    intro i
    obtain ⟨F, hF⟩ := uniform (fun k F => ∀ s, F ≤ s → t ≤ ψ.dataTime s i k)
      (fun _ a b hab h s hs => h s (by omega)) (fun k => hfair.2 i k t)
    exact ⟨F, fun s hs k => hF k s hs⟩
  obtain ⟨F, hF⟩ := uniform (fun i F => ∀ s, F ≤ s → ∀ k, t ≤ ψ.dataTime s i k)
    (fun _ a b hab h s hs => h s (by omega)) h1
  exact ⟨F, fun s hs i k => hF i s hs k⟩


/-! ## The phases -/

variable {N : Network} {S : List Nat} {p : Prefix}

theorem states_val (Y : Fin N.size → RouterState) (j : Nat) (hj : j < N.size) :
    N.states Y j = Y ⟨j, hj⟩ := by
  simp [Network.states, hj]

theorem init_inv (i : Fin N.size) : Inv N S p i (N.init i) := by
  refine ⟨by simp [Network.init], by simp [Network.init], by simp [Network.init], ?_⟩
  intro y hy; simp [Network.init, RouterState.routes] at hy

theorem crosses_sender {i : Nat} {l : BgpLink} (h : crosses N S i l = true) :
    ∃ k, N.routers[l.sender]? = some k := by
  unfold crosses linkOutcome at h
  cases hk : N.routers[l.sender]? with
  | none => simp [hk] at h
  | some k => exact ⟨k, rfl⟩

theorem class_ext : ∀ S ∈ allS, ∀ d : Bool, (classOf S d).contains externalTag = true ∧
    ∀ t < 8, (classOf S d).contains (tenantTag (t + 1)) = S.contains (t + 1) := by
  decide

theorem tenant_tracked (t : Nat) (ht : t < 8) : tenantTag (t + 1) ∈ tracked := by
  simp only [tracked, List.mem_append, List.mem_map, List.mem_range]
  exact Or.inr ⟨t, ht, rfl⟩

/-- **The property, for a network that passes the checks.** -/
theorem eventually_stable (h : Hyp N S p) :
    N.system.EventuallyStable (Announced N p S []) N.init (External.Requirement N p S) := by
  intro ψ hfair env henv
  have hlive : ∀ i, ψ.Live i := hfair.1
  have hinv : ∀ t (i : Fin N.size), Inv N S p i (N.system.run ψ env N.init t i) :=
    N.system.run_invariant_adm (Announced N p S []) (fun i x => Inv N S p i x) N.init
      (fun i => init_inv i) (fun i Y x hx hY => inv_update h i Y x hx hY) ψ env henv
  -- Phase A: main RIBs resolve next hops.
  obtain ⟨TA, hTA⟩ := uniform
    (fun i T => ∀ t, T ≤ t → Ready N.routers[i] (N.system.run ψ env N.init t i))
    (fun _ a b hab h t ht => h t (by omega))
    (fun i => persist N.system ψ env N.init i (Ready N.routers[i]) 0 (hlive i)
      (fun s _ _ => update_ready h i _ _ (henv _ _) (fun k => hinv _ k)))
  obtain ⟨FA, hFA⟩ := fresh hfair TA
  -- Phase B: the cores.
  obtain ⟨TB, hTB⟩ := uniform
    (fun i T => tierOf N i = 2 → ∀ t, T ≤ t → HasP p (N.system.run ψ env N.init t i))
    (fun _ a b hab h ht t htt => h ht t (by omega))
    (fun i => by
      by_cases ht : tierOf N i = 2
      · obtain ⟨T, hT⟩ := persist N.system ψ env N.init i (HasP p) FA (hlive i)
          (fun s hs _ => update_has_core h i _ _ (henv _ _)
            (hTA i _ (hFA (s + 1) (by omega) i i)) ht)
        exact ⟨T, fun _ => hT⟩
      · exact ⟨0, fun h' => absurd h' ht⟩)
  obtain ⟨FB, hFB⟩ := fresh hfair (max TA TB)
  -- A router that reads, over a link the route crosses, neighbors of a tier that holds routes.
  have phase : ∀ (tr ts : Nat) (T F : Nat),
      (∀ j : Fin N.size, tierOf N j = ts → ∀ t, T ≤ t → HasP p (N.system.run ψ env N.init t j)) →
      (∀ s, F ≤ s → ∀ i k, max TA T ≤ ψ.dataTime s i k) →
      (∀ i : Fin N.size, tierOf N i = tr → ∃ l ∈ N.routers[i].bgpLinks,
        tierOf N l.sender = ts ∧ crosses N S i l = true) →
      ∃ T', ∀ i : Fin N.size, tierOf N i = tr → ∀ t, T' ≤ t →
        HasP p (N.system.run ψ env N.init t i) := by
    intro tr ts T F hT hF hlinks
    refine uniform (fun i T' => tierOf N i = tr → ∀ t, T' ≤ t →
        HasP p (N.system.run ψ env N.init t i))
      (fun _ a b hab h ht t htt => h ht t (by omega)) (fun i => ?_)
    by_cases ht : tierOf N i = tr
    · obtain ⟨l, hl, hts, hcr⟩ := hlinks i ht
      obtain ⟨k, hk⟩ := crosses_sender hcr
      obtain ⟨hj, _⟩ := Array.getElem?_eq_some_iff.mp hk
      obtain ⟨T', hT'⟩ := persist N.system ψ env N.init i (HasP p) F (hlive i)
        (fun s hs _ => by
          have hd := hF (s + 1) (by omega)
          refine update_has_link h i _ _ (henv _ _) (fun k => hinv _ k)
            (hTA i _ (Nat.le_trans (Nat.le_max_left _ _) (hd i i))) hl hcr hk ?_
          erw [states_val _ _ hj]
          exact hT ⟨l.sender, hj⟩ hts _ (Nat.le_trans (Nat.le_max_right _ _) (hd i ⟨l.sender, hj⟩)))
      exact ⟨T', fun _ => hT'⟩
    · exact ⟨0, fun h' => absurd h' ht⟩
  -- Phase C: the aggregation routers; phase D: the edge routers.
  obtain ⟨TC, hTC⟩ := phase 1 2 TB FB (fun j hj t ht => hTB j hj t ht)
    (fun s hs i k => hFB s hs i k)
    (fun i ht => (rc_parts (rc h i)).2.2.2.2.2.2.2.2.2.2.2.2.2.1 ht)
  obtain ⟨FC, hFC⟩ := fresh hfair (max TA TC)
  obtain ⟨TD, hTD⟩ := phase 0 1 TC FC hTC (fun s hs i k => hFC s hs i k)
    (fun i ht => (rc_parts (rc h i)).2.2.2.2.2.2.2.2.2.2.2.2.2.2 ht)
  refine ⟨TD, fun t ht => ⟨fun i hi => ?_, fun i r hr => ?_⟩⟩
  · obtain ⟨y, hy, hyp⟩ := hTD i (tier_of_isEdge hi) t ht
    exact ⟨y, hy, hyp⟩
  · obtain ⟨hrm, hrp⟩ := hr
    have hcls := (hinv t i).2.1 r hrm hrp
    have hce := class_ext S h.hS (tierOf N i != 2)
    refine ⟨?_, fun t' h1 h8 => ?_⟩
    · have := hcls.comms externalTag (by decide)
      show r.communities.contains externalTag = true
      rw [this]; exact hce.1
    · obtain ⟨u, rfl⟩ : ∃ u, t' = u + 1 := ⟨t' - 1, by omega⟩
      have := hcls.comms _ (tenant_tracked u (by omega))
      show r.communities.contains (tenantTag (u + 1)) = true ↔ u + 1 ∈ S
      rw [this, hce.2 u (by omega)]
      simp


/-- The tenant sets of the property are those of `allS`. -/
theorem mem_allS (S : List Nat) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    S ∈ allS := by
  simp only [allS, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
  match S, hne, h2 with
  | [], h, _ => exact absurd rfl h
  | [a], _, _ =>
    have := hS a (by simp)
    exact Or.inl ⟨a - 1, by omega, by simp; omega⟩
  | [a, b], _, _ =>
    have ha := hS a (by simp)
    have hb := hS b (by simp)
    exact Or.inr ⟨a - 1, by omega, b - 1, by omega, by simp; omega⟩
  | _ :: _ :: _ :: _, _, h2 => simp at h2


/-- The tenant sets, in 8 chunks checked separately. -/
def chunk (j : Nat) : List (List Nat) := (allS.drop (9 * j)).take 9

theorem allS_chunks : ∀ S ∈ allS, ∃ j, j < 8 ∧ S ∈ chunk j := by decide

end FatTreeProof
