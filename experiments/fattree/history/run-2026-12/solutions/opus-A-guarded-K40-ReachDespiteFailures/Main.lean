import experiments.fattree.runs.trial.Paths
import experiments.fattree.runs.trial.Live

/-!
# The proof, from the computed checks

`allChecks` collects every computed check; `main` proves the property from
`allChecks = true`.
-/

namespace FatTree.Guarded.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

attribute [local irreducible] network

/-- Every check, computed. -/
def allChecks : Bool :=
  network.stepCheck && decide (oN < network.size) &&
  (List.finRange network.size).all (fun i =>
    routerB i && (tier (hostOf network i) != some 0 || edgeB i.val)) &&
  (if h : oN < network.size then originB ⟨oN, h⟩ else false)

/-- A finite family of eventual properties holds together from some time on. -/
theorem eventually_all {n : Nat} (P : Fin n → Nat → Prop)
    (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) : ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  have : ∀ l : List (Fin n), ∃ T, ∀ t, T ≤ t → ∀ i ∈ l, P i t := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ _ _ hi => by cases hi⟩
    | cons a as ih =>
      obtain ⟨T₁, h₁⟩ := ih
      obtain ⟨T₂, h₂⟩ := h a
      refine ⟨max T₁ T₂, fun t ht i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h₂ t (by omega)
      · exact h₁ t (by omega) i hi
  obtain ⟨T, hT⟩ := this (List.finRange n)
  exact ⟨T, fun t ht i => hT t ht i (List.mem_finRange i)⟩

section
variable (hc : allChecks = true)
include hc

theorem hc_step : network.stepCheck = true := by
  simp only [allChecks, Bool.and_eq_true] at hc; exact hc.1.1.1

theorem hc_oN : oN < network.size := by
  simp only [allChecks, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.1.1.2

theorem hc_router (i : Fin network.size) : routerB i = true := by
  simp only [allChecks, Bool.and_eq_true, List.all_eq_true] at hc
  exact (hc.1.2 i (List.mem_finRange i)).1

theorem hc_edge (i : Fin network.size) (he : FatTree.IsEdge network i) : edgeB i.val = true := by
  simp only [allChecks, Bool.and_eq_true, List.all_eq_true] at hc
  have := (hc.1.2 i (List.mem_finRange i)).2
  unfold FatTree.IsEdge at he
  rw [he] at this
  simpa using this

theorem hc_origin : originB ⟨oN, hc_oN hc⟩ = true := by
  have h2 := hc
  simp only [allChecks, Bool.and_eq_true] at h2
  have := h2.2
  rw [dif_pos (hc_oN hc)] at this
  exact this

theorem hc_index (i : Fin network.size) : (R i).index = i.val := by
  have := hc_router hc i
  simp only [routerB, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1.1.1.1.1.1

theorem hc_bgp (i : Fin network.size) : ∃ p, (R i).bgp = some p := by
  have := hc_router hc i
  simp only [routerB, Bool.and_eq_true] at this
  have h := this.1.1.1.1.1.1.2
  revert h
  generalize (R i).bgp = ob
  cases ob with
  | none => intro h; cases h
  | some p => intro _; exact ⟨p, rfl⟩

theorem hc_noself (i : Fin network.size) : ¬ FatTree.Link network i i := by
  have := hc_router hc i
  simp only [routerB, Bool.and_eq_true, Array.all_eq_true', bne_iff_ne, ne_eq] at this
  have h := this.1.1.1.1.1.2
  rintro ⟨l, hl, hs⟩
  exact h l hl hs

end

section run
variable (hc : allChecks = true) (F : List (Fin network.size × Fin network.size))
  (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2)
  (ψ : Schedule network.size) (hψ : ψ.FairExcept (FatTree.bothWays network F))
  (env : network.system.Env) (henv : ∀ t i, FatTree.Quiet network i (env t i))
include hc hF hψ henv

/-- The run. -/
abbrev X := network.system.run ψ env network.init

theorem env_nil (t : Nat) (i : Fin network.size) : env t i = #[] := henv t i

theorem inv_run : ∀ t k, Inv k (X ψ env t k) :=
  System.run_invariant_adm network.system (FatTree.Quiet network) Inv network.init inv_init
    (fun i Y x hx hY => by
      have : x = #[] := hx
      subst this
      exact inv_update (hc_step hc) i (hc_router hc i) hY) ψ env henv

theorem fresh_of_alive (u v : Fin network.size)
    (halive : ∀ f ∈ F, ¬ ((f.1, f.2) = (u, v) ∨ (f.1, f.2) = (v, u))) : ψ.Fresh v u := by
  apply hψ.2
  intro hmem
  obtain ⟨f, hf, hmem⟩ := List.mem_flatMap.mp hmem
  apply halive f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h
  · exact Or.inl h.symm
  · right
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← h1, ← h2]

theorem fresh_self (v : Fin network.size) : ψ.Fresh v v := by
  apply fresh_of_alive hc F hF ψ hψ env henv
  intro f hf h
  rcases h with h | h <;>
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have := hF f hf
    rw [h1, h2] at this
    exact hc_noself hc v this

theorem pm_eventually (k : Fin network.size) : ∃ T, ∀ t, T ≤ t → Pm k (X ψ env t k) :=
  eventually_of_updates network.system ψ env network.init k (Pm k) (hψ.1 k)
    ⟨0, fun t _ _ => by rw [env_nil hc F hF ψ hψ env henv]; exact pm_update (hc_step hc) k _⟩

theorem has_link_eventually (u v : Fin network.size) (hg : goodLink u v = true)
    (hfresh : ψ.Fresh v u) (hu : ∃ T, ∀ t, T ≤ t → Has (X ψ env t u)) :
    ∃ T, ∀ t, T ≤ t → Has (X ψ env t v) := by
  apply eventually_of_updates network.system ψ env network.init v Has (hψ.1 v)
  obtain ⟨T₁, h₁⟩ := fresh_reads network.system ψ env network.init v u Has hfresh hu
  obtain ⟨T₂, h₂⟩ := fresh_reads network.system ψ env network.init v v (Pm v)
    (fresh_self hc F hF ψ hψ env henv v) (pm_eventually hc F hF ψ hψ env henv v)
  refine ⟨max T₁ T₂, fun t ht _ => ?_⟩
  rw [env_nil hc F hF ψ hψ env henv]
  exact has_link (hc_step hc) u v (hc_index hc v) (hc_bgp hc v) (hc_bgp hc u) hg
    (fun k => inv_run hc F hF ψ hψ env henv _ k) (h₁ t (by omega)) (h₂ t (by omega))

theorem has_origin_eventually :
    ∃ T, ∀ t, T ≤ t → Has (X ψ env t ⟨oN, hc_oN hc⟩) := by
  apply eventually_of_updates network.system ψ env network.init _ Has (hψ.1 _)
  obtain ⟨T₂, h₂⟩ := fresh_reads network.system ψ env network.init ⟨oN, hc_oN hc⟩ ⟨oN, hc_oN hc⟩
    (Pm ⟨oN, hc_oN hc⟩) (fresh_self hc F hF ψ hψ env henv _) (pm_eventually hc F hF ψ hψ env henv _)
  refine ⟨T₂, fun t ht _ => ?_⟩
  rw [env_nil hc F hF ψ hψ env henv]
  exact has_origin (hc_step hc) _ (hc_index hc _) (hc_origin hc) (h₂ t ht)

/-- Router `k` (a number) selects a route for the destination from some time on. -/
def EvN (k : Nat) : Prop := ∀ h : k < network.size, ∃ T, ∀ t, T ≤ t → Has (X ψ env t ⟨k, h⟩)

/-- A link that no failed link is. -/
def Alive (uv : Nat × Nat) : Prop :=
  ∀ f ∈ F, ¬ ((f.1.val, f.2.val) = uv ∨ (f.1.val, f.2.val) = (uv.2, uv.1))

theorem chain : ∀ (P : List Nat) (a : Nat), EvN ψ env a →
    (∀ uv ∈ links (a :: P), goodLinkN uv.1 uv.2 = true ∧ Alive F uv) →
    ∀ w, (a :: P).getLast? = some w → EvN ψ env w := by
  intro P
  induction P with
  | nil =>
    intro a ha _ w hw
    simp at hw; subst hw; exact ha
  | cons b P ih =>
    intro a ha hl w hw
    apply ih b _ (fun uv huv => hl uv (by simp [links, huv])) w (by simpa using hw)
    intro hb
    have hab := hl (a, b) (by simp [links])
    obtain ⟨hg, halive⟩ := hab
    unfold goodLinkN at hg
    split at hg
    case isFalse => cases hg
    rename_i hlt
    refine has_link_eventually hc F hF ψ hψ env henv ⟨a, hlt.1⟩ ⟨b, hlt.2⟩ hg ?_ (ha hlt.1)
    apply fresh_of_alive hc F hF ψ hψ env henv
    intro f hf h
    apply halive f hf
    rcases h with h | h
    · left; obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]
    · right; obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2]

theorem edge_eventually (hk : F.length ≤ 19) (i : Fin network.size)
    (he : FatTree.IsEdge network i) : ∃ T, ∀ t, T ≤ t → Has (X ψ env t i) := by
  have hcheck := hc_edge hc i he
  obtain ⟨m, hm, hmF⟩ := surviving_path i.val (F.map fun f => (f.1.val, f.2.val))
    (by simpa using hk)
  unfold edgeB at hcheck
  have hcm := List.all_eq_true.mp hcheck m (List.mem_range.mpr hm)
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hcm
  obtain ⟨⟨hhead, hlast⟩, hlinks⟩ := hcm
  generalize hP : pathOf i.val m = P at hhead hlast hlinks
  cases P with
  | nil => cases hhead
  | cons a P =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have := chain hc F hF ψ hψ env henv P oN
      (fun h => has_origin_eventually hc F hF ψ hψ env henv) ?_ i.val hlast i.isLt
    · exact this
    intro uv huv
    obtain ⟨⟨hg, hh1⟩, hh2⟩ := hlinks uv huv
    refine ⟨hg, fun f hf h => ?_⟩
    rcases h with h | h
    · exact hmF (f.1.val, f.2.val) (List.mem_map.mpr ⟨f, hf, rfl⟩) (by rw [h]; exact hh1)
    · exact hmF (f.1.val, f.2.val) (List.mem_map.mpr ⟨f, hf, rfl⟩) (by rw [h]; exact hh2)

end run

theorem main (hc : allChecks = true) (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2) (hk : F.length ≤ 19) :
    network.system.EventuallyStableExcept (FatTree.bothWays network F) (FatTree.Quiet network)
      network.init (FatTree.ReachDespiteFailures.Requirement network) := by
  intro ψ hψ env henv
  obtain ⟨T, hT⟩ := eventually_all (fun i t => FatTree.IsEdge network i →
      Has (X ψ env t i)) (fun i => by
    by_cases he : FatTree.IsEdge network i
    · obtain ⟨T, hT⟩ := edge_eventually hc F hF ψ hψ env henv hk i he
      exact ⟨T, fun t ht _ => hT t ht⟩
    · exact ⟨0, fun _ _ h => absurd h he⟩)
  refine ⟨T, fun t ht i he => ?_⟩
  obtain ⟨r, hr, hrb⟩ := hT t ht i he
  refine ⟨r, hr, ?_⟩
  simpa [blk] using hrb

end FatTree.Guarded.K40.Trial
