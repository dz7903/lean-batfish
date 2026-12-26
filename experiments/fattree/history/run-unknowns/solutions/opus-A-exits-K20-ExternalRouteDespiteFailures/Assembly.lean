import experiments.fattree.runs.trial.Framework
import experiments.fattree.spec.Properties.External

/-!
# The property from facts about single updates

`of_facts` proves `ExternalRoute` despite failures for any network `N` from facts about one
router's update (`Facts`):

* an invariant `Inv` of every router that makes every selected route for `p` good;
* `Warm`, which every update gives (in the fat trees: the router's connected routes);
* every core outside `W` selects a route for `p` after an update from a warm state;
* along an *open* link `u → v`, `v` selects a route for `p` after an update from a warm state
  that reads a state of `u` selecting one;
* every edge router has four *branches* (an aggregation router `a` and a core `c`, with the
  links `c → a` and `a → e` open), with pairwise different aggregation routers and cores.

Three failures (failed links and cores in `W`) break at most three branches, so one branch
always works, and routes for `p` flow along it.
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

/-- Router state `x` selects a BGP route for `p`. -/
def HasP (p : Prefix) (x : RouterState) : Prop := ∃ r, Selects x p r

/-- A branch of edge router `e`: an aggregation router and a core. -/
structure Branches (n : Nat) where
  agg : Fin 4 → Fin n
  core : Fin 4 → Fin n

structure Facts (N : Network) (p : Prefix) (S : List Nat) (W : List (Fin N.size)) where
  Inv : Fin N.size → RouterState → Prop
  Warm : Fin N.size → RouterState → Prop
  Open : Fin N.size → Fin N.size → Prop
  Fed : Fin N.size → Prop
  Ready : Fin N.size → RouterState → Prop
  ready : ∀ i x, Ready i x → HasP p x
  init : ∀ i, Inv i {}
  step : ∀ i Y x, Announced N p S W i x → (∀ k, Inv k (Y k)) →
    Inv i (N.system.update i Y x)
  good : ∀ i x r, Inv i x → Selects x p r →
    (communitiesOf r).contains externalTag = true ∧ ForTenants S r
  warm : ∀ i Y x, Announced N p S W i x → Warm i (N.system.update i Y x)
  core : ∀ c, Fed c → c ∉ W → ∀ Y x, Announced N p S W c x → (∀ k, Inv k (Y k)) →
    Warm c (Y c) → Ready c (N.system.update c Y x)
  relay : ∀ u v, Open u v → ∀ Y x, Announced N p S W v x → (∀ k, Inv k (Y k)) →
    Warm v (Y v) → Ready u (Y u) → Ready v (N.system.update v Y x)
  noSelf : ∀ i, ¬ Link N i i
  branches : ∀ e, IsEdge N e → ∃ b : Branches N.size,
    (∀ j, Fed (b.core j) ∧ Open (b.core j) (b.agg j) ∧ Open (b.agg j) e) ∧
    (∀ j k, b.agg j = b.agg k → j = k) ∧ (∀ j k, b.core j = b.core k → j = k) ∧
    (∀ j k, b.agg j ≠ b.core k) ∧ (∀ j, b.agg j ≠ e ∧ b.core j ≠ e)

theorem mem_bothWays {N : Network} {F : List (Fin N.size × Fin N.size)} {u v : Fin N.size} :
    (u, v) ∈ bothWays N F ↔ (u, v) ∈ F ∨ (v, u) ∈ F := by
  simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    Prod.exists]
  constructor
  · rintro ⟨a, b, hab, h | h⟩
    · cases h; exact Or.inl hab
    · cases h; exact Or.inr hab
  · rintro (h | h)
    · exact ⟨u, v, h, Or.inl rfl⟩
    · exact ⟨v, u, h, Or.inr rfl⟩

/-- What breaks branch `j` of edge router `e`. -/
def Touch {n : Nat} (b : Branches n) (e : Fin n) (j : Fin 4) : (Fin n × Fin n) ⊕ Fin n → Prop
  | .inr c => c = b.core j
  | .inl (x, y) => (x = b.core j ∧ y = b.agg j) ∨ (x = b.agg j ∧ y = b.core j) ∨
      (x = b.agg j ∧ y = e) ∨ (x = e ∧ y = b.agg j)

theorem touch_unique {n : Nat} {b : Branches n} {e : Fin n}
    (ha : ∀ j k, b.agg j = b.agg k → j = k) (hc : ∀ j k, b.core j = b.core k → j = k)
    (hac : ∀ j k, b.agg j ≠ b.core k) (he : ∀ j, b.agg j ≠ e ∧ b.core j ≠ e)
    {j k : Fin 4} {w} (hj : Touch b e j w) (hk : Touch b e k w) : j = k := by
  rcases w with ⟨x, y⟩ | c
  · simp only [Touch] at hj hk
    have h1 := he j; have h2 := he k
    rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hk with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
    all_goals first
      | exact ha _ _ h4 | exact ha _ _ h3 | exact hc _ _ h3 | exact hc _ _ h4
      | exact absurd h3 (hac _ _) | exact absurd h4 (hac _ _)
      | exact absurd h3.symm (hac _ _) | exact absurd h4.symm (hac _ _)
      | exact absurd h3 h1.1 | exact absurd h4 h1.1 | exact absurd h3 h1.2 | exact absurd h4 h1.2
      | exact absurd h3.symm h2.1 | exact absurd h4.symm h2.1
      | exact absurd h3.symm h2.2 | exact absurd h4.symm h2.2
      | exact absurd h3 h2.1 | exact absurd h4 h2.1
  · simp only [Touch] at hj hk
    subst hj; exact hc _ _ hk

/-- With at most three failures, one of four disjoint branches works. -/
theorem some_branch_works {n : Nat} (F : List (Fin n × Fin n)) (W : List (Fin n))
    (hk : F.length + W.length ≤ 3) (b : Branches n) (e : Fin n)
    (ha : ∀ j k, b.agg j = b.agg k → j = k) (hc : ∀ j k, b.core j = b.core k → j = k)
    (hac : ∀ j k, b.agg j ≠ b.core k) (he : ∀ j, b.agg j ≠ e ∧ b.core j ≠ e) :
    ∃ j, b.core j ∉ W ∧ (b.core j, b.agg j) ∉ F ∧ (b.agg j, b.core j) ∉ F ∧
      (b.agg j, e) ∉ F ∧ (e, b.agg j) ∉ F := by
  let L : List ((Fin n × Fin n) ⊕ Fin n) := F.map .inl ++ W.map .inr
  have hL : L.length ≤ 3 := by simp [L]; omega
  have wit : ∀ j, (b.core j ∈ W ∨ (b.core j, b.agg j) ∈ F ∨ (b.agg j, b.core j) ∈ F ∨
      (b.agg j, e) ∈ F ∨ (e, b.agg j) ∈ F) → ∃ w ∈ L, Touch b e j w := by
    intro j h
    rcases h with h | h | h | h | h
    · exact ⟨.inr (b.core j), by simp [L, h], rfl⟩
    · exact ⟨.inl (b.core j, b.agg j), by simp [L, h], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨.inl (b.agg j, b.core j), by simp [L, h], Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨.inl (b.agg j, e), by simp [L, h], Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact ⟨.inl (e, b.agg j), by simp [L, h], Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  refine Classical.byContradiction fun hno => ?_
  have hall : ∀ j, ∃ w ∈ L, Touch b e j w := by
    intro j
    apply wit
    refine Classical.byContradiction fun h => hno ⟨j, ?_⟩
    simp only [not_or] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  obtain ⟨w0, h0, t0⟩ := hall 0
  obtain ⟨w1, h1, t1⟩ := hall 1
  obtain ⟨w2, h2, t2⟩ := hall 2
  obtain ⟨w3, h3, t3⟩ := hall 3
  have d : ∀ {j k : Fin 4} {wj wk}, Touch b e j wj → Touch b e k wk → j ≠ k → wj ≠ wk := by
    intro j k wj wk tj tk hjk hw
    subst hw
    exact hjk (touch_unique ha hc hac he tj tk)
  exact four_distinct hL h0 h1 h2 h3 (d t0 t1 (by decide)) (d t0 t2 (by decide))
    (d t0 t3 (by decide)) (d t1 t2 (by decide)) (d t1 t3 (by decide)) (d t2 t3 (by decide))

theorem of_facts (N : Network) (p : Prefix) (S : List Nat)
    (F : List (Fin N.size × Fin N.size)) (W : List (Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2) (hk : F.length + W.length ≤ 3)
    (fx : Facts N p S W) :
    N.system.EventuallyStableExcept (bothWays N F) (Announced N p S W) N.init
      (External.Requirement N p S) := by
  intro ψ hψ env henv
  have hinv : ∀ t i, fx.Inv i (N.system.run ψ env N.init t i) :=
    N.system.run_invariant_adm (Announced N p S W) fx.Inv N.init (fun i => fx.init i)
      fx.step ψ env henv
  have hs : Setting N.system (Announced N p S W) N.init fx.Inv (bothWays N F) ψ env :=
    ⟨hψ, henv, hinv⟩
  have hself : ∀ i, (i, i) ∉ bothWays N F := by
    intro i h
    rw [mem_bothWays, or_self] at h
    exact fx.noSelf i (hF _ h)
  -- every edge router eventually always selects a route for `p`
  have hedge : ∀ e : Fin N.size, ∃ T, ∀ t, T ≤ t →
      (IsEdge N e → HasP p (N.system.run ψ env N.init t e)) := by
    intro e
    by_cases he : IsEdge N e
    · obtain ⟨b, hb, ha, hc, hac, hne⟩ := fx.branches e he
      obtain ⟨j, hW, h1, h2, h3, h4⟩ := some_branch_works F W hk b e ha hc hac hne
      have hcore := source N.system hs fx.Warm fx.warm (fx.Ready (b.core j)) (b.core j) (hself _)
        (fx.core _ (hb j).1 hW)
      have hagg := relay N.system hs fx.Warm fx.warm (fx.Ready (b.core j)) (fx.Ready (b.agg j)) (b.core j) (b.agg j)
        (hself _) (by rw [mem_bothWays]; exact fun h => h.elim h1 h2)
        (fx.relay _ _ (hb j).2.1) hcore
      obtain ⟨T, hT⟩ := relay N.system hs fx.Warm fx.warm (fx.Ready (b.agg j)) (fx.Ready e) (b.agg j) e
        (hself _) (by rw [mem_bothWays]; exact fun h => h.elim h3 h4)
        (fx.relay _ _ (hb j).2.2) hagg
      exact ⟨T, fun t ht _ => fx.ready _ _ (hT t ht)⟩
    · exact ⟨0, fun _ _ h => absurd h he⟩
  obtain ⟨T, hT⟩ := eventually_all hedge
  exact ⟨T, fun t ht => ⟨fun i hi => hT i t ht hi,
    fun i r hr => fx.good i _ r (hinv t i) hr⟩⟩

end FatTreeProof
