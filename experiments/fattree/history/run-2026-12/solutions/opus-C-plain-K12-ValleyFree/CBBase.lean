import experiments.fattree.runs.trial.RouterConds

/-!
# The converges-before graph: predicates, invariant, and the lemmas about one update
-/

namespace FatTree.Plain.K12.Proof

set_option maxRecDepth 100000

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-! ## The main RIB -/

/-- A route that no offered route of its prefix beats enters the main RIB. -/
theorem mem_mainRib_of_best {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (hbest : ∀ y ∈ rs, y.network = c.network → y.nonRouting = false →
      Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference c) = false) :
    c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = c.network
  · exact Or.inr (hbest y hy hyn (by simpa using hynr))
  · exact Or.inl hyn

/-- A route of the main RIB is not beaten by any routing route offered for its prefix. -/
theorem not_beaten_of_mem_mainRib {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs)
    {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false) (hn : c.network = y.network) :
    Rib.morePreferred (Rib.mainPreference c) (Rib.mainPreference y) = false := by
  unfold mainRib LeanBatfish.bestBy at hy
  have h1 := (Array.mem_filter.mp (mem_dedup hy)).2
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h1
  rcases h1 c (Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩) with h | h
  · exact absurd hn h
  · exact h

theorem morePreferred_zero (k : Nat × Nat) : Rib.morePreferred k (0, 0) = false := by
  simp [Rib.morePreferred]

/-! ## The predicates -/

/-- The indices of the converged predicates. -/
inductive Idx where
  | conn | dst
  deriving DecidableEq, Repr

/-- The router's main RIB holds its connected routes, active. -/
def ConnQ (v : Fin network.size) (X : RouterState) : Prop :=
  ∀ c ∈ (network.routers[v.val]'v.isLt).base, c.nonRouting = false → c.admin = 0 → c.metric = 0 →
    c ∈ X.main ∧ (Rib.ofRoutes X.main).isActive c = true

/-- The router holds routes for the destination of length at most its distance, and selects one
that it sends. -/
def DstQ (v : Fin network.size) (X : RouterState) : Prop :=
  (∀ r ∈ X.main, r.network = FatTree.dst → r.bgp = none ∨ len r ≤ dist (role v)) ∧
  (∀ r ∈ X.bgpBest, r.network = FatTree.dst → len r ≤ dist (role v)) ∧
  ∃ r ∈ X.bgpBest, r.network = FatTree.dst ∧ (∃ a, r.bgp = some a) ∧
    ((Rib.ofRoutes X.main).isActive r = true ∨ (r.bgp.map (·.receivedFrom)) = some .self)

def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn => ConnQ v
  | .dst => DstQ v

def Inv (v : Fin network.size) (X : RouterState) : Prop := KeepsBlockP blk (P v) X

/-! ## One update -/

theorem states_inv {Y : network.system.States} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP blk (P k) (network.states Y k) := by
  unfold Network.states
  by_cases h : k < network.size
  · simp only [h, ↓reduceDIte]; exact hY ⟨k, h⟩
  · simp only [h, ↓reduceDIte]; exact keepsBlockP_empty

theorem quiet_nh {v : Fin network.size} {x : Input} (hx : FatTree.Quiet network v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  have hx' : x = #[] := hx
  rw [hx'] at ha
  simp at ha

/-- The update of router `v`, as its step. -/
theorem update_step (v : Fin network.size) (Y : network.system.States) {x : Input}
    (hx : FatTree.Quiet network v x) :
    ∃ st, (network.routers[v.val]'v.isLt).step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network stepCheck_ok v Y x (quiet_nh hx)

/-- **The invariant is kept.** -/
theorem inv_update (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : FatTree.Quiet network v x) (hY : ∀ w, Inv w (Y w)) :
    Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step v Y hx
  rw [heq]
  have hidx := (facts_parts v).1
  have := step_blockP (M := M) hst (blockRouter v) (by rw [hidx]; exact states_inv hY _)
    (by intro a ha; have hx' : x = #[] := hx; rw [hx'] at ha; simp at ha)
    (fun l _ => states_inv hY _) (fun l _ => states_inv hY _) (fun l _ => states_inv hY _)
  rw [hidx] at this
  exact this

/-- **The CB-root of `conn`**: every update puts the connected routes in the main RIB. -/
theorem conn_root (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : FatTree.Quiet network v x) : ConnQ v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step v Y hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro c hc hnr ha hm
  have hk : Rib.mainPreference c = (0, 0) := by simp [Rib.mainPreference, ha, hm]
  have key : ∀ rs, c ∈ rs → c ∈ mainRib rs := fun rs h =>
    mem_mainRib_of_best h hnr (fun y _ _ _ => by rw [hk]; exact morePreferred_zero _)
  have hin : ∀ rs : Array Route, c ∈ (network.routers[v.val]'v.isLt).base ++ rs := fun rs =>
    Array.mem_append_left _ hc
  rw [hmain]
  simp only [Array.append_assoc] at key ⊢
  exact ⟨key _ (hin _), isActive_mainRib (key _ (hin _))⟩

end FatTree.Plain.K12.Proof
