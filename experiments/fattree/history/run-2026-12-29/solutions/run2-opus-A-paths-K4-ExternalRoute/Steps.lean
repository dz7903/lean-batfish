import experiments.fattree.runs.trial.Live

/-!
# What one update does (statements)

The network-specific facts the proof rests on, for a prefix `p` outside the fabric announced
with AS paths of class `t`.
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree

variable {p : Prefix} {t : Nat}

theorem inv_init (i : Fin network.size) : Inv p t i (network.init i) := by
  simp [Inv, Network.init]

/-- Updates keep the invariant. -/
theorem inv_step (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    (Y : network.system.States) (x : Input) (hx : Announced network p t i x)
    (hY : ∀ k, Inv p t k (Y k)) : Inv p t i (network.system.update i Y x) :=
  inv_of_update hp h1 h8 i Y x hx hY

/-- What every update gives. -/
theorem post_step (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    (Y : network.system.States) (x : Input) (hx : Announced network p t i x)
    (hY : ∀ k, Inv p t k (Y k)) : Post p i (network.system.update i Y x) :=
  post_of_update hp i Y x (announced_nh hx) (inv_step hp h1 h8 i Y x hx hY)

/-- A core that reads its own state after an update selects a route for `p`. -/
theorem core_step (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    (Y : network.system.States) (x : Input) (hx : Announced network p t i x)
    (hY : ∀ k, Inv p t k (Y k) ∧ Post p k (Y k)) (hi : IsCore network i) :
    Has p (network.system.update i Y x) :=
  core_step' hp h1 h8 i Y x hx hY hi

/-- An aggregation router that reads cores that select a route for `p` selects one. -/
theorem aggr_step (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    (Y : network.system.States) (x : Input) (hx : Announced network p t i x)
    (hY : ∀ k, Inv p t k (Y k) ∧ Post p k (Y k) ∧ (IsCore network k → Has p (Y k)))
    (hi : IsAggr i) : Has p (network.system.update i Y x) :=
  aggr_step' hp h1 h8 i Y x hx hY hi

/-- An edge router that reads aggregation routers that select a route for `p` selects one. -/
theorem edge_step (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    (Y : network.system.States) (x : Input) (hx : Announced network p t i x)
    (hY : ∀ k, Inv p t k (Y k) ∧ Post p k (Y k) ∧ (IsAggr k → Has p (Y k)))
    (hi : IsEdge network i) : Has p (network.system.update i Y x) :=
  edge_step' hp h1 h8 i Y x hx hY hi

/-- The requirement, from the invariant and routes at the edge routers. -/
theorem requirement_of (X : Fin network.size → RouterState) (hinv : ∀ i, Inv p t i (X i))
    (hedge : ∀ i, IsEdge network i → Has p (X i)) : External.Requirement network p t X := by
  refine ⟨hedge, fun i r ⟨hr, hn⟩ => ?_⟩
  obtain ⟨⟨hc, hcl, _⟩, _⟩ := (hinv i).2.1 r hr hn
  exact ⟨hc, hcl⟩

end FatTree.Paths.K4.Trial
