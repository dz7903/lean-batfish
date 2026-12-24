import experiments.fattree.runs.trial.Inv

/-!
# Converged predicates: connected routes, and the routes selected for the destination
-/

namespace FatTree.PlainVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- The converged predicates of a router: its connected routes are in its main RIB (`conn`),
and it selects a route for the destination, only shortest ones (`route`). -/
inductive Idx where
  | conn | route
  deriving DecidableEq, Repr

/-- The origin's connected route for the destination. -/
def connectedDst (b : Route) : Bool :=
  b.network == FatTree.dst && b.bgp.isNone && b.protocol == .connected && !b.generated &&
    !b.nonRouting && b.admin == 0 && b.metric == 0

/-- The main RIB has a route to the address of each BGP neighbor (one of its connected routes),
and the origin's main RIB has its connected route for the destination. -/
def ConnQ (N : Network) (v : Fin N.size) (X : RouterState) : Prop :=
  (∃ rs, X.main = mainRib rs) ∧
  (∀ l ∈ N.routers[v].bgpLinks, ∃ b ∈ X.main, covers b l.session.remoteIp = true) ∧
  (kindAt N v = .e0 → ∃ b ∈ X.main, connectedDst b = true)

/-- A best path the router sends to its neighbors: active in its main RIB, or its own. -/
def Sendable (X : RouterState) (r : Route) : Prop :=
  (Rib.ofRoutes X.main).isActive r = true ∨ (r.bgp.map (·.receivedFrom)) = some .self

/-- The router selects a route for the destination that it sends on, and every route it
selects or has in its main RIB for the destination is a shortest one. -/
def RouteQ (N : Network) (v : Fin N.size) (X : RouterState) : Prop :=
  (∃ r ∈ X.bgpBest, r.network = FatTree.dst ∧ r.bgp.isSome = true ∧ Sendable X r) ∧
  (∀ r ∈ X.bgpBest, r.network = FatTree.dst → Sv N v r) ∧
  (∀ r ∈ X.main, r.network = FatTree.dst → Sv N v r)

def Qv (N : Network) (v : Fin N.size) : Idx → RouterState → Prop
  | .conn => ConnQ N v
  | .route => RouteQ N v

theorem mem_mainRib_min {rs : Array Route} {s : Route} (hs : s ∈ rs) (hnr : s.nonRouting = false)
    (ha : s.admin = 0) (hm : s.metric = 0) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem mem_of_mainRib {rs : Array Route} {s : Route} (h : s ∈ mainRib rs) : s ∈ rs := by
  unfold mainRib LeanBatfish.bestBy at h
  exact (Array.mem_filter.mp (Array.mem_filter.mp (mem_dedup h)).1).1

theorem update_step {N : Network} (hN : netCheck N = true) (v : Fin N.size)
    (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧
      N.system.update v Y #[] = st :=
  update_ok N (stepCheck_of hN) v Y #[] (by simp)

def e0Check (N : Network) : Bool :=
  (List.range N.size).all fun v => kindAt N v != .e0 || (N.routers[v]!).base.any connectedDst

/-- **CB-root**: every update puts the connected routes in the main RIB. -/
theorem conn_update {N : Network} (hN : netCheck N = true) (he0 : e0Check N = true)
    (v : Fin N.size) (Y : Fin N.size → RouterState) :
    ConnQ N v (N.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_step hN v Y
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hin : ∀ b ∈ N.routers[v].base, b.nonRouting = false → b.admin = 0 → b.metric = 0 →
      b ∈ st.main := by
    intro b hb h1 h2 h3
    rw [hmain]
    refine mem_mainRib_min ?_ h1 h2 h3
    simp only [Array.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))
  refine ⟨⟨_, hmain⟩, fun l hl => ?_, fun hk => ?_⟩
  · obtain ⟨b, hb, hc⟩ := (routerFacts hN v).links l hl |>.2.2.2.1
    have hc' := hc
    simp only [covers, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc'
    exact ⟨b, hin b hb hc'.1.1.1.2 hc'.1.1.2 hc'.1.2, hc⟩
  · have hcheck : (N.routers[v]!).base.any connectedDst = true := by
      simp only [e0Check, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne,
        ne_eq] at he0
      exact (he0 v v.isLt).resolve_left (by simpa using hk)
    replace hcheck : N.routers[v].base.any connectedDst = true := by
      simpa [getElem!_pos, v.isLt] using hcheck
    obtain ⟨b, hb, hc⟩ := Array.any_eq_true'.mp hcheck
    have hc' := hc
    simp only [connectedDst, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc'
    exact ⟨b, hin b hb hc'.1.1.2 hc'.1.2 hc'.2, hc⟩

/-- With its connected routes, a router resolves the address of each BGP neighbor. -/
theorem resolvable_of_conn {N : Network} {v : Fin N.size}
    {X : RouterState} (hX : ConnQ N v X) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) :
    Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true := by
  obtain ⟨⟨rs, hrs⟩, hcov, _⟩ := hX
  obtain ⟨b, hb, hc⟩ := hcov l hl
  simp only [covers, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hf, _⟩, _⟩, _⟩, hnet⟩ := hc
  rw [hrs] at hb ⊢
  exact resolvable_mainRib hb hf b.network.len.isLt hnet

end FatTree.PlainVF
