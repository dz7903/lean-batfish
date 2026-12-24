import experiments.fattree.runs.trial.LinkLemmas

/-!
# The invariant: every router keeps the destination's routes in its interface
-/

namespace FatTree.Plain.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- The interface of router `i`. -/
def Pv (i : Nat) : Route → Prop := P (role i)

/-- The invariant of router `v`. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop :=
  KeepsBlockP block (Pv v.val) x ∧ AllFwd x

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, RouterState.routes, Every]

theorem inv_empty (v : Fin network.size) : Inv v {} := ⟨keepsBlockP_empty, allFwd_empty⟩

theorem states_inv {Y : network.system.States} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP block (Pv k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  by_cases h : k < network.size
  · simp only [h, ↓reduceDIte]; exact hY ⟨k, h⟩
  · simp only [h, ↓reduceDIte]; exact ⟨keepsBlockP_empty, allFwd_empty⟩

theorem all_empty {α : Type} {p : α → Bool} {xs : Array α} (h : xs = #[]) : xs.all p = true := by
  subst h; simp

/-- A route of an interface is a BGP route, except the connected route of `edge0_0`. -/
theorem P_bgp {a : Nat} {x : Route} (hx : P a x) :
    x.isBgpRoute = true ∨ (a = 0 ∧ x.bgp = none ∧ x.generated = false ∧ x.protocol = .connected) := by
  match a with
  | 0 =>
    rcases hx with h | h | h
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl (isBgp_of_S (a := 0) h)
    · exact Or.inl (isBgp_of_learned h)
  | 1 => exact Or.inl (isBgp_of_learned hx)
  | 2 => exact Or.inl (isBgp_of_learned hx)
  | 3 => exact Or.inl (isBgp_of_learned hx)
  | _ + 4 => exact Or.inl (isBgp_of_learned hx)

/-- What `edge0_0` originates from a route of its interface is its own route. -/
theorem origination_local (v : Fin network.size) {p : BgpProcess}
    (hp : network.routers[v].bgp = some p) {name : Option String} {mech : OriginMechanism}
    (hm : (name, mech) ∈ bgpOrigination network.routers[v].config p) {pol : RoutingPolicy}
    (hpol : name.bind network.routers[v].config.routingPolicies.find? = some pol)
    {x : Route} (hx : Pv v.val x) (hin : InBlock block x) {y : Route}
    (hy : Bgp.redistribute network.routers[v].config p pol mech x = .ok (some y)) : Local y := by
  rcases P_bgp hx with hb | ⟨h0, hb, hg, hc⟩
  · rw [redistribute_bgpRoute hb] at hy; cases hy
  · have hv := role_eq_zero h0
    have ho := orig12_parts v hv
    rw [hp] at ho
    simp only [Option.map_some, Option.some.injEq] at ho
    rw [ho] at hm
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hc12 : network.routers[v].config = configAt snapshot 12 := by
        rw [config_eq v, hv]
      rw [hc12] at hpol hy
      have hpol' : pol = pol12 := by
        simp only [Option.bind_some] at hpol
        simp [pol12, hpol]
      rw [hpol'] at hy
      obtain ⟨o, ho, z, hz, hl⟩ := of_triple_ok (orig12 p x hb hg hc (inBlock_iff.mp hin))
      rw [ho] at hy
      cases hy
      cases hz
      exact hl
    · cases hpol

/-- The conditions of `step_blockP` on each router. -/
theorem blockRouter (v : Fin network.size) :
    BlockRouterP network block Pv (fun _ _ _ => False) network.routers[v] := by
  have hidx := index_eq v
  obtain ⟨hs, hg, ho, hi, _, _, hol, hl1, hl2, hann, hext, _⟩ := quiet_parts v
  have ho' : network.routers[v.val].ospf = none := ho
  have hi' : network.routers[v.val].isis = none := hi
  refine ⟨?_, all_empty hs, all_empty hg, all_empty hol, all_empty hl1, all_empty hl2,
    by simp [OspfOwnP, ho'], by simp [IsisOwnP, hi'], ?_⟩
  · intro y hy hin
    show Pv network.routers[v].index y
    rw [hidx]
    rcases base_parts v y (Array.mem_toList_iff.mpr hy) with h | ⟨h12, hb, hgen, hc, _⟩
    · exact absurd (inBlock_iff.mp hin) h
    · show P (role v.val) y
      rw [h12]
      exact Or.inl ⟨hb, hgen, hc⟩
  refine ⟨all_empty (Array.eq_empty_of_size_eq_zero hann), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have := bgp_parts v
    rw [hp] at this
    simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, Array.isEmpty_iff] at this
    exact all_empty this.1
  · intro p hp name mech hm pol hpol x hx hin y hy _
    rw [hidx] at hx ⊢
    have hl := origination_local v hp hm hpol hx hin hy
    rcases P_bgp hx with hb | ⟨h0, _⟩
    · rw [redistribute_bgpRoute hb] at hy; cases hy
    · show P (role v.val) y; rw [h0]; exact Or.inr (Or.inl hl)
  · intro ip s hmem
    have := Array.eq_empty_of_size_eq_zero hext
    rw [this] at hmem; simp at hmem
  · intro l hl k _
    exact (link_parts v l (Array.mem_toList_iff.mpr hl)).2.2.1
  · intro l hl k _
    exact all_empty (Array.eq_empty_of_size_eq_zero (link_parts v l (Array.mem_toList_iff.mpr hl)).2.2.2.1)
  · intro l hl k hk x hx hin
    rw [hidx]
    exact (send_P v hl hk x hx hin).mono (fun z hz => hz.1)

theorem inv_update (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : FatTree.Quiet network v x) (hY : ∀ w, Inv w (Y w)) :
    Inv v (network.system.update v Y x) := by
  have hx' : x = #[] := hx
  obtain ⟨st, hst, heq⟩ := update_ok network step_check v Y x (by simp [hx'])
  rw [heq]
  have hidx := index_eq v
  obtain ⟨_, _, _, _, hospf, hisis, _⟩ := quiet_parts v
  have hol' : network.routers[v].ospfLinks = #[] := Array.eq_empty_of_size_eq_zero hospf
  have hil' : network.routers[v].isisLinks = #[] := Array.eq_empty_of_size_eq_zero hisis
  refine ⟨?_, step_fwd hst (fwd_check v) (fun k => (states_inv hY k).2) (by simp [hx'])⟩
  have := step_blockP hst (blockRouter v) (by rw [hidx]; exact (states_inv hY v).1)
    (by simp [hx']) (fun l hl => by rw [hol'] at hl; simp at hl)
    (fun l hl => by rw [hil'] at hl; simp at hl)
    (fun l _ => (states_inv hY l.sender).1)
  rwa [hidx] at this

end FatTree.Plain.K4.Trial
