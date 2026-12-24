import experiments.fattree.runs.trial.Edge
import experiments.fattree.runs.trial.Local
import LeanBatfishLib.Lemmas.Routing.IsisRoutes

/-!
# The CB-root: the origin selects its own route for the destination
-/

namespace FatTree.PlainVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- The origination at the origin, by the solver on its configuration: the redistribution
policy makes, of a route of its main RIB for the destination that is not a BGP route, a route of
the origin's interface; and of its connected route, a route. -/
def OriginVC (N : Network) : Prop :=
  ∀ v : Fin N.size, kindAt N v = .e0 → ∃ name pol,
    (∀ p, N.routers[v].bgp = some p →
      p.redistributionPolicy = some name ∧ p.independentNetworkPolicy = none) ∧
    N.routers[v].config.routingPolicies.find? name = some pol ∧
    (∀ p x, x.network = FatTree.dst → x.bgp = none → x.generated = false →
      Triple (Bgp.redistribute N.routers[v].config p pol .redistribute x) True
        (fun o => ∀ z, o = some z → OriginRoute z ∧ z.bgp.isSome = true) (fun _ => True)) ∧
    (∀ p x, x.network = FatTree.dst → x.bgp = none → x.protocol = .connected →
      x.generated = false →
      Triple (Bgp.redistribute N.routers[v].config p pol .redistribute x) True
        (fun o => ∃ z, o = some z ∧ z.network = FatTree.dst) (fun _ => False))

/-- Origination at the origin makes routes of its interface, with BGP attributes. -/
theorem origin_fits {N : Network} (ho : OriginVC N) {v : Fin N.size} (hk : kindAt N v = .e0)
    {p : BgpProcess} (hp : N.routers[v].bgp = some p) {name : Option String}
    {mech : OriginMechanism} (hmem : (name, mech) ∈ bgpOrigination N.routers[v].config p)
    {pol : RoutingPolicy} (hpol : name.bind N.routers[v].config.routingPolicies.find? = some pol)
    {x : Route} (hx : Intf .e0 x) (hin : InBlock block x) :
    FitsOptP block (fun z => Intf .e0 z ∧ z.bgp.isSome = true)
      (Bgp.redistribute N.routers[v].config p pol mech x) := by
  obtain ⟨n, pol', hpn, hfind, hA, _⟩ := ho v hk
  obtain ⟨hred, hind⟩ := hpn p hp
  have hcases : name = some n ∧ mech = .redistribute := by
    unfold bgpOrigination at hmem
    split at hmem
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hred, rfl⟩
      · rw [hind] at hpol; cases hpol
    · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨hred, rfl⟩
  obtain ⟨rfl, rfl⟩ := hcases
  simp only [Option.bind_some, hfind, Option.some.injEq] at hpol
  subst hpol
  have hnet := inBlock_iff.mp hin
  obtain ⟨hg, hb | ⟨a, ha, _⟩⟩ := hx
  · intro y hy _
    exact of_triple (hA p x hnet hb hg) hy y rfl
  · rw [redistribute_bgp (by simp [Route.isBgpRoute, ha, hg])]
    intro y hy; cases hy

theorem originOk_of {N : Network} (ho : OriginVC N) : OriginOk N := by
  intro v hk p hp name mech hmem pol hpol x hx hnet y hy hin
  exact (origin_fits ho hk hp hmem hpol hx (inBlock_iff.mpr hnet) y hy hin).1

section
variable {N : Network} (hN : netCheck N = true) (hvc : ∀ l ∈ (table N).links, (table N).Vc l)
  (ho : OriginVC N) (he0 : e0Check N = true)

include hvc in
theorem sendFits_from {v : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks)
    {k : Router} (hk' : N.routers[l.sender]? = some k) {x : Route} (hx : Pv N l.sender x)
    (hin : InBlock block x) :
    SendFitsP block (fun z => Pv N v z ∧ z.bgp.isSome = true) k l.session.reverse
      N.routers[v].config l.session x := by
  have hcfg : k.config = (N.routers[l.sender]!).config := by
    simp [getElem!_def, hk']
  have hnet := inBlock_iff.mp hin
  have hQ : ∀ o : Option Route, (∀ z, o = some z → Pv N v z ∧ fromIp z l.session.remoteIp) →
      ∀ z, o = some z → Pv N v z ∧ z.bgp.isSome = true := by
    intro o h z hz
    obtain ⟨hP, a, ha, _⟩ := h z hz
    exact ⟨hP, by simp [ha]⟩
  refine sendFitsP_of_main hcfg ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      exact triple_conseq (transfer_inv hvc hl hnet (by simp [hb]) hx) hQ (fun _ _ => trivial)
  · intro hnb
    by_cases hk0 : kindAt N l.sender = .e0
    · exact ⟨intf_generated hx, triple_conseq (transferMain_inv hvc hl hk0 hnet hx) hQ
        (fun _ _ => trivial)⟩
    · rw [intf_bgp hk0 hx] at hnb; cases hnb

include hN hvc ho he0 in
/-- **CB-root**: once the origin has its connected routes, its update selects its own route
for the destination. -/
theorem root_update {v : Fin N.size} (hk : kindAt N v = .e0) (Y : Fin N.size → RouterState)
    (hInv : ∀ w : Fin N.size, KeepsBlockP block (Pv N w) (Y w)) (hconn : ConnQ N v (Y v)) :
    RouteQ N v (N.system.update v Y #[]) := by
  have hInv' := inv_update hN hvc (originOk_of ho) v Y hInv
  obtain ⟨st, hst, heq⟩ := update_step hN v Y
  rw [heq] at hInv' ⊢
  have F := routerFacts hN v
  obtain ⟨p, hp, _, _⟩ := F.bgp
  have hXv : N.states Y N.routers[v].index = Y v := by rw [F.index, states_fin]
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  rw [hXv] at hbgpStep
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
      cands).2 := congrArg Prod.snd hsel
  -- The candidates: routes of the interface, with BGP attributes.
  have hfit : Every (FitsP block (fun z => Intf .e0 z ∧ z.bgp.isSome = true)) cands := by
    refine bgpCandidates_fits (Pold := Pv N v) (Pk := Pv N) (M := fun _ _ => False) hc
      F.announcements (by rw [hp] at *; simp_all) ?_ ?_ ?_ ?_ ?_ ?_
      (by intro a ha; simp at ha) ?_ ?_
    · intro name mech hmem pol hpol x hx hin
      have hx' : Intf .e0 x := by simpa [Pv, hk] using hx
      exact origin_fits ho hk hp hmem hpol hx' hin
    · intro ip s hs; rw [F.external] at hs; simp at hs
    · intro l' hl' k _; exact (F.links l' hl').2.1
    · intro l' hl' k _; exact (F.links l' hl').2.2.1
    · intro l' hl' k hk' x hx hin
      have := sendFits_from hvc hl' hk' hx hin
      simpa [Pv, hk] using this
    · exact (Every.ofKeepsP (hInv v)).1
    · intro l' hl'
      have hw := (F.links l' hl').1
      rw [states_fin Y ⟨l'.sender, hw⟩]
      exact (Every.ofKeepsP (hInv _)).1
    · intro l' hl'
      have hw := (F.links l' hl').1
      rw [states_fin Y ⟨l'.sender, hw⟩]
      exact (Every.ofKeepsP (hInv _)).2.2.1
  -- The origin's own route is a candidate.
  obtain ⟨c0, hmain0, hc0d⟩ := hconn.2.2 hk
  simp only [connectedDst, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at hc0d
  obtain ⟨⟨⟨⟨⟨⟨hc0n, hc0b⟩, hc0p⟩, hc0g⟩, _⟩, _⟩, _⟩ := hc0d
  obtain ⟨name, pol, hpn, hfind, _, hB⟩ := ho v hk
  obtain ⟨oo, ho', o, rfl, hon⟩ := of_triple_ok (hB p c0 hc0n hc0b hc0p hc0g)
  have hcand : ∃ y ∈ cands, y.network = FatTree.dst := by
    unfold Router.bgpCandidates at hc
    obtain ⟨originated, horig, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    simp only [pure, Except.pure, Except.ok.injEq] at hc
    subst hc
    have hro : o ∈ originated := by
      have hxpol : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
          (if N.routers[v].config.exportBgpFromBgpRib then
            [(p.redistributionPolicy, OriginMechanism.redistribute),
              (p.independentNetworkPolicy, OriginMechanism.network)]
          else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
        have e := F.exportBgp; simp only [Fin.getElem_fin] at e ⊢; simp [e]
      obtain ⟨zs, hzs⟩ := collect_each horig hxpol
      refine collect_mem horig hxpol hzs ?_
      simp only [(hpn p hp).1, Option.bind_some, hfind] at hzs
      exact collect_mem hzs (x := c0) (zs := #[o]) (Array.mem_toList_iff.mpr hmain0)
        (by have e := ho'; simp only [Fin.getElem_fin] at e ⊢; rw [e]; rfl) (by simp)
    obtain ⟨y1, hy1, hy1n⟩ := localBest_net p hro
    obtain ⟨y, hy, hyk⟩ := evictSameSource_source
      (rs := localBest p originated ++ _ ++ _) (Array.mem_append_left _ (Array.mem_append_left _ hy1))
    refine ⟨y, hy, ?_⟩
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hy1n, hon]
  obtain ⟨y, hy, hyn⟩ := hcand
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  rw [← hbest] at hb
  rw [hyn] at hbn
  have hsv : ∀ r, Intf .e0 r → Sv N v r := fun r h => by simpa [Sv, hk, Short, Intf] using h
  have hbQ := hfit b (mem_selectBgp (Or.inr (hbest ▸ hb))) (inBlock_iff.mpr hbn)
  refine ⟨⟨b, hb, hbn, hbQ.2, Or.inr ?_⟩, ?_, ?_⟩
  · rcases hbQ.1.2 with h | ⟨a, ha, _, _, _, _, hrf⟩
    · have := hbQ.2; rw [h] at this; cases this
    · simp [ha, hrf]
  · intro r hr hrn
    exact hsv r (hfit r (mem_selectBgp (Or.inr (hbest ▸ hr))) (inBlock_iff.mpr hrn)).1
  · intro r hr hrn
    have := (Every.ofKeepsP hInv').1 r hr (inBlock_iff.mpr hrn)
    exact hsv r (by simpa [Pv, hk] using this)

end

end FatTree.PlainVF
