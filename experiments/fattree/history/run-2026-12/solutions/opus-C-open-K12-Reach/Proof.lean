import experiments.fattree.runs.trial.Graph

/-! # The CB-graph's conditions, and the theorem -/

namespace FatTree.Open.K12.Trial

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Open.K12.network

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory
  LeanBatfish.Theory.IndexedCBGraph Std.WP

/-- The root `sel` at `edge0_0`: once its main RIB has its connected route for `dst`, it
originates a route for `dst` and selects one. -/
theorem sel_root (Y : Fin network.size → RouterState) (x : Input) (hx : Open network e00F x)
    (hY : ∀ w, Inv w (Y w)) (hown : Qf e00F .orig (Y e00F)) :
    Qf e00F .sel (network.system.update e00F Y x) := by
  have hinv := inv_update e00F Y x hx hY
  obtain ⟨st, hst, heq⟩ := update_step e00F Y x hx
  rw [heq] at hinv ⊢
  obtain ⟨p, hp, hbgp, hmain⟩ := step_shape e00F hst
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hc0 := hc
  have he : roleOf e00F = .e00 := e00Facts.role
  have hp0 : p = p0 := by rw [bgp_e00 e00F he] at hp; cases hp; rfl
  subst hp0
  have hcfg := config_e00 e00F he
  -- The connected route in the old main RIB.
  obtain ⟨y, hy, hyn, hynr⟩ := hown
  have hyi : Iface .e00 y := by
    have := (Every.ofKeepsP (hY e00F).1).1 y hy (inBlock_iff.mpr hyn)
    unfold PI at this; rw [he] at this; exact this
  have hyb : y.bgp = none := by
    cases h : y.bgp with
    | none => rfl
    | some a =>
      have := (hyi.2.2.2.2.1 (by simp [h])).1
      rw [hynr] at this; cases this
  have hyc : y.protocol = .connected := hyi.2.2.2.2.2 (by simp [hyb])
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp e00Facts.policy
  obtain ⟨o, hro, z, rfl, hzn⟩ := of_triple_ok (origDeliver .redistribute pol hpol y hyb hyi.2.1 hyc hyn)
  -- The route it originates is a candidate.
  unfold Router.bgpCandidates at hc
  obtain ⟨originated, horig, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  rw [hcfg] at horig
  have hmem : (p0.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if c0.exportBgpFromBgpRib = true then
        [(p0.redistributionPolicy, OriginMechanism.redistribute),
          (p0.independentNetworkPolicy, OriginMechanism.network)]
      else [(p0.redistributionPolicy, OriginMechanism.redistribute)]) := by
    split <;> simp
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hzs' := hzs
  simp only [hpol] at hzs'
  have hy' : y ∈ (network.states Y e00F).main := by rw [states_fin]; exact hy
  have hz1 : z ∈ zs := collect_mem hzs' (x := y) (zs := #[z]) (Array.mem_toList_iff.mpr hy')
    (by simp [hro, bind, Except.bind, pure, Except.pure]) (by simp)
  have hz2 : z ∈ originated := collect_mem horig hmem hzs hz1
  obtain ⟨y', hy'', hy'n⟩ := localBest_keeps p0 hz2
  obtain ⟨c, hcm, hck⟩ := evictSameSource_source (Array.mem_append_left _ (Array.mem_append_left _ hy''))
  rw [hc] at hcm
  have hcn : c.network = dst := (congrArg Prod.fst hck).trans (hy'n.trans hzn)
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p0)
    (main := Rib.ofRoutes (network.states Y e00F).main) (old := (network.states Y e00F).bgp) hcm
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p0) (Rib.ofRoutes (network.states Y e00F).main)
      (network.states Y e00F).bgp cands).2 := congrArg Prod.snd hres
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  obtain ⟨hbi, hbs⟩ := cands_fit e00F hY hp hc0 b hbc (hbn.trans hcn)
  have hbi' : Iface .e00 b := by unfold PI at hbi; rw [he] at hbi; exact hbi
  refine ⟨b, by rw [hbest]; exact hb, hbn.trans hcn, hbs, Or.inr ⟨(hbi'.2.2.2.2.1 hbs).2, ?_⟩⟩
  rw [hcfg]
  exact e00Facts.fromRib

/-- A CB-edge: once the sender selects and sends a route for `dst`, and the receiver's main RIB
resolves its neighbors, the receiver selects a route for `dst` that it sends. -/
theorem edge_step (v : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[v].bgpLinks)
    (hs : l.sender < network.size) (hdl : deliverRoles (roleOf l.sender) (roleOf v) = true)
    (Y : Fin network.size → RouterState) (x : Input) (hx : Open network v x)
    (hY : ∀ w, Inv w (Y w)) (hsrc : Qf ⟨l.sender, hs⟩ .sel (Y ⟨l.sender, hs⟩))
    (hconn : Qf v .conn (Y v)) : Qf v .sel (network.system.update v Y x) := by
  have hinv := inv_update v Y x hx hY
  obtain ⟨st, hst, heq⟩ := update_step v Y x hx
  rw [heq] at hinv ⊢
  obtain ⟨p, hp, hbgp, hmain⟩ := step_shape v hst
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hk : network.routers[l.sender]? = some (network.routers[l.sender]'hs) := getElem?_pos network.routers l.sender hs
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  obtain ⟨b, hb, hbn, hbs, hkeep⟩ := hsrc
  have hsY : network.states Y l.sender = Y ⟨l.sender, hs⟩ := by simp [Network.states, hs]
  have hbi : PI l.sender b := (Every.ofKeepsP (hY ⟨l.sender, hs⟩).1).2.2.1 b hb (inBlock_iff.mpr hbn)
  -- The link delivers a route.
  have ht := linksOk _ (mem_links hl).1 b (fun q hq => by cases hq; exact hbn) ⟨hbi, fun _ => hbs⟩
  obtain ⟨o, ho, hpost⟩ := of_triple_ok ht
  obtain ⟨z, rfl, hznh⟩ := hpost.2 hdl
  obtain ⟨e, hexp, himp⟩ := ok_of_transfer (cu := (network.routers[l.sender]!).config)
    (cv := (network.routers[v.val]!).config) ho
  rw [getElem!_pos network.routers l.sender hs] at hexp
  rw [getElem_fin] at himp
  -- The sender sends it.
  obtain ⟨pk, hpk, _, _⟩ := (facts ⟨l.sender, hs⟩).bgp
  have hexm : e ∈ xs := exports_mem' hxs hpk ((facts v).links l hl).2.2.1 (by rw [hsY]; exact hb)
    (by rw [hsY]; exact hkeep) hexp
  -- The receiver takes it.
  have hres' : resolvedIn (Rib.ofRoutes (network.states Y v).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp only [Bool.or_eq_true]
    right
    rw [states_fin]
    exact hconn l hl
  obtain ⟨c, hcm, hck⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hexm z himp hres'
  have hcn : c.network = dst :=
    (congrArg Prod.fst hck).trans ((Reasoning.importRoute_network himp).1.trans
      ((Reasoning.exportRoute_network hexp).1.trans hbn))
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y v).main) (old := (network.states Y v).bgp) hcm
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (network.states Y v).main)
      (network.states Y v).bgp cands).2 := congrArg Prod.snd hres
  exact sel_of_best v (deliver_not_e00 hdl) hinv hmain (by rw [hbest]; exact hb') (hb'n.trans hcn)

end FatTree.Open.K12.Trial
