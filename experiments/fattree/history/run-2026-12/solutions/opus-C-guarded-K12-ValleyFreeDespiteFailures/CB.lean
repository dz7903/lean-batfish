import experiments.fattree.runs.trial.Graph

/-!
# The verification conditions of the CB-graph's roots and edges
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Theory
open LeanBatfish.Theory.IndexedCBGraph Std.WP LeanBatfish.Reasoning

set_option maxRecDepth 100000

theorem states_eq {Y : Fin network.size → RouterState} (v : Fin network.size) :
    network.states Y (rt v).index = Y v := by
  rw [(router_facts v).1]
  unfold Network.states
  simp

theorem states_eq' {Y : Fin network.size → RouterState} {i : Nat} (h : i < network.size) :
    network.states Y i = Y ⟨i, h⟩ := by
  unfold Network.states
  simp [h]

/-- **CB-root**: every router has its connected routes after an update. -/
theorem conn_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x) : Q v .conn (network.system.update v Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_eq (Y := Y) hx
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨⟨_, hmain⟩, ?_⟩
  intro c hc ha hm hnr
  exact (base_in_main hst hc ha hm hnr).2

/-- The best paths of `edge0_0` are not connected routes. -/
theorem origin_best_not_connected {X : Nat → RouterState} {input : Input} {st : RouterState}
    (h : (rt originIdx).step network.routers X input = .ok st) (hin : input = #[]) :
    ∀ b ∈ st.bgpBest, b.protocol ≠ .connected := by
  intro b hb
  obtain ⟨_, _, _, _, _, _, _, _, _, h10, _, ⟨p, hp, hagg, _⟩, _⟩ :=
    routerOk_parts (router_facts originIdx).2
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) _ _ cands).2 := congrArg Prod.snd hres
  rw [hbest] at hb
  exact cands_not_connected hc h10 hagg hin b (mem_selectBgp (Or.inr hb))

/-- **CB-root**: `edge0_0` originates the destination, from its connected route. -/
theorem origin_update (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network originIdx x) (hconn : Q originIdx .conn (Y originIdx)) :
    Q originIdx .best (network.system.update originIdx Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_eq (Y := Y) hx
  rw [hupd]
  obtain ⟨hexp, ⟨p0, hp0, hred, hind⟩, ⟨pol, hpol⟩, ⟨c0, hc0, hn0, ha0, hm0, hnr0, hb0, hpr0⟩, _⟩ :=
    origin_facts
  have hc0Y : c0 ∈ (network.states Y (rt originIdx).index).main := by
    rw [states_eq]; exact hconn.2 c0 hc0 ha0 hm0 hnr0
  have hpol' : (some redistName).bind (configAt snapshot 108).routingPolicies.find? = some pol := by
    simp [hpol]
  obtain ⟨o, ho, z, rfl, _, hzn⟩ := LeanBatfish.Smt.of_triple_ok
    (origin_originates p0 pol hpol' c0 hb0 hpr0 hn0)
  have hcfg : (rt originIdx).config = configAt snapshot 108 := config_eq originIdx
  rw [← hcfg] at ho hpol'
  obtain ⟨b, hb, hbn⟩ := best_of_originated hst hp0
    (name := p0.redistributionPolicy) (mech := .redistribute) (by simp [hexp])
    (by rw [hred]; exact hpol') hc0Y ho
  refine ⟨b, hb, hbn.trans hzn, ?_⟩
  simp only [originIdx, ↓reduceIte]
  exact origin_best_not_connected hst (quiet_eq hx) b hb

theorem edges_mem_gen (N : Network) {e : Edge N.size Idx} (he : e ∈ edgesN N) :
    ∃ v : Fin N.size, ∃ l ∈ N.routers[v].bgpLinks, ∃ h : l.sender < N.size,
      deliverB (roleOf l.sender, roleOf v.val, false) = true ∧
      e = { src := ⟨l.sender, h⟩, prem := .best, dst := v, own := [.conn], concl := .best } := by
  simp only [edgesN, List.mem_flatMap, List.mem_filterMap, Array.mem_toList_iff] at he
  obtain ⟨v, _, l, hl, he⟩ := he
  unfold edgeOf at he
  split at he
  · rename_i h
    split at he
    · rename_i hd
      exact ⟨v, l, hl, h, hd, (Option.some.inj he).symm⟩
    · cases he
  · cases he

theorem edges_mem {e : Edge network.size Idx} (he : e ∈ edges) :
    ∃ v : Fin network.size, ∃ l ∈ (rt v).bgpLinks, ∃ h : l.sender < network.size,
      deliverB (roleOf l.sender, roleOf v.val, false) = true ∧
      e = { src := ⟨l.sender, h⟩, prem := .best, dst := v, own := [.conn], concl := .best } :=
  edges_mem_gen network he

/-- A route of the destination at a router of the block fits its interface. -/
theorem best_iface {w : Fin network.size} {y : RouterState} (hinv : KeepsBlockP block (P w.val) y)
    {b : Route} (hb : b ∈ y.bgpBest) (hbn : b.network = FatTree.dst) : Iface (roleOf w.val) b :=
  (Every.ofKeepsP hinv).2.2.1 b hb (block_iff.mpr hbn)

set_option maxHeartbeats 1000000 in
/-- **CB-edge**: over a link that delivers, a router gets a best path for the destination,
active in its main RIB, from its neighbor's. -/
theorem edge_update (hvc : ∀ l ∈ T.links, T.Vc l) (v : Fin network.size) (l : BgpLink)
    (hl : l ∈ (rt v).bgpLinks) (h : l.sender < network.size)
    (hd : deliverB (roleOf l.sender, roleOf v.val, false) = true)
    (Y : Fin network.size → RouterState) (x : Input) (hx : FatTree.Quiet network v x)
    (hY : ∀ w : Fin network.size, KeepsBlockP block (P w.val) (Y w))
    (hsrc : Q ⟨l.sender, h⟩ .best (Y ⟨l.sender, h⟩)) (hown : Q v .conn (Y v)) :
    Q v .best (network.system.update v Y x) := by
  have hinv := inv_update hvc v Y x hx hY
  obtain ⟨st, hst, hupd⟩ := update_eq (Y := Y) hx
  rw [hupd] at hinv ⊢
  obtain ⟨hidx, hok⟩ := router_facts v
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨p, hp, _, hmp⟩, h13, _, h15⟩ := routerOk_parts hok
  obtain ⟨hidxu, hoku⟩ := router_facts ⟨l.sender, h⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨pu, hpu, _, _⟩, _, _, _⟩ := routerOk_parts hoku
  obtain ⟨hexp, _, _, _, hrole⟩ := origin_facts
  have hvo : roleOf v.val ≠ .origin := not_origin_of_deliver hd
  have hv108 : v.val ≠ 108 := fun he => hvo ((hrole v).mpr he)
  -- The neighbor's best path, and why it sends it.
  obtain ⟨b, hbY, hbn, hbk⟩ := hsrc
  have hbi : Iface (roleOf l.sender) b := best_iface (hY ⟨l.sender, h⟩) hbY hbn
  have hkb : b.bgp.isSome = true ∧
      ((l.session.reverse.advertiseInactive ||
        ((rt ⟨l.sender, h⟩).config.exportBgpFromBgpRib &&
          (b.bgp.map (·.receivedFrom)) == some .self) ||
        Bgp.isReflectable b pu.clientToClientReflection l.session.reverse ||
        (Rib.ofRoutes (Y ⟨l.sender, h⟩).main).isActive b) = true) := by
    by_cases huo : l.sender = 108
    · simp only [huo, ↓reduceIte] at hbk
      have hro : roleOf l.sender = .origin := (hrole ⟨l.sender, h⟩).mpr huo
      rw [hro] at hbi
      obtain ⟨_, _, _, _, hrf | ⟨_, hpc⟩⟩ := hbi
      · have hu : (⟨l.sender, h⟩ : Fin network.size) = originIdx := Fin.ext huo
        refine ⟨?_, ?_⟩
        · cases hb : b.bgp with
          | none => rw [hb] at hrf; cases hrf
          | some _ => rfl
        · rw [hu, hexp, hrf]; simp
      · exact absurd hpc hbk
    · simp only [huo, ↓reduceIte] at hbk
      have hro : roleOf l.sender ≠ .origin := fun he => huo ((hrole ⟨l.sender, h⟩).mp he)
      exact ⟨iface_bgp hro hbi, by simp [hbk]⟩
  -- The solver's condition of the link: it delivers a route.
  have hs := (spec_mem (rt_mem v) hl).1
  have ht := hvc _ hs b (by intro q hq; cases hq; exact hbn) ⟨hbi, by simp [specOf, hkb.1]⟩
  simp only [specOf, T, tableOf, xfer, hidx] at ht
  have ht' := LeanBatfish.Smt.triple_mono
    (R := fun o => ∃ z, o = some z ∧ (Iface (roleOf v.val) z ∧
      z.nextHop = .ip l.session.remoteIp ∧ z.protocol = .bgp)) ht (by
      intro o ho
      cases o with
      | none => exact absurd (deliver_of hd) ho
      | some z => exact ⟨z, rfl, ho⟩)
  obtain ⟨e, hexpR, z, himp, _, hznh, _⟩ := LeanBatfish.Smt.through_of_triple ht'
  rw [← config_eq ⟨l.sender, h⟩] at hexpR
  rw [← config_eq v] at himp
  have hzn : z.network = FatTree.dst :=
    ((importRoute_network himp).1.trans (exportRoute_network hexpR).1).trans hbn
  -- The router selects a best path for the destination.
  obtain ⟨b', hb', hb'n⟩ := best_of_received hst hp hl (k := rt ⟨l.sender, h⟩)
    (Array.getElem?_eq_some_iff.mpr ⟨h, rfl⟩) (q := FatTree.dst) (by
      intro xs hxs
      rw [states_eq' h] at hxs
      refine ⟨e, exports_mem' hxs hpu (h13 l hl).1 hbY hkb.2 hexpR, z, himp, ?_, hzn⟩
      unfold resolvedIn
      rw [hznh]
      simp only [Bool.or_eq_true, beq_iff_eq]
      right
      rw [states_eq v]
      obtain ⟨⟨rs, hrs⟩, hbase⟩ := hown
      have hcf := (h13 l hl).2.2.2
      unfold connectedFor at hcf
      simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcf
      obtain ⟨c, hc, ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, hcn⟩⟩ := hcf
      have hcm := hbase c hc ha hm hnr
      rw [hrs] at hcm ⊢
      exact resolvable_mainRib hcm hnf (by decide) hcn)
  -- It is active in its main RIB.
  have hk := states_keeps_gen network hY
  obtain ⟨y, hy, hyn, hya⟩ := active_of_best hst (blockRouter hvc v) (h15 (hidx ▸ hvo)) (hk _)
    (fun _ _ => hk _) (fun _ _ => hk _) (fun q hq => by rw [hp] at hq; cases hq; exact hmp) hb'
    (block_iff.mpr hb'n) (iface_nonRouting hvo (best_iface hinv hb' hb'n))
  refine ⟨y, hy, hyn.trans hb'n, ?_⟩
  simp only [hv108, ↓reduceIte]
  exact hya

end FatTree.Guarded.K12.Trial
