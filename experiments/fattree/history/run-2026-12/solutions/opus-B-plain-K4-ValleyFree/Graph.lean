import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph of the fat tree with 4 pods, policy `plain`

* Invariant: the routes for the destination are among `U1 v`, and every route is usable for
  forwarding.
* `Q v conn`: the addresses of `v`'s BGP neighbors resolve in its main RIB (and at `edge0_0`
  its connected route for the destination is in it). A CB-root at every router.
* `Q v dst`: `v` selects a best path for the destination; each is among `B v` (shortest
  paths) and kept for export; its main-RIB routes for the destination are among `G v`. A
  CB-root at `edge0_0` and a CB-edge over each link from a router one hop closer to `edge0_0`.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
open LeanBatfish.Reasoning

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

def Inv (v : Fin network.size) (X : RouterState) : Prop :=
  KeepsBlock blk (U1 v.val) X ∧ AllFwd X

def Qconn (v : Nat) (X : RouterState) : Prop :=
  (∀ nh ∈ NH v, Bgp.resolvable (Rib.ofRoutes X.main) nh = true) ∧
  (v = 12 → ∃ y ∈ X.main, y.network = FatTree.dst ∧ y.nonRouting = false)

def Qdst (v : Nat) (X : RouterState) : Prop :=
  (∃ r ∈ X.bgpBest, r.network = FatTree.dst) ∧
  (∀ r ∈ X.bgpBest, r.network = FatTree.dst → r ∈ B v ∧
    ((v = 12 ∧ r.bgp.map (·.receivedFrom) = some .self) ∨
      (Rib.ofRoutes X.main).isActive r = true)) ∧
  (∀ r ∈ X.main, r.network = FatTree.dst → r ∈ G v)

def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn => Qconn v.val
  | .dst => Qdst v.val

/-! ## Facts about the network -/

theorem get?_eq (v : Fin network.size) : network.routers[v.val]? = some network.routers[v] := by
  simp

theorem index_eq (v : Fin network.size) : network.routers[v].index = v.val := by
  have h := indexCheck_ok
  simp only [indexCheck, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have := h v.val v.isLt
  rw [get?_eq] at this
  simpa using this

theorem states_eq (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

theorem states_keeps {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blk (U1 k) (network.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).1
  · exact keepsBlock_empty

theorem states_fwd {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).2
  · intro y hy; simp [RouterState.routes] at hy

theorem blockRouter (v : Fin network.size) :
    network.blockRouterCheck blk U1 menu0 network.routers[v] = true := by
  have h := blockCheck_ok
  simp only [blockCheck, Array.all_eq_true'] at h
  exact h _ (Array.getElem_mem _)

theorem bgpRouter (v : Fin network.size) :
    network.routers[v].announcements = #[] ∧ ∃ p, network.routers[v].bgp = some p ∧
      p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false := by
  have h := bgpCheck_ok
  simp only [bgpCheck, Array.all_eq_true'] at h
  have h := h _ (Array.getElem_mem v.isLt)
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  revert h2
  split
  · rename_i p hp
    intro h2
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at h2
    exact ⟨p, hp, h2.1, h2.2⟩
  · intro h2; cases h2

/-- An update: it succeeds and keeps the invariant. -/
theorem update_spec (v : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) :
    ∃ st, network.routers[v].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y #[] = st ∧ Inv v st := by
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok v Y #[] (by simp)
  refine ⟨st, hst, hupd, ?_, ?_⟩
  · have := step_block (menu := menu0) hst (blockRouter v)
      (by rw [index_eq]; exact states_keeps hY _) (by simp)
      (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
    rwa [index_eq] at this
  · have hf := fwdCheck_ok
    simp only [fwdCheck, Array.all_eq_true'] at hf
    exact step_fwd hst (hf _ (Array.getElem_mem v.isLt)) (states_fwd hY) (by simp)

/-! ## Facts about `edge0_0` -/

def v12 : Fin network.size := ⟨12, by rw [size_eq]; decide⟩

theorem U1_12 : U1 12 = #[c0, R0] := by
  have h := originU_ok
  simpa [originU] using h

theorem origin_routes : c0.network = FatTree.dst ∧ c0.nonRouting = false ∧
    c0.isBgpRoute = false ∧ R0.network = FatTree.dst ∧ R0.isBgpRoute = true ∧
    R0.nonRouting = true ∧ R0.bgp.map (·.receivedFrom) = some .self ∧
    sourceKey R0 ≠ sourceKey c0 := by
  have h := originRoutes_ok
  simp only [originRoutes, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', bne_iff_ne,
    ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem origin_sets : B 12 = #[R0] ∧ G 12 = U1 12 := by
  have h := originSets_ok
  simpa [originSets] using h

theorem origin_router : network.routers[v12].config.exportBgpFromBgpRib = true ∧
    c0 ∈ network.routers[v12].base := by
  have h := originRouter_ok
  simp only [originRouter, Bool.and_eq_true, beq_iff_eq] at h
  rw [show (12 : Nat) = v12.val from rfl, get?_eq] at h
  simpa using h

theorem mem_U1_12 {y : Route} (hy : y ∈ U1 12) : y = c0 ∨ y = R0 := by
  rw [U1_12] at hy
  simpa using hy

/-! ## The CB-root `conn` -/

theorem root_conn (v : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) : Qconn v.val (network.system.update v Y #[]) := by
  obtain ⟨st, hst, hupd, hinv⟩ := update_spec v Y hY
  rw [hupd]
  obtain ⟨ospfRes, isisRes, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hfwd := hinv.2.tables.1
  have hbase : ∀ b ∈ network.routers[v].base, b ∈ network.routers[v].base ++ stat ++ gens ++
      ospfRes.2.2.2.2 ++ isisRes.2.2 ++ Array.filter (fun x => !x.nonRouting)
        (match network.routers[v].bgp with
          | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest
          | none => #[]) :=
    fun b hb => Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hb))))
  refine ⟨fun nh hnh => ?_, fun h12 => ?_⟩
  · have h := nhCheck_ok
    simp only [nhCheck, List.all_eq_true, List.mem_range] at h
    have h := h v.val v.isLt nh hnh
    rw [get?_eq] at h
    simp only [Option.map_some, Option.getD_some, Array.any_eq_true', Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨b, hb, hbnr, hbnet⟩ := h
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := b.network) ⟨b, hbase b hb, rfl, hbnr⟩
    have hyf : y.nonForwarding = false := hfwd y (hmain ▸ hy)
    rw [hmain]
    exact resolvable_mainRib hy hyf (by decide) (hyn.trans hbnet)
  · have hv : v = v12 := Fin.ext h12
    subst hv
    obtain ⟨hc0n, hc0nr, _⟩ := origin_routes
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := c0.network)
      ⟨c0, hbase c0 origin_router.2, rfl, hc0nr⟩
    rw [hmain]
    exact ⟨y, hy, hyn.trans hc0n, mainRib_nonRouting hy⟩

/-! ## The CB-root `dst` at `edge0_0` -/

theorem inBlock_iff (y : Route) : InBlock blk y ↔ y.network = FatTree.dst := by
  simp [InBlock, blk]

theorem bgpBlock (v : Fin network.size) :
    bgpBlockB network blk U1 menu0 network.routers[v] = true := by
  have h := blockRouter v
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at h
  exact h.2

/-- What the update of router `v` selects: among candidates that fit `U1 v`. -/
theorem update_cands (v : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) #[] = .ok st) :
    ∃ p, network.routers[v].bgp = some p ∧ p.aggregates = #[] ∧
      (Bgp.ribSettings p).multipath = false ∧ ∃ cands,
      network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) #[] = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 ∧
      Every (Fits blk (U1 v.val)) cands := by
  obtain ⟨_, p, hp, hagg, hmp⟩ := bgpRouter v
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  rw [index_eq, states_eq] at hbgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨p, hp, hagg, hmp, cands, hcands, congrArg Prod.snd hsel, ?_⟩
  have := bgpCandidates_block (menu := menu0) hp hcands (bgpBlock v)
    (by rw [index_eq]; exact (hY v).1) (by simp) (fun l _ => states_keeps hY _)
  rwa [index_eq] at this

theorem root_dst (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w))
    (hown : Qconn 12 (Y v12)) : Qdst 12 (network.system.update v12 Y #[]) := by
  obtain ⟨st, hst, hupd, hinv⟩ := update_spec v12 Y hY
  rw [hupd]
  obtain ⟨p, hp, _, _, cands, hcands, hbest, hfit⟩ := update_cands v12 Y hY hst
  obtain ⟨hc0n, hc0nr, hc0b, hR0n, hR0b, hR0nr, hR0self, hsk⟩ := origin_routes
  -- `c0` is in the old main RIB.
  have hc0main : c0 ∈ (Y v12).main := by
    obtain ⟨y, hy, hyn, hynr⟩ := hown.2 rfl
    rcases mem_U1_12 ((Every.ofKeeps (hY v12).1).1 y hy ((inBlock_iff y).mpr hyn)) with rfl | rfl
    · exact hy
    · rw [hR0nr] at hynr; cases hynr
  -- So `R0` is a candidate.
  have hred := originRedistCheck_ok
  simp only [originRedistCheck] at hred
  rw [show (12 : Nat) = v12.val from rfl, get?_eq] at hred
  dsimp only at hred
  rw [hp] at hred
  dsimp only at hred
  simp only [originRedist, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hred
  obtain ⟨⟨hall, hany⟩, hrest⟩ := hred
  obtain ⟨⟨name, mech⟩, hnm, hsome⟩ := hany
  simp only [] at hsome
  split at hsome
  case h_2 => cases hsome
  rename_i pol hpol
  split at hsome
  case h_2 => cases hsome
  rename_i y0 hy0
  obtain ⟨⟨⟨hloc1, hloc2⟩, hpc1⟩, hpc2⟩ := hrest
  obtain ⟨y2, hy2, y1, hk21, hy1n, nm, hnm', pol', hpol', x', hx', hy1⟩ :=
    bgpCandidates_originated hcands hnm hpol hc0main hy0
  have hy0n : y0.network = FatTree.dst := (redistribute_network hy0).trans hc0n
  have hy1R0 : y1 = R0 := by
    have hx'n : x'.network = FatTree.dst := by
      rw [← redistribute_network hy1, hy1n, hy0n]
    rcases mem_U1_12 ((Every.ofKeeps (hY v12).1).1 x' hx' ((inBlock_iff _).mpr hx'n)) with rfl | rfl
    · have := hall nm hnm'
      rw [hpol'] at this
      dsimp only at this
      rw [hy1] at this
      simpa using this
    · rw [redistribute_bgpRoute hR0b] at hy1; cases hy1
  subst hy1R0
  have hR0c : R0 ∈ cands := by
    have hy2n : y2.network = FatTree.dst := (congrArg Prod.fst hk21).trans hR0n
    rcases mem_U1_12 (hfit y2 hy2 ((inBlock_iff _).mpr hy2n)) with rfl | rfl
    · exact absurd hk21.symm hsk
    · exact hy2
  have hlocA : ¬ ((Bgp.ribSettings p).localOriginationTieBreaker != .noPreference &&
      (c0.bgp.getD {}).originMechanism != (R0.bgp.getD {}).originMechanism &&
      (c0.bgp.getD {}).isTrackableLocal && (R0.bgp.getD {}).isTrackableLocal) = true := by
    intro h; rw [h] at hloc1; cases hloc1
  have hlocB : ¬ ((Bgp.ribSettings p).localOriginationTieBreaker != .noPreference &&
      (R0.bgp.getD {}).originMechanism != (c0.bgp.getD {}).originMechanism &&
      (R0.bgp.getD {}).isTrackableLocal && (c0.bgp.getD {}).isTrackableLocal) = true := by
    intro h; rw [h] at hloc2; cases hloc2
  have hpc1 := of_decide_eq_true hpc1
  have hpc2 := of_decide_eq_true hpc2
  have hdom : ∀ x ∈ st.bgpBest, x.network = FatTree.dst → x = R0 := by
    rw [hbest]
    refine selectBgp_dominant (S := (· = R0)) ⟨R0, hR0c, hR0n, rfl⟩ ?_
    intro c hc hcn hcS s _ _ hsS igp arr
    subst hsS
    rcases mem_U1_12 (hfit c hc ((inBlock_iff _).mpr hcn)) with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [Bgp.comparePreference_eq_prefCmp _ _ _ _ _ hlocA (by omega)]; exact hpc1
      · rw [Bgp.comparePreference_eq_prefCmp _ _ _ _ _ hlocB (by omega)]; exact hpc2
    · exact absurd rfl hcS
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y v12).main) (old := (Y v12).bgp) hR0c
    rw [hbest]
    exact ⟨b, hb, hbn.trans hR0n⟩
  · intro r hr hrn
    have := hdom r hr hrn
    subst this
    rw [origin_sets.1]
    exact ⟨by simp, Or.inl ⟨rfl, hR0self⟩⟩
  · intro r hr hrn
    rw [origin_sets.2]
    exact (Every.ofKeeps hinv.1).1 r hr ((inBlock_iff _).mpr hrn)

/-! ## The CB-edges -/

theorem crossCheck_spec {v : Nat} {cv : Configuration} {l : BgpLink} {k : Router}
    (h : crossCheck v cv l k = true) {r : Route} (hr : r ∈ B l.sender) :
    ∃ e z, Bgp.exportRoute k.config l.session.reverse r = .ok (some e) ∧
      Bgp.importRoute cv l.session e = .ok (some z) ∧ z ∈ G v ∧ z.network = FatTree.dst ∧
      z.bgp.map (·.receivedFrom) = some (.ip l.session.remoteIp) ∧
      ∃ nh, z.nextHop = .ip nh ∧ nh ∈ NH v := by
  unfold crossCheck at h
  rw [Array.all_eq_true'] at h
  have h := h r hr
  split at h
  case h_2 => cases h
  rename_i e he
  split at h
  case h_2 => cases h
  rename_i z hz
  simp only [Bool.and_eq_true, beq_iff_eq, Array.contains_iff_mem] at h
  obtain ⟨⟨⟨hzG, hzn⟩, hzrf⟩, hnh⟩ := h
  refine ⟨e, z, he, hz, hzG, hzn, hzrf, ?_⟩
  split at hnh
  · rename_i nh hznh
    exact ⟨nh, hznh, by simpa using hnh⟩
  · cases hnh

/-- The facts `edgeLinksCheck` gives about router `v`. -/
theorem edgeLinks_spec (v : Fin network.size) (hv : v.val ≠ 12) :
    routerCheck v.val = true ∧ B v.val = G v.val ∧
      network.routers[v].base.all (outsideB blk ·.network) = true ∧
      ∀ l ∈ network.routers[v].bgpLinks, dist l.sender + 1 = dist v.val → edgeCheck v.val l = true := by
  have h := edgeLinksCheck_ok
  simp only [edgeLinksCheck, List.all_eq_true, List.mem_range] at h
  have h := h v.val v.isLt
  rw [get?_eq] at h
  simp only [Bool.or_eq_true, beq_iff_eq, hv, false_or, Bool.and_eq_true, Option.map_some,
    Option.getD_some, Array.all_eq_true', bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hrc, hBG⟩, hbase⟩, hlinks⟩ := h
  refine ⟨hrc, hBG, Array.all_eq_true'.mpr hbase, fun l hl hd => ?_⟩
  rcases hlinks l hl with h | h
  · exact absurd hd h
  · exact h

theorem B_sub_G (u : Fin network.size) {r : Route} (hr : r ∈ B u.val) : r ∈ G u.val := by
  by_cases hu : u.val = 12
  · rw [hu, origin_sets.1] at hr
    rw [hu, origin_sets.2, U1_12]
    simp at hr; subst hr; simp
  · rw [← (edgeLinks_spec u hu).2.1]; exact hr

theorem routerCheck_spec {v : Nat} (h : routerCheck v = true) :
    (∀ x ∈ U1 v, x.isBgpRoute = true ∧ (x.bgp.getD {}).isTrackableLocal = false) ∧
    (∀ s ∈ G v, s.nonRouting = false ∧ s.network = FatTree.dst) ∧
    (∀ c ∈ U1 v, c ∈ G v ∨ ∀ s ∈ G v, Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0) := by
  simp only [routerCheck, Bool.and_eq_true, Array.all_eq_true', Bool.not_eq_true',
    beq_iff_eq, Bool.or_eq_true, Array.contains_iff_mem, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem edgeCheck_spec (v u : Fin network.size) {l : BgpLink} (hu : l.sender = u.val)
    (h : edgeCheck v.val l = true) :
    crossCheck v.val network.routers[v].config l network.routers[u] = true ∧
    ∀ l' ∈ network.routers[v].bgpLinks, ∃ k', network.routers[l'.sender]? = some k' ∧
      l'.session.reverse.additionalPaths = false ∧
      (∀ g ∈ l'.session.reverse.localEnd.peer.generatedRoutes, outsideB blk g.network = true) ∧
      (l'.sender = l.sender → inU blk (G l.sender)
        (sendFitsB blk (G v.val) k' l'.session.reverse network.routers[v].config l'.session) = true) ∧
      (l'.sender ≠ l.sender → inU blk (U1 l'.sender)
        (sendFitsB blk (Uoth v.val l) k' l'.session.reverse network.routers[v].config l'.session) = true) := by
  unfold edgeCheck at h
  rw [get?_eq, hu, get?_eq] at h
  dsimp only at h
  simp only [Bool.and_eq_true, Array.all_eq_true'] at h
  obtain ⟨hcross, hl⟩ := h
  refine ⟨hcross, fun l' hl' => ?_⟩
  have h := hl l' hl'
  split at h
  · rename_i k' hk'
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at h
    obtain ⟨⟨hadd, hgen⟩, hif⟩ := h
    refine ⟨k', hk', hadd, hgen, fun hs => ?_, fun hs => ?_⟩
    · rw [← hu] at *; simpa [hs] using hif
    · rw [← hu] at *; simpa [hs] using hif
  · cases h

theorem edge_dst (v : Fin network.size) (hv : v.val ≠ 12) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (hd : dist l.sender + 1 = dist v.val)
    (u : Fin network.size) (hu : l.sender = u.val)
    (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w))
    (hsrc : Qdst u.val (Y u)) (hown : Qconn v.val (Y v)) :
    Qdst v.val (network.system.update v Y #[]) := by
  obtain ⟨hrc, hBG, hbase, hlinks⟩ := edgeLinks_spec v hv
  obtain ⟨hU1bgp, hGnr, hdomc⟩ := routerCheck_spec hrc
  obtain ⟨hcross, hlink⟩ := edgeCheck_spec v u hu (hlinks l hl hd)
  obtain ⟨⟨ru, hru, hrun⟩, hall_u, hmain_u⟩ := hsrc
  obtain ⟨hruB, hkeep⟩ := hall_u ru hru hrun
  rw [← hu] at hruB
  obtain ⟨e, z, he, hz, hzG, hzn, hzrf, nh, hznh, hnh⟩ := crossCheck_spec hcross hruB
  obtain ⟨st, hst, hupd, hinv⟩ := update_spec v Y hY
  rw [hupd]
  obtain ⟨p, hp, hagg, hmp, cands, hcands, hbest, hfit⟩ := update_cands v Y hY hst
  have hk : network.routers[l.sender]? = some network.routers[u] := by rw [hu]; exact get?_eq u
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  rw [hu, states_eq] at hxs
  obtain ⟨_, pk, hpk, _, _⟩ := bgpRouter u
  obtain ⟨k', hk', hap, _, _, _⟩ := hlink l hl
  rw [hk] at hk'
  cases hk'
  have hkeep' : (network.routers[u].config.exportBgpFromBgpRib = true ∧
      ru.bgp.map (·.receivedFrom) = some .self) ∨
      (Rib.ofRoutes (Y u).main).isActive ru = true := by
    rcases hkeep with ⟨h12, hself⟩ | hact
    · have : u = v12 := Fin.ext h12
      subst this
      exact Or.inl ⟨origin_router.1, hself⟩
    · exact Or.inr hact
  have he_mem := exports_mem' hxs hpk hap hru hkeep' he
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp [hown.1 nh hnh]
  rw [← states_eq Y u, ← hu] at hxs
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e he_mem z hz hres
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hzn]
  have hyrf : y.bgp.map (·.receivedFrom) = z.bgp.map (·.receivedFrom) := by
    have := congrArg (fun k => k.2.1) hyk
    simpa [sourceKey] using this
  have hyG : y ∈ G v.val := by
    rcases bgpCandidates_from hcands hy with
      ⟨pol, mech, x0, hx0, hred⟩ | ⟨a, ha, _⟩ | ⟨l', hl', k', hk', xs', hxs', x', hx', hy'⟩ |
        ⟨a, ha, _⟩ | ⟨ys, hys, hyys⟩
    · have hx0n : x0.network = FatTree.dst := (redistribute_network hred).symm.trans hyn
      have hx0U := (Every.ofKeeps (hY v).1).1 x0 hx0 ((inBlock_iff _).mpr hx0n)
      rw [redistribute_bgpRoute (hU1bgp x0 hx0U).1] at hred
      cases hred
    · rw [(bgpRouter v).1] at ha; simp at ha
    · obtain ⟨k'', hk'', hadd', hgen', hsame, hother⟩ := hlink l' hl'
      rw [hk''] at hk'
      cases hk'
      by_cases hs : l'.sender = l.sender
      · have hbestG : Every (Fits blk (G l.sender)) (network.states Y l'.sender).bgpBest := by
          rw [hs, hu, states_eq]
          intro r hr hin
          exact B_sub_G u ((hall_u r hr ((inBlock_iff r).mp hin)).1)
        have hmainG : Every (Fits blk (G l.sender)) (network.states Y l'.sender).main := by
          rw [hs, hu, states_eq]
          intro r hr hin
          exact hmain_u r hr ((inBlock_iff r).mp hin)
        exact received_fits' hxs' hbestG hmainG hadd' hgen' (hsame hs) hx' hy'
          ((inBlock_iff y).mpr hyn)
      · have hfo := received_fits hxs' (states_keeps hY _) hadd' hgen' (hother hs) hx' hy'
          ((inBlock_iff y).mpr hyn)
        simp only [Uoth, Array.mem_filter, bne_iff_ne, ne_eq] at hfo
        exact absurd (hyrf.trans hzrf) hfo.2
    · simp at ha
    · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hyys
      rw [hagg] at ha; simp at ha
  -- The shortest routes win.
  have hdom : ∀ x ∈ st.bgpBest, x.network = FatTree.dst → x ∈ G v.val := by
    rw [hbest]
    refine selectBgp_dominant (S := (· ∈ G v.val)) ⟨y, hy, hyn, hyG⟩ ?_
    intro c hc hcn hcS s hs hsn hsS igp arr
    have hcU := hfit c hc ((inBlock_iff _).mpr hcn)
    have hsU := hfit s hs ((inBlock_iff _).mpr hsn)
    rcases hdomc c hcU with h | h
    · exact absurd h hcS
    · obtain ⟨h1, h2⟩ := h s hsS
      exact Bgp.beats_of_prefCmp _ (hU1bgp s hsU).2 (hU1bgp c hcU).2 h1 h2 igp arr
  -- The main RIB.
  obtain ⟨others, hothers, hmain'⟩ := step_main_block (menu := menu0) hst (blockRouter v) hbase
    (by rw [index_eq]; exact states_keeps hY _) (fun l _ => states_keeps hY _)
    (fun l _ => states_keeps hY _)
  rw [hp] at hmain'
  dsimp only at hmain'
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmp]
  rw [hexp] at hmain'
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
    rw [hbest]
    exact ⟨b, hb, hbn.trans hyn⟩
  · intro r hr hrn
    have hrG := hdom r hr hrn
    refine ⟨hBG ▸ hrG, Or.inr ?_⟩
    have hrnr := (hGnr r hrG).1
    rw [hmain']
    apply isActive_mainRib
    refine mem_mainRib_of_only (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hr, by simp [hrnr]⟩))
      hrnr ?_
    intro y' hy' hy'n _
    rcases Array.mem_append.mp hy' with hy' | hy'
    · exact absurd ((inBlock_iff y').mpr (hy'n.trans hrn)) (hothers y' hy')
    · have hy'b := (Array.mem_filter.mp hy').1
      rw [hbest] at hy'b hr
      exact bgpBest_unique hy'b hr hy'n
  · intro r hr hrn
    rw [hmain'] at hr
    refine Every.mainRib (P := fun y => y.network = FatTree.dst → y ∈ G v.val) ?_ r hr hrn
    rw [Every.append]
    refine ⟨fun y hy hyn => absurd ((inBlock_iff y).mpr hyn) (hothers y hy), ?_⟩
    exact Every.filter fun y hy hyn => hdom y hy hyn

end FatTree.Plain.K4.Sol
