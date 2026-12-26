import experiments.fattree.runs.trial.Inv

/-!
# One update: the invariant, no failure, and the converged predicates

The verification conditions of the CB-graph, each about one router's update: it keeps the
invariant (`inv_update`), it succeeds (`update_ok`), it makes the next hops resolve
(`conn_update`), a core selects a route for `p` (`core_update`), and a router that hears a
route for `p` from a neighbor over a delivering link selects one (`edge_gen`).
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

/-- The invariant of router `v`. -/
abbrev InvP (p : Prefix) (S : List Nat) (v : Fin network.size) (X : RouterState) : Prop :=
  KeepsBlockP (blk p) (Pi S v.val) X

/-- The next hops router `v` learns routes with. -/
def nhs (v : Nat) : List Ip :=
  ((network.routers[v]!.bgpLinks.map (·.session.remoteIp)) ++
    network.routers[v]!.externalPeers.map (·.1)).toList

/-- Converged: the next hops resolve in the main RIB. -/
def Qc (v : Nat) (X : RouterState) : Prop :=
  ∀ nh ∈ nhs v, Bgp.resolvable (Rib.ofRoutes X.main) nh = true

/-- Converged: a best route for `p`, active in the main RIB. -/
def Qb (p : Prefix) (X : RouterState) : Prop :=
  ∃ r ∈ X.bgpBest, r.network = p ∧ (Rib.ofRoutes X.main).isActive r = true

theorem states_val (Y : network.system.States) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  unfold Network.states; exact dif_pos v.isLt

theorem update_eq (v : Fin network.size) (Y : network.system.States) (x : Input) :
    network.system.update v Y x = network.routers[v].update network.routers (network.states Y) x := rfl

theorem index_eq (v : Fin network.size) : network.routers[v].index = v.val := by
  have := f_idx v; simpa using this

theorem base_outside {p : Prefix} (hp : External p) (v : Fin network.size) :
    network.routers[v].base.all (outsideB (blk p) ·.network) = true := by
  have hb := f_base v
  rw [Array.all_eq_true'] at hb ⊢
  intro y hy
  obtain ⟨q, hq, hc⟩ := List.any_eq_true.mp (hb y hy)
  simp only [outsideB, blk, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
  intro hyp
  rw [hyp, hp q hq] at hc
  cases hc

theorem menu_of {p : Prefix} {S : List Nat} {v : Fin network.size} {x : Input}
    (hadm : Announced network p S [] v x) :
    ∀ a ∈ x, InBlock (blk p) a.2 → Menu p S v.val a.1 a.2 := by
  intro a ha hin
  have hnet : a.2.network = p := by simpa [InBlock, blk] using hin
  obtain ⟨net, asPath, comms, med, origin, he⟩ := hadm.1 a ha
  refine ⟨⟨asPath, comms, med, origin, ?_⟩, hadm.2.1 a ha hnet⟩
  rw [he] at hnet ⊢
  have : net = p := hnet
  rw [this]

theorem keeps_of_step {p : Prefix} {S : List Nat} (hp : External p) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8)
    (hne : S ≠ []) {v : Fin network.size} {Y : network.system.States} {x : Input}
    (hadm : Announced network p S [] v x) (hY : ∀ w, InvP p S w (Y w)) {st : RouterState}
    (h : network.routers[v].step network.routers (network.states Y) x = .ok st) :
    InvP p S v st := by
  have hidx := index_eq v
  have hc := blockRouter hp hS hne v
  have := step_blockP h hc (by rw [hidx, states_val]; exact hY v)
    (by rw [hidx]; exact menu_of hadm)
    (by intro l hl; have := f_ospfLinks v; simp [Array.isEmpty_iff] at this; simp [this] at hl)
    (by intro l hl; have := f_isisLinks v; simp [Array.isEmpty_iff] at this; simp [this] at hl)
    (by
      intro l hl
      have hlt := sender_lt hl
      have : network.states Y l.sender = Y ⟨l.sender, hlt⟩ := states_val Y ⟨l.sender, hlt⟩
      rw [this]
      exact hY _)
  rw [hidx] at this
  exact this

theorem inv_update {p : Prefix} {S : List Nat} (hp : External p) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8)
    (hne : S ≠ []) (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hadm : Announced network p S [] v x) (hY : ∀ w, InvP p S w (Y w)) :
    InvP p S v (network.system.update v Y x) := by
  rw [update_eq]
  unfold Router.update
  split
  · rename_i st h
    exact keeps_of_step hp hS hne hadm hY h
  · rw [index_eq, states_val]
    exact hY v

/-! ## Updates succeed -/

/-- What a peer outside the network announces. -/
def Ext (ip : Ip) (x : Route) : Prop :=
  ∃ q asPath comms med origin, x = FatTree.announcement ip q asPath comms med origin

theorem ext_ok (v : Fin network.size) :
    ∀ e ∈ network.routers[v].externalPeers, ∀ x, Ext e.1 x →
      Policy.Ok (Bgp.importRoute network.routers[v].config e.2 x) := by
  intro e he x hx
  obtain ⟨q, asPath, comms, med, origin, rfl⟩ := hx
  have hext := f_ext v
  simp only [Fin.getElem_fin] at hext he ⊢
  split at hext
  · rename_i hcore
    have hc := cfg_eq v
    simp only [Fin.getElem_fin] at hc
    rw [hc]
    have hk : v.val = 8 ∨ v.val = 9 ∨ v.val = 10 ∨ v.val = 11 := by omega
    have hmem : e = (network.routers[v.val]!).externalPeers[0]! := by
      rw [routers_get]; simp only [Fin.getElem_fin]; exact mem_single hext he
    obtain ⟨ip, s⟩ := e
    have hs : s = wan v.val := by unfold wan; rw [← hmem]
    simp only at hs ⊢
    subst hs
    rcases hk with hk | hk | hk | hk <;> rw [hk]
    · have t := wan_ok_8 (wan 8) (by native_decide) (by native_decide) (by native_decide) q asPath
        comms med origin ip
      obtain ⟨o, ho, _⟩ := of_triple_ok t
      exact ⟨o, ho⟩
    · have t := wan_ok_9 (wan 9) (by native_decide) (by native_decide) (by native_decide) q asPath
        comms med origin ip
      obtain ⟨o, ho, _⟩ := of_triple_ok t
      exact ⟨o, ho⟩
    · have t := wan_ok_10 (wan 10) (by native_decide) (by native_decide) (by native_decide) q asPath
        comms med origin ip
      obtain ⟨o, ho, _⟩ := of_triple_ok t
      exact ⟨o, ho⟩
    · have t := wan_ok_11 (wan 11) (by native_decide) (by native_decide) (by native_decide) q asPath
        comms med origin ip
      obtain ⟨o, ho, _⟩ := of_triple_ok t
      exact ⟨o, ho⟩
  · rw [Array.size_eq_zero_iff] at hext
    rw [hext] at he
    simp at he

theorem update_ok {p : Prefix} {S : List Nat} (v : Fin network.size) (Y : network.system.States)
    (x : Input) (hadm : Announced network p S [] v x) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st := by
  have hok := step_ok2 (routerOk2_of (Ext := Ext) (routerOk2_ok v) (ext_ok v)) (network.states Y)
    (input := x) (fun a ha => hadm.1 a ha)
  obtain ⟨st, hst⟩ := hok
  refine ⟨st, hst, ?_⟩
  rw [update_eq]
  unfold Router.update
  rw [hst]

/-! ## Next hops resolve -/

theorem mem_mainRib_min {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem conn_update {p : Prefix} {S : List Nat} (v : Fin network.size) (Y : network.system.States)
    (x : Input) (hadm : Announced network p S [] v x) : Qc v.val (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok v Y x hadm
  rw [heq]
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro nh hnh
  have hc := f_conn v
  simp only [Fin.getElem_fin, Array.all_eq_true'] at hc
  have hnh' : nh ∈ (network.routers[v.val].bgpLinks.map (·.session.remoteIp)) ++
      network.routers[v.val].externalPeers.map (·.1) := by
    have := hnh; unfold nhs at this; rw [routers_get] at this; simpa using this
  obtain ⟨c, hcb, hcc⟩ := Array.any_eq_true'.mp (hc nh hnh')
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcc
  obtain ⟨⟨⟨⟨hnet, hnf⟩, hnr⟩, ha⟩, hm⟩ := hcc
  rw [hmain]
  refine resolvable_mainRib (r := c) (mem_mainRib_min ?_ hnr ha hm) hnf (by decide) hnet
  simp only [Fin.getElem_fin]
  simp [hcb]

/-! ## Selecting a route for `p` -/

theorem best_of_cands {p : Prefix} {S : List Nat} (hp : External p) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8)
    (hne : S ≠ []) {v : Fin network.size} {Y : network.system.States} {x : Input}
    (hadm : Announced network p S [] v x) (hY : ∀ w, InvP p S w (Y w)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st)
    (H : ∀ proc cands, network.routers[v].bgp = some proc →
      network.routers[v].bgpCandidates network.routers proc (network.states Y)
        (network.states Y network.routers[v].index)
        (Rib.ofRoutes (network.states Y network.routers[v].index).main) x = .ok cands →
      ∃ y ∈ cands, y.network = p) : Qb p st := by
  have hfb := f_bgp v
  simp only [Fin.getElem_fin] at hfb
  obtain ⟨proc, hproc⟩ : ∃ proc, network.routers[v.val].bgp = some proc := by
    revert hfb; cases network.routers[v.val].bgp <;> simp
  rw [hproc] at hfb
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfb
  obtain ⟨_, _, stat, gens, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hproc hbgp
  obtain ⟨y, hy, hyp⟩ := H proc cands hproc hc
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings proc)
    (main := Rib.ofRoutes (network.states Y network.routers[v].index).main)
    (old := (network.states Y network.routers[v].index).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings proc)
      (Rib.ofRoutes (network.states Y network.routers[v].index).main)
      (network.states Y network.routers[v].index).bgp cands).2 := by rw [← hsel]
  rw [← hbest] at hb
  have hinv := keeps_of_step hp hS hne hadm hY hst
  have hbP : Pi S v.val b := (Every.ofKeepsP hinv).2.2.1 b hb (by simp [InBlock, blk, hbn, hyp])
  have hbnr := (tier_bgp hbP).2
  obtain ⟨others, hout, hmain⟩ := step_main_blockP hst (blockRouter hp hS hne v) (base_outside hp v)
    (by rw [index_eq, states_val]; exact hY v)
    (by intro l hl; have := f_ospfLinks v; simp [Array.isEmpty_iff] at this; simp [this] at hl)
    (by intro l hl; have := f_isisLinks v; simp [Array.isEmpty_iff] at this; simp [this] at hl)
  have hexp : (match network.routers[v].bgp with
      | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest
      | none => #[]) = st.bgpBest := by
    simp only [Fin.getElem_fin, hproc, exposed, hfb.2, Bool.not_false, ↓reduceIte]
  simp only [Fin.getElem_fin, hproc, exposed, hfb.2, Bool.not_false, ↓reduceIte] at hmain
  obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    (p := p) ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩),
      by rw [hbn, hyp], hbnr⟩
  have hy'off := mem_mainRib hy'
  rcases Array.mem_append.mp hy'off with ho | hf
  · exact absurd (by simp [InBlock, blk, hy'n]) (hout y' ho)
  · refine ⟨y', (Array.mem_filter.mp hf).1, hy'n, ?_⟩
    rw [hmain]
    exact isActive_mainRib hy'

theorem core_update {p : Prefix} {S : List Nat} (hp : External p) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8)
    (hne : S ≠ []) (v : Fin network.size) (hcore : 8 ≤ v.val ∧ v.val < 12)
    (hIs : IsCore network v) (Y : network.system.States) (x : Input)
    (hadm : Announced network p S [] v x) (hY : ∀ w, InvP p S w (Y w)) (hown : Qc v.val (Y v)) :
    Qb p (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok v Y x hadm
  rw [heq]
  refine best_of_cands hp hS hne hadm hY hst fun proc cands _ hc => ?_
  obtain ⟨a, ha, hap, e0, he0, he0a⟩ := hadm.2.2 hIs (by simp)
  obtain ⟨e, hfind⟩ : ∃ e, network.routers[v].externalPeers.find? (·.1 == a.1) = some e := by
    cases hf : network.routers[v].externalPeers.find? (·.1 == a.1) with
    | some e => exact ⟨e, rfl⟩
    | none =>
      rw [Array.find?_eq_none] at hf
      exact absurd (by simp [he0a]) (hf e0 he0)
  have hemem := Array.mem_of_find?_eq_some hfind
  have hea : e.1 = a.1 := by simpa using Array.find?_some hfind
  have hM : Menu p S v.val e.1 a.2 := by
    rw [hea]; exact menu_of hadm a ha (by simp [InBlock, blk, hap])
  obtain ⟨z, hz, hzn, _⟩ := wan_fits hp hS hne v.val hcore e.1 e.2
    (by rw [routers_get]; exact hemem) a.2 hM
  have hc' := cfg_eq v
  rw [← hc'] at hz
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[v].index).main) z = true := by
    unfold resolvedIn
    rw [hzn, index_eq, states_val]
    simp only [Bool.or_eq_true, beq_iff_eq]
    right
    apply hown
    unfold nhs
    rw [routers_get]
    simp only [Array.toList_append, Array.toList_map, List.mem_append, List.mem_map,
      Array.mem_toList_iff]
    right
    exact ⟨e, by simpa using hemem, rfl⟩
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).1 a ha e hfind z hz hres
  refine ⟨y, hy, ?_⟩
  have h1 : y.network = z.network := by have := congrArg Prod.fst hyk; simpa [sourceKey] using this
  rw [h1, (Reasoning.importRoute_network hz).1, hap]

/-- A CB-edge over link `j` of router `v`, from router `u`, whose delivery the solver proved. -/
theorem edge_gen {p : Prefix} {S : List Nat} (hp : External p) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8)
    (hne : S ≠ []) (v u : Fin network.size) (j : Nat) (hj : j < network.routers[v].bgpLinks.size)
    (hu : network.routers[v].bgpLinks[j].sender = u.val) (ip : Ip)
    (hip : network.routers[v].bgpLinks[j].session.remoteIp = ip)
    (hdel : ∀ r, Pi S u.val r → Triple (transfer (cfg u.val) (cfg v.val) (sess v.val j) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ Pi S v.val z) (fun _ => False))
    (Y : network.system.States) (x : Input) (hadm : Announced network p S [] v x)
    (hY : ∀ w, InvP p S w (Y w)) (hprem : Qb p (Y u)) (hown : Qc v.val (Y v)) :
    Qb p (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok v Y x hadm
  rw [heq]
  refine best_of_cands hp hS hne hadm hY hst fun proc cands _ hc => ?_
  obtain ⟨r, hr, hrn, hact⟩ := hprem
  have hrP : Pi S u.val r := (Every.ofKeepsP (hY u)).2.2.1 r hr (by simp [InBlock, blk, hrn])
  obtain ⟨e, he, z, hz, hzn, _⟩ := through_of_triple (hdel r hrP)
  obtain ⟨hs, hss⟩ := sender_get hj
  have hl : network.routers[v].bgpLinks[j] ∈ network.routers[v].bgpLinks := Array.getElem_mem hj
  have hk : network.routers[(network.routers[v].bgpLinks[j]).sender]? = some network.routers[u] := by
    rw [hu]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hfb := f_bgp u
  obtain ⟨uproc, huproc⟩ : ∃ q, network.routers[u].bgp = some q := by
    revert hfb; cases network.routers[u].bgp <;> simp
  have hlinks := f_links v
  simp only [Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hlinks
  have hap := (hlinks _ hl).1.2
  have hcu := cfg_eq u
  rw [hss, ← hcu] at he
  have hstY : network.states Y (network.routers[v].bgpLinks[j]).sender = Y u := by
    rw [hu]; exact states_val Y u
  have hxs' := hxs
  rw [hstY] at hxs'
  have hemem := exports_mem hxs' huproc hap hr hact he
  rw [hss, ← cfg_eq v] at hz
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[v].index).main) z = true := by
    unfold resolvedIn
    rw [hzn, index_eq, states_val]
    simp only [Bool.or_eq_true, beq_iff_eq]
    right
    apply hown
    unfold nhs
    rw [routers_get]
    simp only [Array.toList_append, Array.toList_map, List.mem_append, List.mem_map,
      Array.mem_toList_iff]
    left
    exact ⟨_, hl, hip⟩
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 _ hl _ hk xs hxs e hemem z hz hres
  refine ⟨y, hy, ?_⟩
  have h1 : y.network = z.network := by have := congrArg Prod.fst hyk; simpa [sourceKey] using this
  rw [h1, (Reasoning.importRoute_network hz).1, (Reasoning.exportRoute_network he).1, hrn]


/-! ## The requirement from the interfaces -/

theorem tier_comms {i : Nat} {b1 b2 b3 b4 b5 b6 b7 b8 : Bool} {r : Route}
    (h : TierB i b1 b2 b3 b4 b5 b6 b7 b8 r) : ∃ a, r.bgp = some a ∧
      a.communities.contains (.standard 4260036609) = true ∧ Ten b1 b2 b3 b4 b5 b6 b7 b8 a.communities := by
  unfold TierB at h
  split at h
  · obtain ⟨_, _, a, ha, he, _, _, _, ht, _⟩ := h; exact ⟨a, ha, he, ht⟩
  · split at h
    · obtain ⟨_, _, a, ha, he, _, _, _, ht, _⟩ := h; exact ⟨a, ha, he, ht⟩
    · obtain ⟨_, _, a, ha, he, _, ht⟩ := h; exact ⟨a, ha, he, ht⟩

theorem tier_requirement {S : List Nat} {i : Nat} {r : Route} (h : Pi S i r) :
    (communitiesOf r).contains externalTag = true ∧ ForTenants S r := by
  obtain ⟨a, ha, he, t1, t2, t3, t4, t5, t6, t7, t8⟩ := tier_comms h
  have hc : communitiesOf r = a.communities := by simp [communitiesOf, ha]
  rw [hc]
  refine ⟨he, fun t h1 h8 => ?_⟩
  rw [hc]
  have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show tenantTag 1 = .standard 4266393601 from rfl, t1]; simp [bt]
  · rw [show tenantTag 2 = .standard 4266393602 from rfl, t2]; simp [bt]
  · rw [show tenantTag 3 = .standard 4266393603 from rfl, t3]; simp [bt]
  · rw [show tenantTag 4 = .standard 4266393604 from rfl, t4]; simp [bt]
  · rw [show tenantTag 5 = .standard 4266393605 from rfl, t5]; simp [bt]
  · rw [show tenantTag 6 = .standard 4266393606 from rfl, t6]; simp [bt]
  · rw [show tenantTag 7 = .standard 4266393607 from rfl, t7]; simp [bt]
  · rw [show tenantTag 8 = .standard 4266393608 from rfl, t8]; simp [bt]

end FatTree.Exits.K4.Trial
