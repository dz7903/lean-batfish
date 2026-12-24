import experiments.fattree.runs.trial.Safety

/-!
# What one update gives: main-RIB base routes, and a route for the destination

* `update_base`: after any update, the main RIB holds the base routes of distance and metric 0
  (`BaseOK`);
* `update_good`: a router other than `edge0_0` that reads a parent with a best path for the
  destination (`G`) and its own state with `BaseOK` selects a route for the destination;
* `update_good_origin`: so does `edge0_0`, from its own `BaseOK` state.
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree.Trial

/-- The router has a best path for the destination. -/
def G (x : RouterState) : Prop := ∃ b ∈ x.bgpBest, b.network = dst

/-- The main RIB of router `i` is a main RIB that holds the base routes of distance and metric
0. -/
def BaseOK (i : Fin network.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ b ∈ network.routers[i].base, goodBase b = true → b ∈ mainRib rs

theorem goodBase_iff {b : Route} (h : goodBase b = true) :
    b.admin = 0 ∧ b.metric = 0 ∧ b.nonRouting = false ∧ b.nonForwarding = false := by
  simp only [goodBase, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem update_base (i : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Open network i x) : BaseOK i (network.system.update i Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok i Y x (open_nextHop hx)
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun b hb hg => ?_⟩
  obtain ⟨ha, hm, hnr, _⟩ := goodBase_iff hg
  apply mem_mainRib_good _ hnr ha hm
  exact Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hb))))

theorem resolved_of {i : Fin network.size} {x : RouterState} (hb : BaseOK i x) {z : Route}
    (hz : resolvesB network.routers[i] z = true) : resolvedIn (Rib.ofRoutes x.main) z = true := by
  obtain ⟨rs, hmain, hbase⟩ := hb
  unfold resolvedIn
  unfold resolvesB at hz
  split
  · rename_i nh hnh
    rw [hnh] at hz
    simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq] at hz
    obtain ⟨b, hbm, hg, hnet⟩ := hz
    have hb' := hbase b hbm hg
    obtain ⟨_, _, _, hnf⟩ := goodBase_iff hg
    rw [hmain, resolvable_mainRib hb' hnf b.network.len.isLt hnet]
    simp
  · rfl

theorem bgp_of {r : Router} (hr : r ∈ network.routers) : ∃ p, r.bgp = some p :=
  Option.isSome_iff_exists.mp (links_of hr).2.2.2

theorem adv_of {r : Router} (hr : r ∈ network.routers) {l : BgpLink} (hl : l ∈ r.bgpLinks) :
    l.session.reverse.advertiseInactive = true ∧ l.session.reverse.additionalPaths = false := by
  have := chkAdv_ok
  simp only [chkAdv, Array.all_eq_true', Bool.and_eq_true, Bool.not_eq_true'] at this
  exact this r hr l hl

theorem fits_best {i : Fin network.size} {x : RouterState} (h : Inv i x) {u : Route}
    (hu : u ∈ x.bgpBest) (hn : u.network = dst) : u ∈ U i.val := by
  have := h.1.1 u (by simp [hu])
  exact this (by simp [InBlock, blk, hn])

set_option maxHeartbeats 1000000 in
theorem update_good (i : Fin network.size) (hi : i.val ≠ origin) (Y : Fin network.size → RouterState)
    (x : Input) (hx : Open network i x) (hY : ∀ k, Inv k (Y k)) (hbase : BaseOK i (Y i))
    (hpar : ∀ h : parent i.val < network.size, G (Y ⟨parent i.val, h⟩)) :
    G (network.system.update i Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok i Y x (open_nextHop hx)
  rw [hupd]
  have hr : network.routers[i] ∈ network.routers := Array.getElem_mem _
  obtain ⟨p, hp⟩ := bgp_of hr
  obtain ⟨cands, hc, hbest⟩ := best_cands hst hp
  -- The check of the parent link.
  have hlive := chkLive_ok
  simp only [chkLive, List.all_eq_true] at hlive
  have hlive := hlive i (List.mem_finRange i)
  simp only [Bool.or_eq_true, beq_iff_eq, hi, false_or, Bool.and_eq_true, decide_eq_true_eq,
    Array.any_eq_true', Array.all_eq_true', bne_iff_ne, ne_eq] at hlive
  obtain ⟨⟨⟨_, hplt⟩, l, hl, hls⟩, hall⟩ := hlive
  have hlt : l.sender < network.size := (links_of hr).2.2.1 l hl
  have hk : network.routers[l.sender]? = some network.routers[l.sender] :=
    Array.getElem?_eq_getElem hlt
  have hall := hall l hl
  simp only [hls, not_true_eq_false, false_or] at hall
  rw [← hls, hk] at hall
  simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_true_eq] at hall
  -- The parent's best path.
  obtain ⟨u, hu, hun⟩ := hpar hplt
  have hpar_eq : (⟨parent i.val, hplt⟩ : Fin network.size) = ⟨l.sender, hlt⟩ := by
    simp [← hls]
  rw [hpar_eq] at hu
  have huU := fits_best (hY ⟨l.sender, hlt⟩) hu hun
  have hpass : passB network.routers[l.sender] network.routers[i] l u = true := by
    rcases hall u huU with (h | ⟨h1, h2⟩) | h
    · simp [blk, hun] at h
    · have := (hY ⟨l.sender, hlt⟩).2 u hu h1
      omega
    · exact h
  unfold passB at hpass
  split at hpass
  · rename_i e he
    split at hpass
    · rename_i z hz
      simp only [Bool.and_eq_true] at hpass
      obtain ⟨hres, hzn⟩ := hpass
      -- What the parent sends.
      have hkr : network.routers[l.sender] ∈ network.routers := Array.getElem_mem _
      obtain ⟨pk, hpk⟩ := bgp_of hkr
      obtain ⟨hadv, hap⟩ := adv_of hr hl
      have hok := (routerOk_of (by
        have := stepCheck_ok
        simp only [Network.stepCheck, Array.all_eq_true'] at this
        exact this _ hr)).bgpLinks l hl
      obtain ⟨k', hk', hexp⟩ := hok
      rw [hk] at hk'
      cases hk'
      obtain ⟨xs, hxs⟩ := exports_ok hexp (network.states Y l.sender)
      have hexs : e ∈ xs := by
        refine exports_mem' hxs hpk hap hadv ?_ he
        rw [states_sender Y hr hl]; exact hu
      have hres' : resolvedIn (Rib.ofRoutes (network.states Y network.routers[i].index).main) z
          = true := by
        rw [states_index]; exact resolved_of hbase hres
      obtain ⟨y, hy, hys⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hexs z hz hres'
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hy (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (network.states Y network.routers[i].index).main)
        (old := (network.states Y network.routers[i].index).bgp)
      refine ⟨b, hbest ▸ hb, ?_⟩
      have hyz : y.network = z.network := congrArg Prod.fst hys
      rw [hbn, hyz]
      simpa [blk] using hzn
    · simp at hpass
  · simp at hpass

/-- A route that the router redistributes from its main RIB leaves a candidate for its
network. -/
theorem origin_cand {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain input = .ok cands) {c0 : Route} (hc0 : c0 ∈ old.main)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hmem : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {o : Route}
    (ho : Bgp.redistribute r.config p pol mech c0 = .ok (some o)) :
    ∃ y ∈ cands, y.network = o.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  unfold bgpOrigination at hmem
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hoz : o ∈ zs := by
    simp only [hpol] at hzs
    exact collect_mem hzs (x := c0) (Array.mem_toList_iff.mpr hc0) (zs := #[o])
      (by simp [ho, bind, Except.bind, pure, Except.pure]) (by simp)
  have hoo : o ∈ originated := collect_mem horig hmem hzs hoz
  obtain ⟨y, hy, hyn⟩ := localBest_network p originated hoo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source (x := y)
    (rs := localBest p originated ++ (announced ++ received ++ external).filter (fun x =>
      match x.nextHop with
      | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
      | _ => true) ++ aggs) (by simp [hy])
  exact ⟨y', hy', (congrArg Prod.fst hk).trans hyn⟩

set_option maxHeartbeats 1000000 in
theorem update_good_origin (i : Fin network.size) (hi : i.val = origin)
    (Y : Fin network.size → RouterState) (x : Input) (hx : Open network i x)
    (hbase : BaseOK i (Y i)) : G (network.system.update i Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok i Y x (open_nextHop hx)
  rw [hupd]
  have hr : network.routers[i] ∈ network.routers := Array.getElem_mem _
  obtain ⟨p, hp⟩ := bgp_of hr
  obtain ⟨cands, hc, hbest⟩ := best_cands hst hp
  have horig := chkOrigin_ok
  unfold chkOrigin at horig
  have hget : network.routers[origin]? = some network.routers[i] := by
    rw [← hi]; exact Array.getElem?_eq_getElem i.isLt
  rw [hget] at horig
  simp only [Bool.and_eq_true, beq_iff_eq, Array.any_eq_true', hp] at horig
  obtain ⟨_, c0, hc0, ⟨hg, hcn⟩, hpols⟩ := horig
  simp only [List.any_eq_true] at hpols
  obtain ⟨⟨name, mech⟩, hmem, hpols⟩ := hpols
  simp only at hpols
  split at hpols
  · rename_i pol hpol
    split at hpols
    · rename_i o ho
      obtain ⟨rs, hmain, hb⟩ := hbase
      have hc0m : c0 ∈ (network.states Y network.routers[i].index).main := by
        rw [states_index, hmain]; exact hb c0 hc0 hg
      obtain ⟨y, hy, hyn⟩ := origin_cand hc hc0m hmem hpol ho
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hy (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (network.states Y network.routers[i].index).main)
        (old := (network.states Y network.routers[i].index).bgp)
      refine ⟨b, hbest ▸ hb, ?_⟩
      rw [hbn, hyn]
      simpa [blk] using hpols
    · simp at hpols
  · simp at hpols

end FatTree.Open.K4.Trial
