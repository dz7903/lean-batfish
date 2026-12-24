import experiments.fattree.runs.trial.GraphFacts

/-!
# The CB-graph's verification conditions

Two converged predicates per router (`QQ`):

* `false`: the connected routes are in the main RIB: the next hops of the BGP neighbors
  resolve, and `edge0_0` holds its connected route for the destination. A CB-root of every
  router (`base_update`): every update puts the connected routes back.
* `true`: the router has a best path for the destination, a BGP route. A CB-root at `edge0_0`
  (`orig_update`, given its own connected route), and a CB-edge over each link that delivers
  the destination (`edge_update`, given the sender's best path and the receiver's connected
  routes).
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- The converged predicates. -/
def QQ (N : Network) (v : Fin N.size) : Bool → RouterState → Prop
  | false, x =>
    (∀ l ∈ N.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
    (kindOf v = 0 → ∃ y ∈ x.main, y.network = dst ∧ y.bgp = none ∧ y.protocol = .connected)
  | true, x => ∃ b ∈ x.bgpBest, b.network = dst ∧ b.bgp.isSome = true

/-- Updates do not fail. -/
theorem step_ok' {N : Network} (hN : N = network) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Open N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st ∧ N.system.update v Y x = st :=
  update_ok N (hN ▸ step_check) v Y x fun a ha => by
    obtain ⟨_, _, _, _, _, h⟩ := hx a ha
    rw [h]; rfl

theorem graph_facts {N : Network} (hN : N = network) (v : Fin N.size) :
    N.routers[v].bgp.isSome = true ∧
    (∀ l ∈ N.routers[v].bgpLinks, l.sender ≠ v.val ∧ l.session.reverse.advertiseInactive = true ∧
      ∃ y ∈ N.routers[v].base, y.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ ∧
        Rib.mainPreference y = (0, 0) ∧ y.nonRouting = false ∧ y.nonForwarding = false) ∧
    (kindOf v = 0 → (∃ y ∈ N.routers[v].base, y.network = dst ∧ Rib.mainPreference y = (0, 0) ∧
        y.nonRouting = false ∧ y.bgp = none ∧ y.protocol = .connected) ∧
      ∀ l ∈ N.routers[v].bgpLinks, kindOf l.sender = 3) ∧
    (∀ l ∈ N.routers[v].bgpLinks, ∃ h : l.sender < N.size, N.routers[l.sender].bgp.isSome = true) := by
  have hg := graphOk_of hN v
  simp only [graphOk, Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true', bne_iff_ne,
    ne_eq, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq,
    Option.isNone_iff_eq_none] at hg
  obtain ⟨⟨⟨hb, hl⟩, ho⟩, hs⟩ := hg
  refine ⟨hb, fun l hl' => ?_, fun hk => ?_, fun l hl' => ?_⟩
  · obtain ⟨⟨h1, h2⟩, y, hy, ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩⟩ := hl l hl'
    exact ⟨h1, h2, y, hy, h3, h4, h5, h6⟩
  · rcases ho with ho | ⟨⟨y, hy, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩, h6⟩
    · exact absurd hk ho
    · exact ⟨⟨y, hy, h1, h2, h3, h4, h5⟩, h6⟩
  · obtain ⟨h1, h2⟩ := hs l hl'
    refine ⟨h1, ?_⟩
    rw [Array.getElem?_eq_getElem h1] at h2
    simpa using h2

/-- The main RIB of an update. -/
theorem main_of_step {N : Network} {v : Fin N.size} {Y : Fin N.size → RouterState} {x : Input}
    {st : RouterState} (hst : N.routers[v].step N.routers (N.states Y) x = .ok st) {y : Route}
    (hy : y ∈ N.routers[v].base) (hnr : y.nonRouting = false) (hk : Rib.mainPreference y = (0, 0)) :
    y ∈ st.main := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  rw [hmain]
  exact mem_mainRib_of_zero (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hy))))) hnr hk

/-- **CB-roots of the connected routes.** -/
theorem base_update {N : Network} (hN : N = network) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Open N v x) : QQ N v false (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := step_ok' hN v Y x hx
  rw [heq]
  obtain ⟨_, hl, ho, _⟩ := graph_facts hN v
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨fun l hl' => ?_, fun hk => ?_⟩
  · obtain ⟨_, _, y, hy, hnet, hk, hnr, hnf⟩ := hl l hl'
    have hm := main_of_step hst hy hnr hk
    rw [hmain] at hm ⊢
    exact resolvable_mainRib hm hnf (by decide) hnet
  · obtain ⟨⟨y, hy, hnet, hk, hnr, hb, hpr⟩, _⟩ := ho hk
    exact ⟨y, main_of_step hst hy hnr hk, hnet, hb, hpr⟩

theorem deliver_snd {lab : Nat × Nat} (h : deliverLabel lab = true) : lab.2 ≠ 0 := by
  revert h
  unfold deliverLabel
  split <;> simp

theorem devTable_links : devTable.links = devLinksOf network := by simp only [devTable]

theorem dev_links' {N : Network} (hN : N = network) : ∀ l ∈ devLinksOf N, devTable.Vc l := by
  rw [hN, ← devTable_links]; exact dev_links

theorem inBlock_of {b : Route} (h : b.network = dst) : InBlock block b := by
  simp [InBlock, block, h]

theorem resolved_of {main : Rib} {z : Route} {ip : Ip} (hz : z.nextHop = .ip ip)
    (h : Bgp.resolvable main ip = true) : resolvedIn main z = true := by
  unfold resolvedIn; rw [hz]; simp [h]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
/-- **CB-edges**: over a link that delivers the destination, a best path of the sender gives the
receiver a best path. -/
theorem edge_update {N : Network} (hN : N = network) (v : Fin N.size) {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) (hlt : l.sender < N.size)
    (hdel : deliverLabel (kindOf l.sender, kindOf v.val) = true)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Open N v x)
    (hY : ∀ w : Fin N.size, Inv w.val (Y w)) (hsrc : QQ N ⟨l.sender, hlt⟩ true (Y ⟨l.sender, hlt⟩))
    (hown : QQ N v false (Y v)) : QQ N v true (N.system.update v Y x) := by
  have hsz : N.size = 500 := hN ▸ size_eq
  obtain ⟨b, hb, hbn, hbs⟩ := hsrc
  have hbI : Iface (kindOf l.sender) b :=
    (Every.ofKeepsP (hY ⟨l.sender, hlt⟩)).2.2.1 b hb (inBlock_of hbn)
  have hinv := inv_update hN v Y x hY
  obtain ⟨st, hst, heq⟩ := step_ok' hN v Y x hx
  rw [heq] at hinv ⊢
  obtain ⟨_, _, _, _, _, _, hbgpS, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨hbgpv, hlinks, _, hsend⟩ := graph_facts hN v
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hbgpv
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgpS
  have hidx := index_eq hN v
  have hidx' : N.routers[v.val].index = v.val := hidx
  have hold : N.states Y N.routers[v].index = Y v := by rw [hidx, states_self]
  have hk : N.routers[l.sender]? = some N.routers[l.sender] := Array.getElem?_eq_getElem hlt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hXs : N.states Y l.sender = Y ⟨l.sender, hlt⟩ := states_self Y ⟨l.sender, hlt⟩
  rw [hXs] at hxs
  -- The delivery condition of the link, by the solver.
  have hmem : LinkSpec.mk l.sender v.val l.session false (kindOf l.sender, kindOf v.val) ∈ devLinksOf N := by
    have := (mem_linksOf (Array.getElem_mem_toList (i := v.val) (h := v.isLt)) hl).1
    rw [hidx'] at this
    exact List.mem_filter.mpr ⟨this, by simp [hdel]⟩
  have hvc := dev_links' hN _ hmem
  simp only [LinkTable.Vc, devTable, xfer] at hvc
  have hne6 : kindOf l.sender ≠ 6 := kind_ne6 (hsz ▸ hlt)
  have ht := hvc b (fun q hq => by cases hq; exact hbn) (preOf_of hne6 hbI hbs)
  obtain ⟨e', he', z, hz, hzip, hzn⟩ := through_of_triple ht
  have hkcfg : N.routers[l.sender].config = configAt snapshot l.sender := config_eq hN ⟨l.sender, hlt⟩
  have hvcfg : N.routers[v].config = configAt snapshot v := config_eq hN v
  obtain ⟨_, hpk⟩ := hsend l hl
  obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp hpk
  have hrc := routerOk_of hN v
  simp only [routerOk, Bool.and_eq_true] at hrc
  have hlk := (Array.all_eq_true'.mp hrc.1.1.2) l hl
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlk
  obtain ⟨_, hai, _⟩ := hlinks l hl
  have he'' : e' ∈ xs := exports_mem' hxs hpk hlk.1.2 hai hb (by rw [hkcfg]; exact he')
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs (by rw [hXs]; exact hxs) e' he'' z
    (by rw [hvcfg]; exact hz) (by rw [hold]; exact resolved_of hzip (hown.1 l hl))
  have hyn : y.network = dst := (congrArg Prod.fst hyk).trans hzn
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hy
  have hbest : st.bgpBest = _ := congrArg Prod.snd hres
  refine ⟨b', hbest ▸ hb', hb'n.trans hyn, ?_⟩
  have hfit := (Every.ofKeepsP hinv).2.2.1 b' (hbest ▸ hb') (inBlock_of (hb'n.trans hyn))
  exact (iface_bgp (deliver_snd hdel) hfit).1

theorem originated_mem {c : Configuration} {p : BgpProcess} {old : RouterState}
    {policies : List (Option String × OriginMechanism)} {originated : Array Route}
    (h : Router.collect policies (fun (name, mech) =>
      match name.bind c.routingPolicies.find? with
      | none => pure #[]
      | some pol => Router.collect old.main.toList fun x =>
        return (← Bgp.redistribute c p pol mech x).toArray) = .ok originated)
    {name : String} {mech : OriginMechanism} (hm : (some name, mech) ∈ policies) {pol : RoutingPolicy}
    (hpol : c.routingPolicies.find? name = some pol) {y z : Route} (hy : y ∈ old.main)
    (hz : Bgp.redistribute c p pol mech y = .ok (some z)) : z ∈ originated := by
  obtain ⟨zs, hzs⟩ := collect_each h hm
  have hzs' := hzs
  simp only [Option.bind_some, hpol] at hzs'
  refine collect_mem h hm hzs ?_
  refine collect_mem hzs' (x := y) (zs := #[z]) (Array.mem_toList_iff.mpr hy) ?_ (by simp)
  simp [hz, bind, Except.bind, pure, Except.pure]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
/-- **The CB-root at `edge0_0`**: with its connected route for the destination, it selects a
best path for it, a BGP route. -/
theorem orig_update {N : Network} (hN : N = network) (v : Fin N.size) (hk0 : kindOf v.val = 0)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Open N v x)
    (hY : ∀ w : Fin N.size, Inv w.val (Y w)) (hown : QQ N v false (Y v)) :
    QQ N v true (N.system.update v Y x) := by
  have hsz : N.size = 500 := hN ▸ size_eq
  have h300 : v.val = 300 := kind0 (hsz ▸ v.isLt) hk0
  obtain ⟨st, hst, heq⟩ := step_ok' hN v Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgpS, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨hbgpv, _, ho, _⟩ := graph_facts hN v
  obtain ⟨_, hnb3⟩ := ho hk0
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hbgpv
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgpS
  have hidx := index_eq hN v
  have hold : N.states Y N.routers[v].index = Y v := by rw [hidx, states_self]
  rw [hold] at hcands hres
  have hcfg : N.routers[v].config = configAt snapshot 300 := by rw [config_eq hN v, h300]
  -- The checks on the router.
  have hrc := routerOk_of hN v
  simp only [routerOk, Bool.and_eq_true, beq_iff_eq] at hrc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx0, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hann⟩, hbgp⟩, hlinks⟩, hext⟩, _⟩ := hrc
  rw [hp] at hbgp
  simp only [Option.all_some, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq] at hbgp
  obtain ⟨⟨hagg, hind⟩, hred⟩ := hbgp
  have hred := hred.resolve_left (by simpa using hk0)
  have hexp : (configAt snapshot 300).exportBgpFromBgpRib = true := by native_decide
  -- The candidates are BGP routes.
  have hfits := bgpCandidates_fits (Q := fun z => z.bgp.isSome = true) (Pold := P v.val) (Pk := P)
    (M := fun _ _ => True) hcands hann hagg
    (by
      intro name mech hnm pol hpol x hx hin y hy _
      rw [hcfg] at hnm hpol hy
      unfold bgpOrigination at hnm
      rw [if_pos hexp] at hnm
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
      rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hred] at hpol
        simp only [Option.bind_some] at hpol
        rw [polO_eq] at hpol
        cases hpol
        have hx0 : Iface 0 x := by unfold P at hx; rwa [hk0] at hx
        exact of_triple (orig_bgp_vc p x (net_of_inBlock hin) hx0) hy y rfl
      · rw [hind] at hpol; cases hpol)
    (by
      intro ip s hmem x _ hin y hy
      have := (Array.all_eq_true'.mp hext) (ip, s) hmem
      exact (import_none_of_rejects this (net_of_inBlock hin) hy).elim)
    (by
      intro l hl k _
      have := (Array.all_eq_true'.mp hlinks) l hl
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1.2)
    (by
      intro l hl k _
      have := (Array.all_eq_true'.mp hlinks) l hl
      simp only [Bool.and_eq_true] at this
      exact this.2)
    (send_fits hN v
      (fun l hl z h => by
        unfold Recv at h; rw [hnb3 l hl, hk0] at h; simp [deadLabel] at h)
      (fun l hl h0 => by rw [hnb3 l hl] at h0; cases h0))
    (Every.ofKeepsP (hY v)).1 (fun _ _ _ => trivial)
    (fun l _ => (Every.ofKeepsP (states_keeps hY l.sender)).1)
    (fun l _ => (Every.ofKeepsP (states_keeps hY l.sender)).2.2.1)
  -- The redistributed connected route is a candidate.
  obtain ⟨y, hym, hyn, hyb, hypr⟩ := hown.2 hk0
  obtain ⟨o, ho, z, rfl, hzn⟩ := of_triple_ok (orig_dev_vc p y hyn hyb hypr)
  unfold Router.bgpCandidates at hcands
  obtain ⟨originated, horig, h⟩ := bind_ok hcands
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  have hzo : z ∈ originated := by
    rw [hcfg] at horig
    rw [if_pos hexp] at horig
    exact originated_mem horig (by rw [hred]; simp) polO_eq hym ho
  obtain ⟨y1, hy1, hy1n⟩ := localBest_net p hzo
  obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ _) (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  rw [h] at hy2
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy2
  have hbest : st.bgpBest = _ := congrArg Prod.snd hres
  have hbdst : b.network = dst :=
    hbn.trans ((congrArg Prod.fst hy2k : y2.network = y1.network).trans (hy1n.trans hzn))
  refine ⟨b, hbest ▸ hb, hbdst, ?_⟩
  exact hfits b (mem_selectBgp (Or.inr hb)) (inBlock_of hbdst)

end FatTree.Open.K20.Sol
