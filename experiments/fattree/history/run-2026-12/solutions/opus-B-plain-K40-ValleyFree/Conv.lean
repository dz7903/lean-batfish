import experiments.fattree.runs.trial.Step
set_option linter.unusedSimpArgs false

/-!
# The converged predicates, and the conditions of the CB-roots and CB-edges
-/

namespace FatTree.PlainProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

theorem mem_mainRib_of_zero {rs : Array Route} {s : Route} (hs : s ∈ rs) (hnr : s.nonRouting = false)
    (ha : s.admin = 0) (hm : s.metric = 0) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true']
  intro y _
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- A route redistributed through a configured policy from the old main RIB leaves a
candidate from the same source as a route `localBest` keeps for its network, itself
redistributed. -/
theorem orig_in_cands {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hnm : (name, mech) ∈ policiesOf r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {y : Route}
    (hred : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ z, (∃ name mech pol, (name, mech) ∈ policiesOf r.config p ∧
        name.bind r.config.routingPolicies.find? = some pol ∧
        ∃ x ∈ old.main, Bgp.redistribute r.config p pol mech x = .ok (some z)) ∧
      z.network = y.network ∧ ∃ y' ∈ cands, sourceKey y' = sourceKey z := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hy : y ∈ originated := by
    obtain ⟨zs, hzs⟩ := collect_each horig hnm
    refine collect_mem horig hnm hzs ?_
    simp only [] at hzs
    rw [hpol] at hzs
    simp only [] at hzs
    refine collect_mem hzs (Array.mem_toList_iff.mpr hx) (zs := #[y]) ?_ (by simp)
    simp [hred, bind, Except.bind, pure, Except.pure]
  obtain ⟨z, hz, hzn⟩ := localBest_exists (p := p) hy
  refine ⟨z, ?_, hzn, ?_⟩
  · obtain ⟨⟨name', mech'⟩, hnm', zs, hzs, hz'⟩ := mem_collect horig (mem_localBest hz)
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hz'
    · rename_i pol' hpol'
      obtain ⟨x', hx', ws, hws, hz''⟩ := mem_collect hzs hz'
      exact ⟨name', mech', pol', hnm', hpol', x', Array.mem_toList_iff.mp hx', mem_ret_toArray hws hz''⟩
  · exact evictSameSource_source (Array.mem_append_left _ (Array.mem_append_left _ hz))

section
variable (N : Network) (o : Fin N.size) (d : Fin N.size → Nat) (asn : Fin N.size → Nat)

/-- **The converged predicates.** `false`: the main RIB is built by `mainRib` and holds the
base routes of distance and metric 0 (the connected and local routes). `true`: the router
selects a route for the destination, and every route it selects for it has an AS path as
long as its distance from `edge0_0`. -/
def Q (v : Fin N.size) : Bool → RouterState → Prop
  | false, s => (∃ rs, s.main = mainRib rs) ∧
      ∀ c ∈ N.routers[v].base, c.nonRouting = false → c.admin = 0 → c.metric = 0 → c ∈ s.main
  | true, s => (∃ x ∈ s.bgpBest, x.network = dst ∧ x.asPath.size = d v) ∧
      ∀ x ∈ s.bgpBest, x.network = dst → x.asPath.size = d v

variable {N o d asn}

/-- **CB-root**: every update builds the main RIB with the base routes. -/
theorem root_conn (H : Hyps N o d asn) (v : Fin N.size) (Y : N.system.States) (x : Input)
    (hx : Quiet N v x) : Q N d v false (N.system.update v Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, p, cands, hupd, hp, hagg, _, hc, hsel, hmain⟩ := update_parts H v Y
  rw [hupd]
  show Q N d v false (st : RouterState)
  refine ⟨⟨_, hmain⟩, fun c hc hnr ha hm => ?_⟩
  rw [hmain]
  exact mem_mainRib_of_zero (Array.mem_append_left _ hc) hnr ha hm
 
theorem length_of_good {v : Fin N.size} {x : Route} (hx : Good N d asn v x) :
    x.asPath.length = x.asPath.size := by
  unfold AsPath.length
  congr 1
  apply Array.filter_eq_self.mpr
  intro s hs
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hs
  obtain ⟨w, hw, _⟩ := hx.pos k hk
  rw [hw]; rfl

theorem bgp_asPath {x : Route} (hx : x.bgp.isSome = true) : (x.bgp.getD {}).asPath = x.asPath := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hx
  simp [Route.asPath, ha]


theorem prefCmp_len {c s : Route} (hcw : (c.bgp.getD {}).weight = 0) (hsw : (s.bgp.getD {}).weight = 0)
    (hcl : (c.bgp.getD {}).localPreference = 100) (hsl : (s.bgp.getD {}).localPreference = 100)
    (hcp : c.protocol = .bgp) (hsp : s.protocol = .bgp)
    (hlen : (s.bgp.getD {}).asPath.length < (c.bgp.getD {}).asPath.length) :
    Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  have h1 : ¬ (c.bgp.getD {}).asPath.length < (s.bgp.getD {}).asPath.length := by omega
  unfold Bgp.prefCmp
  simp [hcw, hsw, hcl, hsl, hcp, hsp, Bgp.cmpHigher, Bgp.cmpLower, Bgp.aggregatePreference, hlen, h1]

theorem prefCmp_weight {c s : Route} (hcw : (c.bgp.getD {}).weight = 0)
    (hsw : 0 < (s.bgp.getD {}).weight) : Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  have h1 : ¬ (s.bgp.getD {}).weight < 0 := by omega
  unfold Bgp.prefCmp
  simp [hcw, Bgp.cmpHigher, hsw, h1]


theorem containsAs_single {a b : Nat} (h : a ≠ b) : Bgp.AsSet.contains (AsSet.single a) b = false := by
  simp [Bgp.AsSet.contains, AsSet.single, Ne.symm h]

theorem trackable_learned {y : Route} (h : (y.bgp.getD {}).originMechanism = .learned) :
    (y.bgp.getD {}).isTrackableLocal = false := by
  simp [BgpAttrs.isTrackableLocal, h]

/-- What a learned candidate's AS path and source say. -/
theorem learned_facts (H : Hyps N o d asn) {v : Fin N.size} {Y : N.system.States} {y : Route}
    (hy : Learned N d asn v Y y) :
    Good N d asn v y ∧ (y.bgp.getD {}).asPath.length = y.asPath.size ∧
      (y.bgp.getD {}).isTrackableLocal = false ∧ (y.bgp.getD {}).weight = 0 ∧
      (y.bgp.getD {}).localPreference = 100 ∧ y.protocol = .bgp ∧ 1 ≤ y.asPath.size := by
  have hg := good_learned H hy
  obtain ⟨l, hl, h, x, _, _, _, _, hpath, hattr, hw, hlp, hpr, hmech, _⟩ := hy
  refine ⟨hg.1, by rw [bgp_asPath hattr.bgp, length_of_good hg.1], trackable_learned hmech, hw, hlp,
    hpr, ?_⟩
  rw [hpath]; simp

/-- **CB-edge**: once a neighbor one hop closer to `edge0_0` selects only routes as long as
its distance, so does the router, with the base routes in its main RIB. -/
theorem edge_dst (H : Hyps N o d asn) {v : Fin N.size} {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) (h : l.sender < N.size) (hd : d v = d ⟨l.sender, h⟩ + 1)
    (Y : N.system.States) (x : Input) (hx : Quiet N v x) (hY : ∀ w, Inv N d asn w (Y w))
    (hQu : Q N d ⟨l.sender, h⟩ true (Y ⟨l.sender, h⟩)) (hQv : Q N d v false (Y v)) :
    Q N d v true (N.system.update v Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, p, cands, hupd, hp, hagg, _, hc, hsel, _⟩ := update_parts H v Y
  have hvo : v ≠ o := by intro hvo; subst hvo; rw [H.dO] at hd; omega
  let u : Fin N.size := ⟨l.sender, h⟩
  have L := H.links v l hl
  obtain ⟨⟨x0, hx0, hx0d, hx0s⟩, hall⟩ := hQu
  obtain ⟨hgood0, hattr0⟩ := (hY u).1 x0 hx0 hx0d
  obtain ⟨attrs, hb, hcm⟩ := attr_comms hattr0
  obtain ⟨e, hex, E⟩ := export_spec (kc := N.routers[u].config) (L.std h) hb hcm L.ebgp L.mode
  have hk : N.routers[l.sender]? = some N.routers[u] := Array.getElem?_eq_getElem h
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hxs' := hxs
  rw [show N.states Y l.sender = Y u from states_val Y u] at hxs'
  obtain ⟨pu, hpu, _⟩ := H.bgp u
  have he : e ∈ xs := exports_mem' hxs' hpu L.addPath L.adv hx0 hex
  have hloop : Bgp.AsPath.containsAs e.asPath l.session.localAs = false := by
    rw [E.asPath, L.localAs]
    show Bgp.AsPath.containsAs (#[AsSet.single l.session.remoteAs] ++ x0.asPath) (asn v) = false
    rw [L.remoteAs h]
    unfold Bgp.AsPath.containsAs
    rw [Array.any_eq_false]
    intro i hi
    rw [Array.getElem_append]
    split
    · simp only [List.getElem_toArray, List.getElem_singleton]
      have hne : asn u ≠ asn v := fun heq => L.ne (congrArg Fin.val (H.asnInj _ _ heq))
      simpa using containsAs_single hne
    · rename_i hi'
      simp only [List.size_toArray, List.length_singleton, Nat.not_lt] at hi'
      have hk' : i - 1 < x0.asPath.size := by simp at hi; omega
      obtain ⟨w, hw, hle⟩ := hgood0.pos (i - 1) hk'
      simp only [List.size_toArray, List.length_singleton]
      rw [hw]
      have hne : asn w ≠ asn v := fun heq => by
        have := H.asnInj _ _ heq
        subst this
        omega
      simpa using containsAs_single hne
  have hnh : e.nextHopIp?.isSome = true := by simp [Route.nextHopIp?, E.nextHop]
  obtain ⟨y, hy, I⟩ := import_spec (c := N.routers[v].config) E.bgp hnh L.ebgp L.imp hloop
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) y = true := by
    obtain ⟨⟨rs, hrs⟩, hbase⟩ := hQv
    obtain ⟨c, hcb, hnr, hnf, hca, hcm', len, hlen, hnet⟩ := L.conn
    have hcm := hbase c hcb hnr hca hcm'
    rw [hrs] at hcm ⊢
    unfold resolvedIn
    rw [I.nextHop _ E.nextHop]
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact Or.inr (resolvable_mainRib hcm hnf hlen hnet)
  obtain ⟨y', hy', hkey⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e he y hy hres
  have hy'd : y'.network = dst := by
    have := congrArg Prod.fst hkey
    simp only [sourceKey] at this
    rw [this, I.network, E.network, hx0d]
  -- The candidate from the neighbor is as long as the router's distance.
  have hS' : y'.asPath.size = d v := by
    rcases cand_dst H hY hp hagg hc hy' hy'd with ⟨hvo', _⟩ | hlearn
    · exact absurd hvo' hvo
    obtain ⟨l', hl', h', x', hx', hx'd, _, _, hpath', hattry, _, _, _, _, hrecv⟩ := hlearn
    have hrec : (y'.bgp.getD {}).receivedFrom = (y.bgp.getD {}).receivedFrom := by
      have := congrArg (fun k => k.2.1) hkey
      simp only [sourceKey] at this
      obtain ⟨a1, ha1⟩ := Option.isSome_iff_exists.mp hattry.bgp
      obtain ⟨a2, ha2⟩ := Option.isSome_iff_exists.mp I.bgp
      rw [ha1, ha2] at this
      simp only [Option.map_some, Option.some.injEq] at this
      simp [ha1, ha2, this]
    rw [hrecv, I.recv] at hrec
    have hsend : l'.sender = l.sender := L.uniq l' hl' (ReceivedFrom.ip.inj hrec)
    have hu : (⟨l'.sender, h'⟩ : Fin N.size) = u := Fin.ext hsend
    rw [hu] at hx' hpath'
    rw [hpath']
    simp [hall x' hx' hx'd, hd]
    omega
  have hdom := selectBgp_dominant (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main)
    (old := (Y v).bgp) (S := fun z => z.asPath.size = d v) ⟨y', hy', hy'd, hS'⟩ (by
      intro c hcc hcd hnS s hsc hsd hS igp arr
      have hcl : Learned N d asn v Y c := by
        rcases cand_dst H hY hp hagg hc hcc hcd with ⟨hvo', _⟩ | hl
        · exact absurd hvo' hvo
        · exact hl
      have hsl : Learned N d asn v Y s := by
        rcases cand_dst H hY hp hagg hc hsc hsd with ⟨hvo', _⟩ | hl
        · exact absurd hvo' hvo
        · exact hl
      obtain ⟨gc, lc, tc, wc, pc, prc, _⟩ := learned_facts H hcl
      obtain ⟨_, ls, ts, ws, ps, prs, _⟩ := learned_facts H hsl
      have hlt : (s.bgp.getD {}).asPath.length < (c.bgp.getD {}).asPath.length := by
        rw [lc, ls]
        have := gc.len
        have hS : s.asPath.size = d v := hS
        have hnS : ¬ c.asPath.size = d v := hnS
        omega
      obtain ⟨h1, h2⟩ := prefCmp_len wc ws pc ps prc prs hlt
      exact Bgp.beats_of_prefCmp _ ts tc h1 h2 igp arr)
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
    rw [← hsel]
  rw [hupd]
  show Q N d v true (st : RouterState)
  refine ⟨?_, fun z hz hzd => hdom z (hbest ▸ hz) hzd⟩
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy'
  rw [hy'd] at hbn
  exact ⟨b, hbest ▸ hb, hbn, hdom b hb hbn⟩


theorem orig_policy_mem (c : Configuration) (p : BgpProcess) :
    (p.redistributionPolicy, OriginMechanism.redistribute) ∈ policiesOf c p := by
  unfold policiesOf; split <;> simp

/-- **CB-root**: `edge0_0`, with the base routes in its main RIB, selects only its own route. -/
theorem root_dst (H : Hyps N o d asn) (Y : N.system.States) (x : Input) (hx : Quiet N o x)
    (hY : ∀ w, Inv N d asn w (Y w)) (hQo : Q N d o false (Y o)) :
    Q N d o true (N.system.update o Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, p, cands, hupd, hp, hagg, _, hc, hsel, _⟩ := update_parts H o Y
  obtain ⟨c, hcb, hcd, hnr, hca, hcm, p', hp', pol, hpol, y, hred⟩ := H.origEx
  rw [hp] at hp'; cases hp'
  have hcmain := hQo.2 c hcb hnr hca hcm
  obtain ⟨z, ⟨name, mech, pol', hnm', hpol', x', hx', hred'⟩, hzn, y', hy', hkey⟩ :=
    orig_in_cands hc (orig_policy_mem _ p) hpol hcmain hred
  have hzd : z.network = dst := by rw [hzn, redistribute_network hred, hcd]
  have hx'd : x'.network = dst := by rw [← redistribute_network hred', hzd]
  have hz : OrigOk z := by
    rcases (hY o).2 x' hx' hx'd with hxb | hxb
    · exact H.origAll x' hxb hx'd p hp name mech pol' hnm' hpol' z hred'
    · exfalso
      have hattr := ((hY o).1 x' hxb hx'd).2
      have hbgp : x'.isBgpRoute = true := by simp [Route.isBgpRoute, hattr.bgp, hattr.gen]
      rw [redistribute_bgpRoute hbgp] at hred'
      cases hred'
  have hy'd : y'.network = dst := by
    have := congrArg Prod.fst hkey
    simp only [sourceKey] at this
    rw [this, hzd]
  have hy'o : OrigOk y' := by
    rcases cand_dst H hY hp hagg hc hy' hy'd with ⟨_, ho⟩ | hlearn
    · exact ho
    · exfalso
      obtain ⟨l', _, _, _, _, _, _, _, _, hattry, _, _, _, _, hrecv⟩ := hlearn
      have := congrArg (fun k => k.2.1) hkey
      simp only [sourceKey] at this
      obtain ⟨a1, ha1⟩ := Option.isSome_iff_exists.mp hattry.bgp
      obtain ⟨a2, ha2⟩ := Option.isSome_iff_exists.mp hz.attr.bgp
      have hr2 := hz.recv
      rw [ha1, ha2] at this
      simp only [Option.map_some, Option.some.injEq] at this
      simp only [ha1, Option.getD_some] at hrecv
      simp only [ha2, Option.getD_some] at hr2
      rw [hrecv, hr2] at this
      cases this
  have hdom := selectBgp_dominant (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y o).main)
    (old := (Y o).bgp) (S := fun z => z.asPath.size = 0) ⟨y', hy', hy'd, by rw [hy'o.path]; rfl⟩ (by
      intro c' hcc hcd' hnS s hsc hsd hS igp arr
      have hS : s.asPath.size = 0 := hS
      have hnS : ¬ c'.asPath.size = 0 := hnS
      have hcl : Learned N d asn o Y c' := by
        rcases cand_dst H hY hp hagg hc hcc hcd' with ⟨_, ho⟩ | hl
        · exact absurd (by rw [ho.path]; rfl) hnS
        · exact hl
      have hso : OrigOk s := by
        rcases cand_dst H hY hp hagg hc hsc hsd with ⟨_, ho⟩ | hl
        · exact ho
        · have := (learned_facts H hl).2.2.2.2.2.2; omega
      obtain ⟨_, _, tc, wc, _⟩ := learned_facts H hcl
      obtain ⟨h1, h2⟩ := prefCmp_weight wc hso.weight
      refine ⟨?_, ?_⟩
      · rw [Bgp.comparePreference_eq_prefCmp _ igp arr c' s (by simp [tc]) (by omega)]; exact h1
      · rw [Bgp.comparePreference_eq_prefCmp _ igp arr s c' (by simp [tc]) (by omega)]; exact h2)
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y o).main) (Y o).bgp cands).2 := by
    rw [← hsel]
  rw [hupd]
  show Q N d o true (st : RouterState)
  refine ⟨?_, fun z hz hzd => by rw [H.dO]; exact hdom z (hbest ▸ hz) hzd⟩
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y o).main) (old := (Y o).bgp) hy'
  rw [hy'd] at hbn
  exact ⟨b, hbest ▸ hb, hbn, by rw [H.dO]; exact hdom b hb hbn⟩

end

end FatTree.PlainProof
