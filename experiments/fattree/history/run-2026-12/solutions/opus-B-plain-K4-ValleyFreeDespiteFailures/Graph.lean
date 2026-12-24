import experiments.fattree.runs.trial.Facts

/-!
# The verification conditions of the CB-graph
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning IndexedCBGraph

/-! ## The checks, as facts -/

theorem routerCheck_ok (i : Fin network.size) : routerCheck i = true :=
  List.all_eq_true.mp routerCheck_all i (List.mem_finRange i)

theorem learnedCheck_ok (i : Fin network.size) : learnedCheck i = true :=
  List.all_eq_true.mp learnedCheck_all i (List.mem_finRange i)

theorem originCheck_ok (i : Fin network.size) : originCheck i = true :=
  List.all_eq_true.mp originCheck_all i (List.mem_finRange i)

theorem finalCheck_ok (i : Fin network.size) : finalCheck i = true :=
  List.all_eq_true.mp finalCheck_all i (List.mem_finRange i)

theorem blockRouterCheck_ok (i : Fin network.size) :
    network.blockRouterCheck blk U (fun _ _ => #[]) network.routers[i] = true :=
  List.all_eq_true.mp blockCheck_ok i (List.mem_finRange i)

theorem index_eq (i : Fin network.size) : network.routers[i].index = i.val := by
  have := routerCheck_ok i
  simp only [routerCheck, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1.1.1.1

theorem bgp_some (i : Fin network.size) :
    ∃ p, network.routers[i].bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false := by
  have := routerCheck_ok i
  simp only [routerCheck, Bool.and_eq_true] at this
  have h := this.1.1.1.1.2
  split at h
  · rename_i p hp
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at h
    exact ⟨p, hp, h.1, h.2⟩
  · cases h

theorem announcements_empty (i : Fin network.size) : network.routers[i].announcements = #[] := by
  have := routerCheck_ok i
  simp only [routerCheck, Bool.and_eq_true, Array.isEmpty_iff] at this
  exact this.1.1.1.2

/-- Facts about each link of a router. -/
theorem link_facts {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    l.sender ≠ i.val ∧ l.sender < network.size ∧ l.session.localEnd.af.importPolicy = none ∧
      l.session.reverse.additionalPaths = false ∧
      (∀ l' ∈ network.routers[i].bgpLinks, l'.session.remoteIp = l.session.remoteIp →
        l'.sender = l.sender) ∧
      ∃ c ∈ network.routers[i].base, c.nonRouting = false ∧ c.admin = 0 ∧ c.metric = 0 ∧
        c.nonForwarding = false ∧ c.network = Prefix.make l.session.remoteIp c.network.len := by
  have := routerCheck_ok i
  simp only [routerCheck, Bool.and_eq_true] at this
  have h := Array.all_eq_true'.mp this.1.1.2 l hl
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true, beq_iff_eq, Array.any_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, c, hc, hc'⟩ := h
  refine ⟨h1, h2, h3, h4, fun l' hl' heq => (h5 l' hl').resolve_left (fun h => h heq), c, hc, ?_⟩
  exact ⟨hc'.1.1.1.1, hc'.1.1.1.2, hc'.1.1.2, hc'.1.2, hc'.2⟩

theorem base_dst {i : Fin network.size} {c : Route} (hc : c ∈ network.routers[i].base)
    (hb : blk c.network = true) : c.nonRouting = false ∧ c.admin = 0 ∧ c.metric = 0 := by
  have := routerCheck_ok i
  simp only [routerCheck, Bool.and_eq_true] at this
  have h := Array.all_eq_true'.mp this.1.2 c hc
  simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem base_outside {i : Fin network.size} (hi : i.val ≠ origin) :
    network.routers[i].base.all (outsideB blk ·.network) = true := by
  have := routerCheck_ok i
  simp only [routerCheck, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  have h := this.2.resolve_left hi
  simpa [outsideB] using h

/-! ## States -/

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

/-- The invariant: the routes for the destination are among `U`. -/
def Inv (v : Fin network.size) (X : RouterState) : Prop := KeepsBlock blk (U v.val) X

theorem states_keeps {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

theorem states_fin (Y : Fin network.size → RouterState) (w : Fin network.size) :
    network.states Y w.val = Y w := by
  simp [Network.states, w.isLt]

theorem update_step (v : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, network.routers[v].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y #[] = st :=
  update_ok network stepCheck_ok v Y #[] (by simp)

theorem inv_step {v : Fin network.size} {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) #[] = .ok st) : Inv v st := by
  have h := step_block (U := U) (menu := fun _ _ => #[]) hst (blockRouterCheck_ok v)
    (states_keeps hY _) (by simp) (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
    (fun l _ => states_keeps hY _)
  rw [index_eq] at h
  exact h

/-! ## Converged predicates -/

def QConn (v : Fin network.size) (X : RouterState) : Prop :=
  (∀ l ∈ network.routers[v].bgpLinks,
    Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
  (∀ c ∈ network.routers[v].base, blk c.network = true → c ∈ X.main)

/-- A route the router exports, by `keep` in `Router.exportPairs`. -/
def Exportable (v : Fin network.size) (X : RouterState) (r : Route) : Prop :=
  ((network.routers[v].config.exportBgpFromBgpRib &&
      (r.bgp.map (·.receivedFrom)) == some .self) ||
    (Rib.ofRoutes X.main).isActive r) = true

def QBest (v : Fin network.size) (X : RouterState) : Prop :=
  (∃ r ∈ X.bgpBest, blk r.network = true ∧ r.isBgpRoute = true ∧ plen r ≤ dist v.val ∧
    Exportable v X r) ∧
  (∀ r ∈ X.bgpBest ++ X.main, blk r.network = true → r.isBgpRoute = true → plen r ≤ dist v.val)

def Q (v : Fin network.size) : Pr → RouterState → Prop
  | .conn => QConn v
  | .best => QBest v

/-! ## `conn` -/

theorem conn_update (v : Fin network.size) (Y : Fin network.size → RouterState) :
    QConn v (network.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_step v Y
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨fun l hl => ?_, fun c hc hb => ?_⟩
  · obtain ⟨_, _, _, _, _, c, hc, hnr, ha, hm, hf, hnet⟩ := link_facts hl
    rw [hmain]
    refine resolvable_mainRib (mem_mainRib_of_zero ?_ hnr ha hm) hf c.network.len.isLt hnet
    iterate 5 apply Array.mem_append_left
    exact hc
  · obtain ⟨hnr, ha, hm⟩ := base_dst hc hb
    rw [hmain]
    refine mem_mainRib_of_zero ?_ hnr ha hm
    iterate 5 apply Array.mem_append_left
    exact hc

/-! ## One update's BGP RIB -/

theorem bgpBlock_ok (i : Fin network.size) :
    bgpBlockB network blk U (fun _ _ => #[]) network.routers[i] = true := by
  have := blockRouterCheck_ok i
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at this
  exact this.2

/-- What an update of router `v` is made of. -/
theorem update_parts {v : Fin network.size} {Y : Fin network.size → RouterState} {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) #[] = .ok st) :
    ∃ p cands, network.routers[v].bgp = some p ∧ p.aggregates = #[] ∧
      (Bgp.ribSettings p).multipath = false ∧
      network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) #[] = .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [index_eq, states_fin] at hbgp
  obtain ⟨p, hp, hagg, hmp⟩ := bgp_some v
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨p, cands, hp, hagg, hmp, hc, heq⟩

theorem cands_fit {v : Fin network.size} {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv w (Y w)) {p : BgpProcess} (hp : network.routers[v].bgp = some p)
    {cands : Array Route}
    (hc : network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) #[] = .ok cands) :
    ∀ y ∈ cands, blk y.network = true → y ∈ U v.val := by
  have h := bgpCandidates_block hp hc (bgpBlock_ok v) (by rw [index_eq]; exact hY v) (by simp)
    (fun l _ => states_keeps hY _)
  rw [index_eq] at h
  exact fun y hy hb => h y hy hb

/-- Where a candidate for the destination comes from: redistribution or a neighbor. -/
theorem cand_from {v : Fin network.size} {Y : Fin network.size → RouterState}
    {p : BgpProcess} (hp : network.routers[v].bgp = some p) (hagg : p.aggregates = #[])
    {cands : Array Route}
    (hc : network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) #[] = .ok cands) {y : Route} (hy : y ∈ cands) :
    (∃ pol mech, ∃ x ∈ (Y v).main,
      Bgp.redistribute network.routers[v].config p pol mech x = .ok (some y)) ∨
    (∃ l ∈ network.routers[v].bgpLinks, ∃ k, network.routers[l.sender]? = some k ∧ ∃ xs,
      k.exports (network.states Y l.sender) l.session.reverse = .ok xs ∧ ∃ x ∈ xs,
        Bgp.importRoute network.routers[v].config l.session x = .ok (some y)) := by
  rcases bgpCandidates_from hc hy with h | ⟨a, ha, _⟩ | h | ⟨a, ha, _⟩ | ⟨ys, hys, hy'⟩
  · exact Or.inl h
  · rw [announcements_empty] at ha; simp at ha
  · exact Or.inr h
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy'
    rw [hagg] at ha; simp at ha

/-- A redistributed route gives a candidate of its network. -/
theorem cand_of_redistribute {v : Fin network.size} {Y : Fin network.size → RouterState}
    {p : BgpProcess} {cands : Array Route}
    (hc : network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) #[] = .ok cands)
    {name : Option String} {mech : OriginMechanism}
    (hm : (name, mech) ∈ bgpOrigination network.routers[v].config p) {pol : RoutingPolicy}
    (hpol : name.bind network.routers[v].config.routingPolicies.find? = some pol)
    {c y : Route} (hcm : c ∈ (Y v).main)
    (hred : Bgp.redistribute network.routers[v].config p pol mech c = .ok (some y)) :
    ∃ y' ∈ cands, y'.network = y.network := by
  unfold Router.bgpCandidates at hc
  obtain ⟨originated, horig, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  subst hc
  have hm' : (name, mech) ∈ (if network.routers[v].config.exportBgpFromBgpRib = true then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simpa [bgpOrigination] using hm
  obtain ⟨zs, hzs⟩ := collect_each horig hm'
  have hyo : y ∈ originated := by
    refine collect_mem horig hm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := c) (zs := #[y]) (Array.mem_toList_iff.mpr hcm)
      (by simp only [bind, Except.bind, pure, Except.pure]; erw [hred]; rfl) (by simp)
  obtain ⟨y1, hy1, hn1⟩ := localBest_exists (p := p) hyo
  obtain ⟨y2, hy2, hk⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ _) (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  refine ⟨y2, hy2, ?_⟩
  have : y2.network = y1.network := congrArg Prod.fst hk
  rw [this, hn1]

/-! ## The origin -/

theorem o12_val : o12.val = origin := rfl

theorem origin_facts :
    network.routers[o12].config.exportBgpFromBgpRib = true ∧
    (∀ x ∈ U origin, blk x.network = true → (x.nonRouting = true ∨ (x.bgp.map (·.receivedFrom)).isSome = true) →
      x.isBgpRoute = true) ∧
    (∀ x ∈ U origin, blk x.network = true → x.isBgpRoute = true →
      plen x = 0 ∧ x.bgp.map (·.receivedFrom) = some .self) ∧
    ∃ c ∈ network.routers[o12].base, blk c.network = true ∧ ∃ p, network.routers[o12].bgp = some p ∧
      ∃ name mech, (name, mech) ∈ bgpOrigination network.routers[o12].config p ∧ ∃ pol,
        name.bind network.routers[o12].config.routingPolicies.find? = some pol ∧ ∃ y,
          Bgp.redistribute network.routers[o12].config p pol mech c = .ok (some y) ∧
          blk y.network = true := by
  have h := originCheck_ok o12
  simp only [originCheck, o12_val, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, fun x hx hb hc => ?_, fun x hx hb hbgp => ?_, ?_⟩
  · have := Array.all_eq_true'.mp h2 x hx
    simp only [hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with h | h
    · simp only [Bool.or_eq_false_iff] at h
      rcases hc with hc | hc
      · rw [hc] at h; simp at h
      · rw [hc] at h; simp at h
    · exact h
  · have := Array.all_eq_true'.mp h3 x hx
    simp only [hb, hbgp, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
    exact this
  · obtain ⟨c, hc, h⟩ := Array.any_eq_true'.mp h4
    simp only [Bool.and_eq_true] at h
    obtain ⟨hb, h⟩ := h
    refine ⟨c, hc, hb, ?_⟩
    split at h
    · rename_i p hp
      obtain ⟨⟨name, mech⟩, hm, h⟩ := List.any_eq_true.mp h
      refine ⟨p, hp, name, mech, hm, ?_⟩
      split at h
      · rename_i pol hpol
        refine ⟨pol, hpol, ?_⟩
        split at h
        · rename_i y hy
          exact ⟨y, hy, h⟩
        · cases h
      · cases h
    · cases h

theorem origin_update {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w))
    (hown : QConn o12 (Y o12)) : QBest o12 (network.system.update o12 Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_step o12 Y
  rw [heq]
  have hinv := Every.ofKeeps (inv_step hY hst)
  obtain ⟨p, cands, hp, hagg, _, hc, hsel⟩ := update_parts hst
  obtain ⟨hexp, hU2, hU1, c, hcb, hcblk, p', hp', name, mech, hm, pol, hpol, y, hred, hyb⟩ :=
    origin_facts
  rw [hp] at hp'
  cases hp'
  have hcm : c ∈ (Y o12).main := hown.2 c hcb hcblk
  obtain ⟨y', hy', hyn⟩ := cand_of_redistribute hc hm hpol hcm hred
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y o12).main) (Y o12).bgp
      cands).2 := by rw [← hsel]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y o12).main) (old := (Y o12).bgp) hy'
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  rw [← hbest] at hb
  have hbblk : blk b.network = true := by rw [hbn, hyn]; exact hyb
  have hbU := cands_fit hY hp hc b hbc hbblk
  have hbgp : b.isBgpRoute = true := by
    refine hU2 b hbU hbblk ?_
    rcases cand_from hp hagg hc hbc with ⟨_, _, _, _, hr⟩ | ⟨l, hl, _, _, _, _, _, _, hi⟩
    · exact Or.inl (redistribute_nonRouting hr)
    · right
      rw [(importRoute_receivedFrom (link_facts hl).2.2.1 hi).1]
      rfl
  obtain ⟨hlen, hself⟩ := hU1 b hbU hbblk hbgp
  refine ⟨⟨b, hb, hbblk, hbgp, by rw [hlen]; exact Nat.zero_le _, ?_⟩, fun r hr hrb hrbgp => ?_⟩
  · simp only [Exportable, hself]
    simp only [beq_self_eq_true, Bool.and_true, Bool.or_eq_true]
    exact Or.inl hexp
  · have hrU : r ∈ U origin := by
      rcases Array.mem_append.mp hr with hr | hr
      · exact hinv.2.2.1 r hr hrb
      · exact hinv.1 r hr hrb
    rw [(hU1 r hrU hrb hrbgp).1]
    exact Nat.zero_le _

/-! ## The edges -/

theorem blk_iff {p : Prefix} : blk p = true ↔ p = FatTree.dst := by
  simp [blk]

theorem learned_facts {v : Fin network.size} (hv : v.val ≠ origin) {x : Route} (hx : x ∈ U v.val)
    (hb : blk x.network = true) :
    x.isBgpRoute = true ∧ (x.bgp.getD {}).weight = 0 ∧ (x.bgp.getD {}).localPreference = 100 ∧
      x.protocol = .bgp ∧ (x.bgp.getD {}).isTrackableLocal = false ∧ x.nonRouting = false ∧
      x.admin = 20 ∧ x.metric = 0 := by
  have h := learnedCheck_ok v
  simp only [learnedCheck, Bool.or_eq_true, beq_iff_eq] at h
  have h := Array.all_eq_true'.mp (h.resolve_left hv) x hx
  simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

theorem mem_carry {r k : Router} {l : BgpLink} {x e z : Route}
    (h : Bgp.exportRoute k.config l.session.reverse x = .ok (some e) ∨
      (x.isBgpRoute = false ∧ Bgp.exportMainRibRoute k.config l.session.reverse x (attrPol k) =
        .ok (some e)))
    (hi : Bgp.importRoute r.config l.session e = .ok (some z)) : z ∈ carry r k l x := by
  unfold carry
  rcases h with h | ⟨hb, h⟩
  · apply Array.mem_append_left
    simp [h, hi]
  · apply Array.mem_append_right
    simp [hb, h, hi]

theorem edge_facts {u v : Fin network.size} (he : edgeCheck u v = true) :
    dist v.val = dist u.val + 1 ∧ v.val ≠ origin ∧
    (∃ l ∈ network.routers[v].bgpLinks, l.sender = u.val) ∧
    (∀ l ∈ network.routers[v].bgpLinks, l.sender = u.val → ∀ x ∈ U u.val, blk x.network = true →
      (x.isBgpRoute = true → plen x ≤ dist u.val) →
      ∀ z ∈ carry network.routers[v] network.routers[u] l x, plen z ≤ dist v.val) ∧
    (∀ l ∈ network.routers[v].bgpLinks, l.sender = u.val → ∀ x ∈ U u.val, blk x.network = true →
      x.isBgpRoute = true → plen x ≤ dist u.val →
      ∃ e z, Bgp.exportRoute network.routers[u].config l.session.reverse x = .ok (some e) ∧
        Bgp.importRoute network.routers[v].config l.session e = .ok (some z) ∧
        plen z ≤ dist v.val ∧ z.nextHop = .ip l.session.remoteIp ∧ blk z.network = true) := by
  simp only [edgeCheck, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at he
  obtain ⟨⟨⟨hd, hvo⟩, hany⟩, hall⟩ := he
  refine ⟨hd, hvo, ?_, ?_, ?_⟩
  · obtain ⟨l, hl, h⟩ := Array.any_eq_true'.mp hany
    exact ⟨l, hl, by simpa using h⟩
  · intro l hl hlu x hx hb hshort z hz
    have h := Array.all_eq_true'.mp hall l hl
    simp only [hlu, bne_self_eq_false, Bool.false_or] at h
    have h := Array.all_eq_true'.mp h x hx
    simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    have h := h.1
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      Array.all_eq_true', decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact absurd (hshort h1) h2
    · exact h z hz
  · intro l hl hlu x hx hb hbgp hshort
    have h := Array.all_eq_true'.mp hall l hl
    simp only [hlu, bne_self_eq_false, Bool.false_or] at h
    have h := Array.all_eq_true'.mp h x hx
    simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    have h := h.2
    simp only [hbgp, Bool.true_and, decide_eq_true hshort, Bool.not_true, Bool.false_or] at h
    split at h
    · rename_i e he
      split at h
      · rename_i z hz
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        exact ⟨e, z, he, hz, h.1.1, h.1.2, h.2⟩
      · cases h
    · cases h

theorem edge_update {u v : Fin network.size} (he : edgeCheck u v = true)
    {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (hsrc : QBest u (Y u))
    (hown : QConn v (Y v)) : QBest v (network.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_step v Y
  rw [heq]
  obtain ⟨p, cands, hp, hagg, hmp, hc, hsel⟩ := update_parts hst
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
      cands).2 := by rw [← hsel]
  obtain ⟨hd, hvo, ⟨l, hl, hlu⟩, hcarry, hgo⟩ := edge_facts he
  obtain ⟨r, hrB, hrblk, hrbgp, hrlen, hrexp⟩ := hsrc.1
  have hrU : r ∈ U u.val := (Every.ofKeeps (hY u)).2.2.1 r hrB hrblk
  obtain ⟨e, z, hex, him, hzlen, hznh, hzblk⟩ := hgo l hl hlu r hrU hrblk hrbgp hrlen
  have hk : network.routers[l.sender]? = some network.routers[u] := by
    rw [hlu]; simp
  have hsu : network.states Y l.sender = Y u := by rw [hlu, states_fin]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  rw [hsu] at hxs
  obtain ⟨pu, hpu, _, _⟩ := bgp_some u
  have hkeep : (l.session.reverse.advertiseInactive ||
      (network.routers[u].config.exportBgpFromBgpRib &&
        (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r pu.clientToClientReflection l.session.reverse ||
      (Rib.ofRoutes (Y u).main).isActive r) = true := by
    simp only [Exportable, Bool.or_eq_true] at hrexp
    simp only [Bool.or_eq_true]
    rcases hrexp with h | h
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inr h
  have hexs : e ∈ xs := exports_mem_keep hxs hpu (link_facts hl).2.2.2.1 hrB hkeep hex
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp [hown.1 l hl]
  rw [← hsu] at hxs
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hexs z him hres
  have hyn : y.network = z.network := congrArg Prod.fst hyk
  have hyrf : y.bgp.map (·.receivedFrom) = z.bgp.map (·.receivedFrom) :=
    congrArg (fun k => k.2.1) hyk
  have hyblk : blk y.network = true := by rw [hyn]; exact hzblk
  -- The candidate from `u` is short.
  have hyshort : plen y ≤ dist v.val := by
    rcases cand_from hp hagg hc hy with ⟨pol, mech, x, hx, hr⟩ |
      ⟨l', hl', k', hk', xs', hxs', x', hx', hi'⟩
    · exfalso
      have hxn : y.network = x.network := redistribute_network hr
      have hxU : x ∈ U v.val := (Every.ofKeeps (hY v)).1 x hx
        (show blk x.network = true by rw [← hxn]; exact hyblk)
      have hxb := (learned_facts hvo hxU (by rw [← hxn]; exact hyblk)).1
      rw [redistribute_bgpRoute hxb] at hr
      cases hr
    · have h1 := importRoute_receivedFrom (link_facts hl').2.2.1 hi'
      have h2 := importRoute_receivedFrom (link_facts hl).2.2.1 him
      have hip : l'.session.remoteIp = l.session.remoteIp := by
        rw [h1.1, h2.1] at hyrf
        simpa using hyrf
      have hsend : l'.sender = u.val := by
        rw [(link_facts hl).2.2.2.2.1 l' hl' hip, hlu]
      have hk'' : k' = network.routers[u] := by
        rw [hsend] at hk'; simp at hk'; exact hk'.symm
      subst hk''
      have hsu' : network.states Y l'.sender = Y u := by rw [hsend, states_fin]
      rw [hsu'] at hxs'
      have hx'b : InBlock blk x' := by
        show blk x'.network = true
        rw [← h1.2]; exact hyblk
      have hgen : ∀ g ∈ l'.session.reverse.localEnd.peer.generatedRoutes,
          outsideB blk g.network = true := by
        have h := bgpBlock_ok v
        simp only [bgpBlockB, Bool.and_eq_true, Array.all_eq_true'] at h
        have h := h.2 l' hl'
        rw [hk'] at h
        simp only [Bool.and_eq_true, Array.all_eq_true'] at h
        exact h.1.2
      obtain ⟨x, hx, hxb, hxe⟩ := exports_inBlock (U := (Y u).bgpBest ++ (Y u).main) hxs'
        (fun y hy _ => Array.mem_append_left _ hy) (fun y hy _ => Array.mem_append_right _ hy)
        (link_facts hl').2.2.2.1 hgen hx' hx'b
      have hxU : x ∈ U u.val := by
        rcases Array.mem_append.mp hx with hx | hx
        · exact (Every.ofKeeps (hY u)).2.2.1 x hx hxb
        · exact (Every.ofKeeps (hY u)).1 x hx hxb
      refine hcarry l' hl' hsend x hxU hxb (fun hb => hsrc.2 x hx hxb hb) y ?_
      exact mem_carry hxe hi'
  -- Shorter routes win.
  have hdst : y.network = FatTree.dst := blk_iff.mp hyblk
  have hall := selectBgp_dominant (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main)
    (old := (Y v).bgp) (S := fun s => plen s ≤ dist v.val) ⟨y, hy, hdst, hyshort⟩
    (fun c hc' hcn hcS s hs hsn hsS igp arr => by
      have hcU := cands_fit hY hp hc c hc' (blk_iff.mpr hcn)
      have hsU := cands_fit hY hp hc s hs (blk_iff.mpr hsn)
      obtain ⟨_, hcw, hcl, hcp, hct, _⟩ := learned_facts hvo hcU (blk_iff.mpr hcn)
      obtain ⟨_, hsw, hsl, hsp, hst', _⟩ := learned_facts hvo hsU (blk_iff.mpr hsn)
      have hcS' : ¬ plen c ≤ dist v.val := hcS
      have hsS' : plen s ≤ dist v.val := hsS
      have hlt : plen s < plen c := by omega
      have := prefCmp_shorter (c := c) (s := s) (by rw [hcw, hsw]) (by rw [hcl, hsl])
        (by rw [hcp, hsp]) hlt
      exact Bgp.beats_of_prefCmp _ hst' hct this.1 this.2 igp arr)
  rw [← hbest] at hall
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  rw [← hbest] at hb
  have hbblk : blk b.network = true := by rw [hbn]; exact hyblk
  have hbU := cands_fit hY hp hc b hbc hbblk
  obtain ⟨hbbgp, _, _, _, _, hbnr, hba, hbm⟩ := learned_facts hvo hbU hbblk
  -- The main RIB: what it is offered in the block is the BGP RIB's best paths.
  obtain ⟨others, hothers, hmain⟩ := step_main_block (U := U) (menu := fun _ _ => #[]) hst
    (blockRouterCheck_ok v) (base_outside hvo) (states_keeps hY _)
    (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
  erw [hp] at hmain
  simp only [exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
  have hmainB : ∀ x ∈ st.main, blk x.network = true → x ∈ st.bgpBest := by
    intro x hx hxb
    rw [hmain] at hx
    rcases Array.mem_append.mp (mem_mainRib hx) with hx | hx
    · exact absurd hxb (hothers x hx)
    · exact (Array.mem_filter.mp hx).1
  have hshort : ∀ x ∈ st.bgpBest, blk x.network = true → plen x ≤ dist v.val :=
    fun x hx hxb => hall x hx (blk_iff.mp hxb)
  refine ⟨⟨b, hb, hbblk, hbbgp, hshort b hb hbblk, ?_⟩, fun x hx hxb _ => ?_⟩
  · have hbm' : b ∈ mainRib (others ++ st.bgpBest.filter (!·.nonRouting)) := by
      refine mem_mainRib_of_same (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩))
        hbnr fun y' hy' hyn' _ => ?_
      rcases Array.mem_append.mp hy' with hy' | hy'
      · exact absurd (show blk y'.network = true by rw [hyn']; exact hbblk) (hothers y' hy')
      · have hy'b := (Array.mem_filter.mp hy').1
        have hy'blk : blk y'.network = true := by rw [hyn']; exact hbblk
        have hy'U := cands_fit hY hp hc y' (mem_selectBgp (Or.inr (hbest ▸ hy'b))) hy'blk
        obtain ⟨_, _, _, _, _, _, ha', hm'⟩ := learned_facts hvo hy'U hy'blk
        exact ⟨by rw [ha', hba], by rw [hm', hbm]⟩
    simp only [Exportable, Bool.or_eq_true]
    right
    rw [hmain]
    exact isActive_mainRib hbm'
  · rcases Array.mem_append.mp hx with hx | hx
    · exact hshort x hx hxb
    · exact hshort x (hmainB x hx hxb) hxb

end FatTree.Plain.K4.Sol
