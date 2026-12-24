import experiments.fattree.runs.trial.Data

/-!
# The verification conditions of the CB-graph

Proved from the computed checks of `Data.lean`, taken here as hypotheses (`Checks.lean`
evaluates them).
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree Reasoning

abbrev N : Network := network

theorem rtr_eq (i : Fin N.size) : rtr i.val = N.routers[i] := by
  unfold rtr
  exact getElem!_pos network.routers i.val i.isLt

/-- Membership in a left-nested append. -/
macro "mem_app" : tactic => `(tactic| repeat (first | assumption | apply Array.mem_append_left))

/-- The invariant: every route for the destination is one of `U v`, and every route can be
used for forwarding. -/
def Inv (v : Fin N.size) (x : RouterState) : Prop := KeepsBlock blk (U v.val) x ∧ AllFwd x

theorem keeps_main {U' : Array Route} {x : RouterState} (h : KeepsBlock blk U' x) :
    ∀ y ∈ x.main, blk y.network = true → y ∈ U' :=
  fun y hy hb => h.1 y (by mem_app) hb

theorem keeps_best {U' : Array Route} {x : RouterState} (h : KeepsBlock blk U' x) :
    ∀ y ∈ x.bgpBest, blk y.network = true → y ∈ U' :=
  fun y hy hb => h.1 y (Array.mem_append_right _ hy) hb

theorem nonRouting_of_mainRib {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_bestBy hy)).2
  simpa using this

theorem mainRib_has {rs main : Array Route} (hmain : main = mainRib rs) {b : Route} (hb : b ∈ rs)
    (hnr : b.nonRouting = false) : ∃ m ∈ main, m ∈ mainRib rs ∧ m.network = b.network := by
  subst hmain
  obtain ⟨m, hm, hmnet⟩ := mainRib_nonempty (p := b.network) ⟨b, hb, rfl, hnr⟩
  exact ⟨m, hm, hm, hmnet⟩

theorem blk_iff {p : Prefix} : blk p = true ↔ p = dst := by
  simp [blk]

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, RouterState.routes, Every]

theorem inv_empty (v : Fin N.size) : Inv v {} := ⟨keepsBlock_empty, allFwd_empty⟩


/-! ## Generic facts -/

/-- `exports_mem`, for any best path the router keeps for export (`Router.exportPairs`). -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s ||
      (Rib.ofRoutes ks.main).isActive r) = true) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · rw [if_pos hkeep]
      simp [he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl


theorem foldl_net {f : Array Route → Route → Array Route}
    (h1 : ∀ acc a, ∃ y ∈ f acc a, y.network = a.network)
    (h2 : ∀ acc a, ∀ y ∈ acc, ∃ y' ∈ f acc a, y'.network = y.network) :
    ∀ (l : List Route) (acc : Array Route) {x : Route}, (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil => intro acc x h; simpa using h
  | cons a as ih =>
    intro acc x h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (h1 acc x)
      · exact Or.inl h
    · obtain ⟨y', hy', hn⟩ := h2 acc a y hy
      exact Or.inr ⟨y', hy', hn.trans hyx⟩

/-- `localBest` keeps a route for every network it is offered one for. -/
theorem localBest_net (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_net ?_ ?_ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  · intro acc a
    dsimp only
    split
    · exact ⟨a, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hP, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hP
      split
      · exact ⟨a, by simpa [Array.set!] using Array.mem_setIfInBounds hlt, rfl⟩
      · exact ⟨acc[i], Array.getElem_mem hlt, hP.1⟩
  · intro acc a y hy
    dsimp only
    split
    · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hP, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hP
      split
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
        by_cases hij : i = j
        · subst hij
          exact ⟨a, by simpa [Array.set!] using Array.mem_setIfInBounds hlt, hP.1.symm⟩
        · refine ⟨acc[j], ?_, rfl⟩
          have := Array.getElem_setIfInBounds (xs := acc) (i := i) (a := a) hj
          rw [if_neg hij] at this
          rw [← this]
          simp only [Array.set!]
          exact Array.getElem_mem _
      · exact ⟨y, hy, rfl⟩


/-- A route the router redistributes gives a candidate from the same source, which is itself
a redistributed route of the same network (`localBest` may keep another one). -/
theorem bgpCandidates_local {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x y : Route}
    (hx : x ∈ old.main) (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ y'', (∃ name' mech' pol', (name', mech') ∈ bgpOrigination r.config p ∧
      name'.bind r.config.routingPolicies.find? = some pol' ∧
      ∃ x' ∈ old.main, Bgp.redistribute r.config p pol' mech' x' = .ok (some y'')) ∧
      y''.network = y.network ∧ ∃ y' ∈ cands, sourceKey y' = sourceKey y'' := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    unfold bgpOrigination at hm; exact hm
  obtain ⟨zs, hzs⟩ := collect_each horig hm'
  have hyz : y ∈ zs := by
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  have hyo : y ∈ originated := collect_mem horig hm' hzs hyz
  obtain ⟨y'', hy'', hnet⟩ := localBest_net p hyo
  refine ⟨y'', ?_, hnet, ?_⟩
  · obtain ⟨⟨name', mech'⟩, hmem, zs', hzs', hy'⟩ := mem_collect horig (mem_localBest hy'')
    simp only [] at hzs'
    split at hzs'
    · simp [pure, Except.pure] at hzs'; subst hzs'; simp at hy'
    · rename_i pol' hpol'
      obtain ⟨x', hx', ws, hws, hy'⟩ := mem_collect hzs' hy'
      exact ⟨name', mech', pol', by unfold bgpOrigination; exact hmem, hpol', x',
        Array.mem_toList_iff.mp hx', mem_ret_toArray hws hy'⟩
  · exact evictSameSource_source (Array.mem_append_left _ (Array.mem_append_left _ hy''))

theorem mem_sendOver {r k : Router} {l : BgpLink} {x y e : Route}
    (h : Bgp.exportRoute k.config l.session.reverse x = .ok (some e) ∨
      (x.isBgpRoute = false ∧ Bgp.exportMainRibRoute k.config l.session.reverse x (fun g =>
        (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
          gr.attributePolicy.bind k.config.routingPolicies.find?) = .ok (some e)))
    (hi : Bgp.importRoute r.config l.session e = .ok (some y)) : y ∈ sendOver r k l x := by
  unfold sendOver
  rcases h with h | ⟨hb, h⟩
  · simp only [h, hi]
    exact Array.mem_append_left _ (by simp)
  · simp only [hb, h, hi]
    exact Array.mem_append_right _ (by simp)

section
variable (hR : ∀ i : Fin N.size, routerOk i.val = true)

include hR in
theorem routerOk_parts (i : Fin N.size) :
    N.routers[i].index = i.val ∧ fwdRouterB N.routers[i] = true ∧
    N.blockRouterCheck blk U menu0 N.routers[i] = true ∧
    N.routers[i].announcements = #[] ∧ N.routers[i].externalPeers = #[] ∧
    (∃ p, N.routers[i].bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
      p.aggregates = #[]) ∧
    N.routers[i].config.exportBgpFromBgpRib = true ∧
    (∀ l ∈ N.routers[i].bgpLinks, l.sender < N.size ∧ l.sender ≠ i.val ∧
      l.session.reverse.additionalPaths = false ∧
      l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
      ∃ p, (rtr l.sender).bgp = some p) ∧
    (∀ ip ∈ nhs i.val, ∃ b ∈ N.routers[i].base, b.nonRouting = false ∧
      b.network = Prefix.make ip b.network.len) := by
  have h := hR i
  simp only [routerOk, rtr_eq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hidx, hfwd⟩, hblk⟩, hann⟩, hext⟩, hbgp⟩, hexp⟩, hlinks⟩, hnhs⟩ := h
  refine ⟨hidx, hfwd, hblk, by simpa using hann, by simpa using hext, ?_, hexp, ?_, ?_⟩
  · revert hbgp
    split
    · rename_i p hp
      intro h
      simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at h
      exact ⟨p, hp, h.1, h.2⟩
    · intro h; cases h
  · intro l hl
    simp only [Array.all_eq_true'] at hlinks
    have := hlinks l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
      Array.isEmpty_iff] at this
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
    refine ⟨h1, h2, h3, h4, ?_⟩
    revert h5
    split
    · rename_i p hp; intro _; exact ⟨p, hp⟩
    · intro h; cases h
  · intro ip hip
    simp only [Array.all_eq_true'] at hnhs
    have := hnhs ip hip
    simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    obtain ⟨b, hb, h1, h2⟩ := this
    exact ⟨b, hb, h1, h2⟩

theorem states_keeps {Y : N.system.States} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) := by
  by_cases h : k < N.size
  · have e : N.states Y k = Y ⟨k, h⟩ := by simp [Network.states, h]; rfl
    rw [e]; exact (hY _).1
  · have e : N.states Y k = {} := by simp [Network.states, h]
    rw [e]; exact keepsBlock_empty

theorem states_fwd {Y : N.system.States} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    AllFwd (N.states Y k) := by
  by_cases h : k < N.size
  · have e : N.states Y k = Y ⟨k, h⟩ := by simp [Network.states, h]; rfl
    rw [e]; exact (hY _).2
  · have e : N.states Y k = {} := by simp [Network.states, h]
    rw [e]; exact allFwd_empty

theorem states_fin (Y : N.system.States) (i : Fin N.size) : N.states Y i.val = Y i := by
  simp [Network.states, i.isLt]; rfl

variable (hS : N.stepCheck = true)

include hR hS in
/-- An update succeeds, and its result satisfies the invariant. -/
theorem update_step (v : Fin N.size) (Y : N.system.States) (x : Input) (hx : Quiet N v x)
    (hY : ∀ w, Inv w (Y w)) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update v Y x = st ∧
      Inv v st := by
  have hx' : x = #[] := hx
  subst hx'
  obtain ⟨st, hst, heq⟩ := update_ok N hS v Y #[] (by simp)
  obtain ⟨hidx, hfwd, hblk, -⟩ := routerOk_parts hR v
  refine ⟨st, hst, heq, ?_, ?_⟩
  · have := step_block (menu := menu0) hst hblk (by rw [hidx]; exact states_keeps hY _)
      (by simp) (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
      (fun l _ => states_keeps hY _)
    rwa [hidx] at this
  · exact step_fwd hst hfwd (states_fwd hY) (by simp)

include hR hS in
theorem inv_update (v : Fin N.size) (Y : N.system.States) (x : Input) (hx : Quiet N v x)
    (hY : ∀ w, Inv w (Y w)) : Inv v (N.system.update v Y x) := by
  obtain ⟨st, _, heq, hinv⟩ := update_step hR hS v Y x hx hY
  rw [heq]; exact hinv



theorem originOk_parts (h : originOk = true) :
    org < N.size ∧ c0 ∈ (rtr org).base ∧ c0.nonRouting = false ∧ c0.isBgpRoute = false ∧
    blk c0.network = true ∧ r0.nonRouting = true ∧ r0.isBgpRoute = true ∧ blk r0.network = true ∧
    r0.bgp.map (·.receivedFrom) = some .self ∧ (∀ u ∈ U org, u = c0 ∨ u = r0) ∧
    (∀ u ∈ U org, u ∈ G org) ∧
    (∀ p, (rtr org).bgp = some p → ∀ name mech, (name, mech) ∈ bgpOrigination (rtr org).config p →
      ∀ pol, name.bind (rtr org).config.routingPolicies.find? = some pol → ∀ y,
        Bgp.redistribute (rtr org).config p pol mech c0 = .ok (some y) → y = r0) ∧
    (∃ p, (rtr org).bgp = some p ∧ ∃ name mech, (name, mech) ∈ bgpOrigination (rtr org).config p ∧
      ∃ pol, name.bind (rtr org).config.routingPolicies.find? = some pol ∧
        Bgp.redistribute (rtr org).config p pol mech c0 = .ok (some r0)) ∧
    trackable c0 = false ∧ Bgp.prefCmp c0 r0 < 0 ∧ Bgp.prefCmp r0 c0 > 0 ∧
    sourceKey c0 ≠ sourceKey r0 := by
  simp only [originOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Array.contains_iff_mem, beq_iff_eq, Array.all_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ?_, h13, h14, h15, h16⟩
  · revert h12
    split
    · rename_i p hp
      intro h q hq name mech hm pol hpol y hy
      rw [hp] at hq; cases hq
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      have := h.2 (name, mech) hm
      simp only [hpol, hy, beq_iff_eq] at this
      exact this
    · intro h; cases h
  revert h12
  split
  · rename_i p hp
    intro h
    simp only [Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨⟨⟨name, mech⟩, hm, h⟩, -⟩ := h
    refine ⟨p, hp, name, mech, hm, ?_⟩
    revert h
    split
    · rename_i pol hpol
      split
      · rename_i y hy
        intro h
        simp only [beq_iff_eq] at h
        subst h
        exact ⟨pol, hpol, hy⟩
      · intro h; cases h
    · intro h; cases h
  · intro h; cases h

/-! ## The `base` predicate -/

theorem resolvable_of_mem {rs : Array Route} {b : Route} (hb : b ∈ rs) (hnr : b.nonRouting = false)
    (hfwd : Every Fwd (mainRib rs)) {ip : Ip} (hnet : b.network = Prefix.make ip b.network.len) :
    Bgp.resolvable (Rib.ofRoutes (mainRib rs)) ip = true := by
  obtain ⟨m, hm, hmnet⟩ := mainRib_nonempty (p := b.network) ⟨b, hb, rfl, hnr⟩
  exact resolvable_mainRib hm (hfwd m hm) b.network.len.isLt (by rw [hmnet]; exact hnet)

/-- Router `v`'s next hops resolve, and the origin holds its connected route. -/
def QBase (v : Fin N.size) (x : RouterState) : Prop :=
  (∀ ip ∈ nhs v.val, Bgp.resolvable (Rib.ofRoutes x.main) ip = true) ∧
  (v.val = org → c0 ∈ x.main)

include hR hS in
theorem base_update (v : Fin N.size) (Y : N.system.States) (x : Input) (hx : Quiet N v x)
    (hY : ∀ w, Inv w (Y w)) (horg : originOk = true) : QBase v (N.system.update v Y x) := by
  obtain ⟨st, hst, heq, hinv⟩ := update_step hR hS v Y x hx hY
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, hnhs⟩ := routerOk_parts hR v
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨fun ip hip => ?_, fun hv => ?_⟩
  · obtain ⟨b, hb, hbnr, hbnet⟩ := hnhs ip hip
    have hf := hinv.2.tables.1
    rw [hmain] at hf ⊢
    exact resolvable_of_mem (by mem_app) hbnr hf hbnet
  · obtain ⟨_, hc0, hc0nr, _, hc0b, hr0nr, _⟩ := originOk_parts horg
    have hc0' : c0 ∈ N.routers[v].base := by rw [← rtr_eq, hv]; exact hc0
    have hU := hinv.1
    rw [hv] at hU
    obtain ⟨m, hm', hm, hmnet⟩ := mainRib_has hmain (by mem_app) hc0nr
    have hmb : blk m.network = true := (congrArg blk hmnet).trans hc0b
    have hmU := keeps_main hU m hm' hmb
    have hmnr := nonRouting_of_mainRib hm
    rcases (originOk_parts horg).2.2.2.2.2.2.2.2.2.1 m hmU with rfl | rfl
    · exact hm'
    · rw [hr0nr] at hmnr; cases hmnr


/-! ## The `route` predicate -/

theorem edgeOk_parts {v : Nat} (h : edgeOk v = true) :
    parent v < N.size ∧ parent v ≠ v ∧
    (∀ b ∈ (rtr v).base, blk b.network = false) ∧
    (∀ u ∈ U v, blk u.network = true ∧ u.isBgpRoute = true) ∧
    (∀ g ∈ G v, blk g.network = true ∧ g.isBgpRoute = true ∧ g.nonRouting = false) ∧
    (∀ c ∈ U v, c ∈ G v ∨ ∀ s ∈ G v, trackable c = false ∧ trackable s = false ∧
      Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0) ∧
    (∃ l ∈ (rtr v).bgpLinks, l.sender = parent v) ∧
    (∀ l ∈ (rtr v).bgpLinks, l.sender = parent v →
      (∀ y ∈ G (parent v), ∀ z ∈ sendOver (rtr v) (rtr (parent v)) l y, z ∈ G v) ∧
      (∀ y ∈ G (parent v), y.isBgpRoute = true → ∃ z, expImp (rtr v) (rtr (parent v)) l y = some z ∧
        z ∈ G v ∧ nhOk v z = true ∧ z.bgp.map (·.receivedFrom) = RF v)) ∧
    (∀ l ∈ (rtr v).bgpLinks, l.sender ≠ parent v → ∀ x ∈ U l.sender,
      ∀ y ∈ sendOver (rtr v) (rtr l.sender) l x, y.bgp.map (·.receivedFrom) ≠ RF v) := by
  simp only [edgeOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Array.all_eq_true', Array.any_eq_true', Bool.or_eq_true, Bool.not_eq_true',
    Array.contains_iff_mem, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h9⟩, h10⟩ := h
  refine ⟨h1, h2, h3, fun u hu => h4 u hu, fun g hg => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨⟨a, b⟩, c⟩ := h5 g hg; exact ⟨a, b, c⟩
  · intro c hc
    rcases h6 c hc with h | h
    · exact Or.inl h
    · exact Or.inr fun s hs => by obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h s hs; exact ⟨a, b, c, d⟩
  · obtain ⟨l, hl, hs⟩ := h7; exact ⟨l, hl, hs⟩
  · intro l hl hs
    rcases h9 l hl with h | ⟨ha, hb⟩
    · exact absurd hs h
    · refine ⟨ha, fun y hy hyb => ?_⟩
      have := hb y hy
      rcases this with h | h
      · rw [hyb] at h; cases h
      · revert h
        split
        · rename_i z hz
          intro h
          simp only [Bool.and_eq_true, decide_eq_true_eq, Array.contains_iff_mem] at h
          exact ⟨z, hz, h.1.1, h.1.2, h.2⟩
        · intro h; cases h
  · intro l hl hs x hx y hy
    rcases h10 l hl with h | h
    · exact absurd h hs
    · exact h x hx y hy

/-- Router `v` holds, for the destination, only shortest routes in its best paths and main RIB,
and has a best path for it that it advertises. -/
def QRoute (v : Fin N.size) (x : RouterState) : Prop :=
  Every (Fits blk (G v.val)) x.bgpBest ∧ Every (Fits blk (G v.val)) x.main ∧
  ∃ y ∈ x.bgpBest, y.network = dst ∧ y.isBgpRoute = true ∧
    ((y.bgp.map (·.receivedFrom)) = some .self ∨ (Rib.ofRoutes x.main).isActive y = true)


theorem getElem?_rtr {k : Nat} (hk : k < N.size) : N.routers[k]? = some (rtr k) := by
  rw [Array.getElem?_eq_getElem hk, rtr_eq ⟨k, hk⟩]; rfl

theorem bgpBlock_of {r : Router} (h : N.blockRouterCheck blk U menu0 r = true) :
    bgpBlockB N blk U menu0 r = true := by
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at h
  exact h.2

variable (hE : ∀ i : Fin N.size, i.val ≠ org → edgeOk i.val = true)

include hR hS hE in
/-- **The CB-edge** from the parent of `v` to `v`. -/
theorem edge_update (v s : Fin N.size) (hv : v.val ≠ org) (hs : s.val = parent v.val)
    (Y : N.system.States) (x : Input) (hx : Quiet N v x) (hY : ∀ w, Inv w (Y w))
    (hQs : QRoute s (Y s)) (hQb : QBase v (Y v)) : QRoute v (N.system.update v Y x) := by
  obtain ⟨st, hst, heq, hinv⟩ := update_step hR hS v Y x hx hY
  rw [heq]
  obtain ⟨hidx, _, hblk, hann, hext, ⟨p, hp, hmulti, hagg⟩, _, hlinks, _⟩ := routerOk_parts hR v
  obtain ⟨_, _, hbase, hUv, hGv, hdom, ⟨l, hl, hls⟩, hpar, hoth⟩ := edgeOk_parts (hE v hv)
  rw [rtr_eq] at hbase hl hpar hoth
  have hold : KeepsBlock blk (U N.routers[v].index) (N.states Y N.routers[v].index) := by
    rw [hidx]; exact states_keeps hY _
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  have hfits : Every (Fits blk (U v.val)) cands := by
    have := bgpCandidates_block hp hcands (bgpBlock_of hblk) hold (by simp)
      (fun l _ => states_keeps hY _)
    rwa [hidx] at this
  -- The parent's advertised route, and what `v` imports of it.
  obtain ⟨hsBest, hsMain, y0, hy0, hy0net, hy0bgp, hy0keep⟩ := hQs
  have hy0G : y0 ∈ G (parent v.val) := by
    rw [← hs]; exact hsBest y0 hy0 (by simp [InBlock, blk, hy0net])
  obtain ⟨hlpar, hlz⟩ := hpar l hl hls
  obtain ⟨z, hz, hzG, hznh, hzrf⟩ := hlz y0 hy0G hy0bgp
  have hls' : l.sender = s.val := hls.trans hs.symm
  obtain ⟨hlsz, _, hladd, hlgen, -⟩ := hlinks l hl
  have hk : N.routers[l.sender]? = some N.routers[s] := by
    rw [getElem?_rtr hlsz, hls', rtr_eq]
  obtain ⟨_, _, _, _, _, ⟨ps, hps, _⟩, hsexp, _⟩ := routerOk_parts hR s
  unfold expImp at hz
  rw [← hs, rtr_eq] at hz
  split at hz
  case h_2 => cases hz
  rename_i e he
  split at hz
  case h_2 => cases hz
  rename_i z' hi
  cases hz
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hy0' : y0 ∈ (N.states Y l.sender).bgpBest := by rw [hls', states_fin]; exact hy0
  have hexp : e ∈ xs := by
    refine exports_mem' hxs hps hladd hy0' ?_ he
    rcases hy0keep with h | h
    · simp [h]
      exact Or.inl (Or.inl (Or.inr hsexp))
    · rw [hls', states_fin]; simp [h]
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    unfold resolvedIn
    unfold nhOk at hznh
    split
    · rename_i nh hnh
      rw [hnh] at hznh
      simp only [Array.contains_iff_mem] at hznh
      rw [hidx, states_fin]
      simp [hQb.1 nh hznh]
    · rfl
  obtain ⟨y, hy, hyz⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hexp z hi hres
  have hznet : z.network = dst := blk_iff.mp (hGv z hzG).1
  have hynet : y.network = dst := by
    have := congrArg Prod.fst hyz; simpa [sourceKey, hznet] using this
  have hyrf : y.bgp.map (·.receivedFrom) = RF v.val := by
    have := congrArg (fun k => k.2.1) hyz; simpa [sourceKey, hzrf] using this
  -- The candidate from the parent is a shortest route.
  have hyG : y ∈ G v.val := by
    rcases bgpCandidates_from hcands hy with
      ⟨pol, mech, x', hx', hred⟩ | ⟨a, ha, _⟩ | ⟨l', hl', k', hk', xs', hxs', x', hx', hi'⟩ |
      ⟨a, ha, _⟩ | ⟨ys, hys, hyys⟩
    · exfalso
      have hxnet : x'.network = dst := (redistribute_network hred).symm.trans hynet
      have hxU := keeps_main hold x' hx' (by simp [blk, hxnet])
      rw [hidx] at hxU
      rw [redistribute_bgpRoute (hUv x' hxU).2] at hred
      cases hred
    · rw [hann] at ha; simp at ha
    · obtain ⟨hl'z, _, hl'add, hl'gen, -⟩ := hlinks l' hl'
      rw [getElem?_rtr hl'z] at hk'
      cases hk'
      have hx'net : x'.network = dst := (importRoute_network hi').1.symm.trans hynet
      by_cases hl's : l'.sender = parent v.val
      · have hw : l'.sender = s.val := hl's.trans hs.symm
        obtain ⟨x'', hx''G, _, hx''⟩ := exports_inBlock (U := G (parent v.val)) hxs'
          (by rw [hw, states_fin, ← hs]; exact hsBest)
          (by rw [hw, states_fin, ← hs]; exact hsMain)
          hl'add (by simp [hl'gen]) hx' (by simp [InBlock, blk, hx'net])
        rw [hl's] at hx''
        exact (hpar l' hl' hl's).1 x'' hx''G y (mem_sendOver hx'' hi')
      · obtain ⟨x'', hx''U, _, hx''⟩ := exports_inBlock (U := U l'.sender) hxs'
          (Every.ofKeeps (states_keeps hY _)).2.2.1
          (Every.ofKeeps (states_keeps hY _)).1
          hl'add (by simp [hl'gen]) hx' (by simp [InBlock, blk, hx'net])
        exact absurd hyrf (hoth l' hl' hl's x'' hx''U y (mem_sendOver hx'' hi'))
    · simp at ha
    · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hyys
      rw [hagg] at ha; simp at ha
  -- The shortest routes win.
  have hbest := congrArg Prod.snd hsel
  simp only at hbest
  have hdomG : ∀ y' ∈ st.bgpBest, y'.network = dst → y' ∈ G v.val := by
    rw [hbest]
    refine selectBgp_dominant (S := fun y => y ∈ G v.val) ⟨y, hy, hynet, hyG⟩ ?_
    intro c hc hcnet hcG s' _ _ hs'G igp arr
    have hcU : c ∈ U v.val := hfits c hc (by simp [InBlock, blk, hcnet])
    rcases hdom c hcU with h | h
    · exact absurd h hcG
    · obtain ⟨h1, h2, h3, h4⟩ := h s' hs'G
      exact Bgp.beats_of_prefCmp _ h2 h1 h3 h4 igp arr
  have hfitsBest : Every (Fits blk (G v.val)) st.bgpBest :=
    fun y' hy' hb => hdomG y' hy' (blk_iff.mp hb)
  obtain ⟨b, hb, hbnet⟩ : ∃ b ∈ st.bgpBest, b.network = y.network := by
    rw [hbest]; exact selectBgp_nonempty hy
  -- The main RIB takes its routes for the destination from the best paths.
  obtain ⟨others, hothers, hmain⟩ := step_main_block hst hblk
    (by
      simp only [Array.all_eq_true', outsideB, Bool.not_eq_true']
      intro b hb; exact hbase b hb)
    hold (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
  simp only [hp, exposed, hmulti, Bool.not_false, ↓reduceIte] at hmain
  have hmainG : ∀ m ∈ st.main, blk m.network = true → m ∈ st.bgpBest := by
    intro m hm hmb
    rw [hmain] at hm
    rcases Array.mem_append.mp (mem_mainRib hm) with h | h
    · exact absurd hmb (hothers m h)
    · exact (Array.mem_filter.mp h).1
  refine ⟨hfitsBest, fun m hm hmb => hfitsBest m (hmainG m hm hmb) hmb, ?_⟩
  have hbdst : b.network = dst := hbnet.trans hynet
  have hbG := hdomG b hb hbdst
  obtain ⟨_, _, hbnr⟩ := hGv b hbG
  obtain ⟨m, hm, hmr, hmnet⟩ := mainRib_has hmain
    (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩)) hbnr
  have hmdst : m.network = dst := hmnet.trans hbdst
  have hmb : blk m.network = true := blk_iff.mpr hmdst
  have hmBest := hmainG m hm hmb
  refine ⟨m, hmBest, hmdst, (hGv m (hdomG m hmBest hmdst)).2.1, Or.inr ?_⟩
  rw [hmain]
  exact isActive_mainRib hmr


include hR hS in
/-- **The CB-root** of `route` at the origin. -/
theorem origin_update (v : Fin N.size) (hv : v.val = org) (Y : N.system.States) (x : Input)
    (hx : Quiet N v x) (hY : ∀ w, Inv w (Y w)) (hQb : QBase v (Y v)) (horg : originOk = true) :
    QRoute v (N.system.update v Y x) := by
  obtain ⟨st, hst, heq, hinv⟩ := update_step hR hS v Y x hx hY
  rw [heq]
  obtain ⟨hidx, _, hblk, _, _, ⟨p, hp, _, _⟩, _, _, _⟩ := routerOk_parts hR v
  obtain ⟨_, _, _, _, hc0b, _, hr0bgp, hr0b, hr0rf, hUorg, hUG, hall,
    ⟨p', hp', name, mech, hm, pol, hpol, hred⟩, hc0tr, hcmp1, hcmp2, hkey⟩ := originOk_parts horg
  have hrv : rtr org = N.routers[v] := by rw [← hv, rtr_eq]
  rw [hrv] at hp' hm hpol hred hall
  rw [hp] at hp'; cases hp'
  have hold : KeepsBlock blk (U N.routers[v].index) (N.states Y N.routers[v].index) := by
    rw [hidx]; exact states_keeps hY _
  have hUv : ∀ u ∈ U v.val, u = c0 ∨ u = r0 := by rw [hv]; exact hUorg
  have hUGv : ∀ u ∈ U v.val, u ∈ G v.val := by rw [hv]; exact hUG
  refine ⟨fun y hy hb => hUGv y (keeps_best hinv.1 y hy hb),
    fun y hy hb => hUGv y (keeps_main hinv.1 y hy hb), ?_⟩
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  have hfits : Every (Fits blk (U v.val)) cands := by
    have := bgpCandidates_block hp hcands (bgpBlock_of hblk) hold (by simp)
      (fun l _ => states_keeps hY _)
    rwa [hidx] at this
  -- The origin redistributes its connected route.
  have hc0m : c0 ∈ (N.states Y N.routers[v].index).main := by
    rw [hidx, states_fin]; exact hQb.2 hv
  obtain ⟨y'', ⟨name', mech', pol', hm', hpol', x', hx', hred'⟩, hy''net, y', hy', hkey'⟩ :=
    bgpCandidates_local hcands hm hpol hc0m hred
  have hy''r0 : y'' = r0 := by
    have hx'net : x'.network = dst :=
      (redistribute_network hred').symm.trans (hy''net.trans (blk_iff.mp hr0b))
    have hx'U := keeps_main hold x' hx' (blk_iff.mpr hx'net)
    rw [hidx] at hx'U
    rcases hUv x' hx'U with rfl | rfl
    · exact hall p hp name' mech' hm' pol' hpol' y'' hred'
    · rw [redistribute_bgpRoute hr0bgp] at hred'; cases hred'
  have hr0c : r0 ∈ cands := by
    subst hy''r0
    have hy'net : y'.network = dst := by
      have := congrArg Prod.fst hkey'; simpa [sourceKey, blk_iff.mp hr0b] using this
    rcases hUv y' (hfits y' hy' (blk_iff.mpr hy'net)) with rfl | rfl
    · exact absurd hkey' hkey
    · exact hy'
  have hbest := congrArg Prod.snd hsel
  simp only at hbest
  have hdom : ∀ y ∈ st.bgpBest, y.network = dst → y = r0 := by
    rw [hbest]
    refine selectBgp_dominant (S := fun y => y = r0) ⟨r0, hr0c, blk_iff.mp hr0b, rfl⟩ ?_
    intro c hc hcnet hcr s' _ _ hs' igp arr
    subst hs'
    rcases hUv c (hfits c hc (blk_iff.mpr hcnet)) with rfl | rfl
    · refine ⟨?_, ?_⟩
      · rw [Bgp.comparePreference_eq_prefCmp _ _ _ _ _ (by simp [trackable] at hc0tr; simp [hc0tr])
          (by omega)]
        exact hcmp1
      · rw [Bgp.comparePreference_eq_prefCmp _ _ _ _ _ (by simp [trackable] at hc0tr; simp [hc0tr])
          (by omega)]
        exact hcmp2
    · exact absurd rfl hcr
  obtain ⟨b, hb, hbnet⟩ : ∃ b ∈ st.bgpBest, b.network = r0.network := by
    rw [hbest]; exact selectBgp_nonempty hr0c
  have hbr0 := hdom b hb (hbnet.trans (blk_iff.mp hr0b))
  subst hbr0
  exact ⟨r0, hb, blk_iff.mp hr0b, hr0bgp, Or.inl hr0rf⟩

end

end FatTree.Plain.K4.Sol
