import experiments.fattree.runs.trial.Compute

/-!
# The CB-graph of the fat tree with 4 pods, policy `irregular`

The verification conditions of the CB-graph whose data `Compute.lean` computes.
-/

namespace FatTree.Irregular.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

/-! ## Checks, by evaluation -/

theorem blk1_ok : network.routers.all (network.blockRouterCheck blk U1 (fun _ _ => #[])) = true := by
  native_decide

theorem blk2_ok : network.routers.all (network.blockRouterCheck blk2 U2 (fun _ _ => #[])) = true := by
  native_decide

theorem step_ok' : network.stepCheck = true := by native_decide

theorem routerFacts : routerFactsB = true := by native_decide

theorem originFacts : originFactsB = true := by native_decide

theorem valleyAll : valleyAllB = true := by native_decide

theorem edges_ne : edges.all (fun e => e.src != e.dst) = true := by native_decide

theorem all_connected :
    (List.finRange network.size).all (fun v => connected roots edges v .sel) = true := by
  native_decide

theorem origin_lt : origin < network.size := by native_decide

theorem getD_eq (v : Fin network.size) : network.routers.getD v.val default = network.routers[v] := by
  simp [Array.getD_eq_getD_getElem?]

theorem getD_origin :
    network.routers.getD origin default = network.routers[(⟨origin, origin_lt⟩ : Fin network.size)] :=
  getD_eq ⟨origin, origin_lt⟩

/-! ## Facts, from the checks -/

theorem router_facts (v : Fin network.size) :
    let r := network.routers[v]
    r.index = v.val ∧ r.bgp.isSome ∧ r.config.exportBgpFromBgpRib = true ∧
    (r.bgp.all fun p => !(Bgp.ribSettings p).multipath) = true ∧
    (∀ l ∈ r.bgpLinks, l.session.reverse.additionalPaths = false ∧ l.sender < network.size) ∧
    (∀ m ∈ U2 v.val, m.nonForwarding = false) ∧ domB v.val = true ∧
    (v.val ≠ origin → r.base.all (outsideB blk ·.network) = true ∧ ∀ m ∈ G v.val, m.nonRouting = false) := by
  have h := routerFacts
  simp only [routerFactsB, List.all_eq_true, List.mem_range] at h
  have h := h v.val v.isLt
  rw [getD_eq] at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', Bool.not_eq_true',
    decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hi, hb⟩, he⟩, hm⟩, hl⟩, hf⟩, hd⟩, ho⟩ := h
  refine ⟨hi, hb, he, hm, fun l hl' => hl l hl', fun m hm' => hf m hm', hd, fun hv => ?_⟩
  rcases ho with ho | ho
  · exact absurd ho hv
  · exact ⟨Array.all_eq_true'.mpr ho.1, fun m hm' => ho.2 m hm'⟩

theorem blk1_router (v : Fin network.size) :
    network.blockRouterCheck blk U1 (fun _ _ => #[]) network.routers[v] = true := by
  have := blk1_ok
  simp only [Array.all_eq_true'] at this
  exact this _ (Array.getElem_mem _)

theorem blk2_router (v : Fin network.size) :
    network.blockRouterCheck blk2 U2 (fun _ _ => #[]) network.routers[v] = true := by
  have := blk2_ok
  simp only [Array.all_eq_true'] at this
  exact this _ (Array.getElem_mem _)

/-! ## The invariant -/

/-- The invariant: the routes for the destination and for the link subnets are those computed. -/
def Inv (v : Fin network.size) (X : RouterState) : Prop :=
  KeepsBlock blk (U1 v.val) X ∧ KeepsBlock blk2 (U2 v.val) X

theorem states_keeps1 {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blk (U1 k) (network.states Y k) := by
  unfold Network.states
  split
  · rename_i h; exact (hY ⟨k, h⟩).1
  · exact keepsBlock_empty

theorem states_keeps2 {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blk2 (U2 k) (network.states Y k) := by
  unfold Network.states
  split
  · rename_i h; exact (hY ⟨k, h⟩).2
  · exact keepsBlock_empty

theorem states_fin (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states]

/-- An update of router `v` succeeds and keeps the invariant. -/
theorem update_spec (v : Fin network.size) {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv w (Y w)) :
    ∃ st, network.routers[v].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y #[] = st ∧ Inv v st := by
  obtain ⟨st, hst, heq⟩ := update_ok network step_ok' v Y #[] (by simp)
  have hidx := (router_facts v).1
  refine ⟨st, hst, heq, ?_, ?_⟩
  · have := step_block (block := blk) (U := U1) (menu := fun _ _ => #[]) hst (blk1_router v)
      (states_keeps1 hY _) (by simp) (fun l _ => states_keeps1 hY _) (fun l _ => states_keeps1 hY _)
      (fun l _ => states_keeps1 hY _)
    rwa [hidx] at this
  · have := step_block (block := blk2) (U := U2) (menu := fun _ _ => #[]) hst (blk2_router v)
      (states_keeps2 hY _) (by simp) (fun l _ => states_keeps2 hY _) (fun l _ => states_keeps2 hY _)
      (fun l _ => states_keeps2 hY _)
    rwa [hidx] at this

/-! ## The converged predicates -/

/-- The converged predicates. -/
def Q : Fin network.size → Idx → RouterState → Prop
  | v, .conn, X => ∀ nh ∈ connIps v.val, Bgp.resolvable (Rib.ofRoutes X.main) nh = true
  | _, .conn0, X => c0 ∈ X.main
  | v, .sel, X => ∃ r ∈ X.bgpBest, r.network = FatTree.dst ∧ r ∈ G v.val ∧
      ((r.bgp.map (·.receivedFrom) == some .self) || (Rib.ofRoutes X.main).isActive r) = true

theorem mem_connIps {v : Fin network.size} {nh : Ip} (h : nh ∈ connIps v.val) :
    ∃ cr ∈ network.routers[v].base, cr.network = Prefix.make nh len31 ∧ cr.nonRouting = false ∧
      blk2 cr.network = true := by
  unfold connIps at h
  obtain ⟨l, _, hl⟩ := Array.mem_filterMap.mp h
  split at hl
  · rename_i hs
    simp only [Option.some.injEq] at hl
    subst hl
    obtain ⟨cr, hcr⟩ := Option.isSome_iff_exists.mp hs
    unfold conn31 at hcr
    rw [getD_eq] at hcr
    have hmem := Array.mem_of_find?_eq_some hcr
    have hp := Array.find?_some hcr
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hp
    exact ⟨cr, hmem, hp.1.1, hp.1.2, hp.2⟩
  · cases hl

/-- **CB-root**: every update gives a router routes to the link subnets of its neighbors. -/
theorem root_conn (v : Fin network.size) {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv w (Y w)) : Q v .conn (network.system.update v Y #[]) := by
  obtain ⟨st, hst, heq, hinv⟩ := update_spec v hY
  rw [heq]
  intro nh hnh
  obtain ⟨cr, hcr, hnet, hnr, hb2⟩ := mem_connIps hnh
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  rw [hmain]
  have hex : ∃ y ∈ st.main, y.network = cr.network := by
    rw [hmain]; exact mainRib_nonempty ⟨cr, by repeat (first | exact hcr | apply Array.mem_append_left), rfl, hnr⟩
  obtain ⟨m, hmst, hmn⟩ := hex
  have hm := hmst
  rw [hmain] at hm
  have hmU : m ∈ U2 v.val := by
    have := (Every.ofKeeps hinv.2).1 m hmst
    exact this (by show blk2 m.network = true; rw [hmn]; exact hb2)
  have hf := (router_facts v).2.2.2.2.2.1 m hmU
  exact resolvable_mainRib (len := 31) hm hf (by decide) (by rw [hmn, hnet]; rfl)

/-- **CB-root**: every update gives `edge0_0` its connected route to the destination. -/
theorem root_conn0 {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) :
    Q ⟨origin, origin_lt⟩ .conn0 (network.system.update ⟨origin, origin_lt⟩ Y #[]) := by
  obtain ⟨st, hst, heq, hinv⟩ := update_spec ⟨origin, origin_lt⟩ hY
  rw [heq]
  have hf := originFacts
  simp only [originFactsB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    Array.contains_iff_mem] at hf
  obtain ⟨⟨⟨⟨⟨⟨hbase, hnet⟩, hnr⟩, honly⟩, _⟩, _⟩, _⟩ := hf
  rw [getD_origin] at hbase
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  show c0 ∈ st.main
  obtain ⟨m, hm, hmn⟩ := mainRib_nonempty (p := FatTree.dst) (rs := network.routers[(⟨origin, origin_lt⟩ : Fin network.size)].base ++ _ ++ _ ++ _ ++ _ ++ _) ⟨c0, by repeat (first | exact hbase | apply Array.mem_append_left), hnet, hnr⟩
  have hmst : m ∈ st.main := by rw [hmain]; exact hm
  have hmU : m ∈ U1 origin :=
    (Every.ofKeeps hinv.1).1 m hmst (by show blk m.network = true; simp [blk, hmn])
  have hmnr : m.nonRouting = false := by
    have := (Array.mem_filter.mp (mem_dedup hm)).1
    simpa using (Array.mem_filter.mp this).2
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at honly
  rcases honly m hmU with (h | h) | h
  · exact absurd hmn h
  · rw [hmnr] at h; cases h
  · rw [← h]; exact hmst

/-! ## Selection -/

theorem bgp_some (v : Fin network.size) : ∃ p, network.routers[v].bgp = some p :=
  Option.isSome_iff_exists.mp (router_facts v).2.1

theorem bgpBlock (v : Fin network.size) :
    bgpBlockB network blk U1 (fun _ _ => #[]) network.routers[v] = true := by
  have h := blk1_router v
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at h
  exact h.2

/-- The candidates of router `v` for the destination are among `U1 v`. -/
theorem cands_U1 (v : Fin network.size) {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv w (Y w)) {p : BgpProcess} (hp : network.routers[v].bgp = some p)
    {oldMain : Rib} {cands : Array Route}
    (hc : network.routers[v].bgpCandidates network.routers p (network.states Y)
      (network.states Y network.routers[v].index) oldMain #[] = .ok cands) :
    ∀ c ∈ cands, c.network = FatTree.dst → c ∈ U1 v.val := by
  have := bgpCandidates_block hp hc (bgpBlock v) (states_keeps1 hY _) (by simp)
    (fun l _ => states_keeps1 hY _)
  rw [(router_facts v).1] at this
  intro c hc hcn
  exact this c hc (by show blk c.network = true; simp [blk, hcn])

/-- **Dominance**: when a route of `G v` is a candidate, the BGP RIB selects a route for the
destination, and only routes of `G v`. -/
theorem select_G (v : Fin network.size) {p : BgpProcess} (hp : network.routers[v].bgp = some p)
    {main : Rib} {old cands : Array Route}
    (hcU : ∀ c ∈ cands, c.network = FatTree.dst → c ∈ U1 v.val)
    {y : Route} (hy : y ∈ cands) (hyn : y.network = FatTree.dst) (hyG : y ∈ G v.val) :
    (∀ b ∈ (selectBgp (Bgp.ribSettings p) main old cands).2, b.network = FatTree.dst → b ∈ G v.val) ∧
    ∃ b ∈ (selectBgp (Bgp.ribSettings p) main old cands).2, b.network = FatTree.dst := by
  refine ⟨selectBgp_dominant (S := (· ∈ G v.val)) ⟨y, hy, hyn, hyG⟩ ?_, ?_⟩
  · intro c hc hcn hcG s _ hsn hsG igp arr
    have hd := (router_facts v).2.2.2.2.2.2.1
    unfold domB at hd
    rw [getD_eq, hp] at hd
    simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Array.contains_iff_mem,
      Bool.and_eq_true, decide_eq_true_eq] at hd
    rcases hd c (hcU c hc hcn) with (h | h) | h
    · exact absurd hcn h
    · exact absurd h hcG
    · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h s hsG
      have e1 := Bgp.comparePreference_eq_prefCmp (Bgp.ribSettings p) igp arr c s
        (fun h => by simp [hlocB, h] at h3) (by omega)
      have e2 := Bgp.comparePreference_eq_prefCmp (Bgp.ribSettings p) igp arr s c
        (fun h => by simp [hlocB, h] at h4) (by omega)
      rw [e1, e2]
      exact ⟨h1, h2⟩
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p) (main := main) (old := old) hy
    exact ⟨b, hb, hbn.trans hyn⟩

/-! ## The origin -/

/-- `oo`: `edge0_0`. -/
abbrev oo : Fin network.size := ⟨origin, origin_lt⟩

/-- **CB-root**: once `edge0_0`'s main RIB has its connected route to the destination, every
update makes it select the route it originates. -/
theorem root_sel0 {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w))
    (hown : Q oo .conn0 (Y oo)) : Q oo .sel (network.system.update oo Y #[]) := by
  obtain ⟨st, hst, heq, hinv⟩ := update_spec oo hY
  rw [heq]
  have hidx := (router_facts oo).1
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨p, hp⟩ := bgp_some oo
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  have hcU := cands_U1 oo hY hp hc
  have hold : network.states Y network.routers[oo].index = Y oo := by
    rw [hidx]; exact states_fin Y oo
  have hf := originFacts
  simp only [originFactsB, Bool.and_eq_true] at hf
  obtain ⟨⟨⟨⟨⟨⟨_, hnet⟩, _⟩, _⟩, hself⟩, horiginB⟩, hsrcB⟩ := hf
  simp only [beq_iff_eq] at hnet
  -- What `edge0_0` originates.
  have hc' := hc
  unfold Router.bgpCandidates at hc'
  obtain ⟨originated, horig, hc'⟩ := bind_ok hc'
  obtain ⟨announced, _, hc'⟩ := bind_ok hc'
  obtain ⟨received, _, hc'⟩ := bind_ok hc'
  obtain ⟨external, _, hc'⟩ := bind_ok hc'
  obtain ⟨aggs, _, hc'⟩ := bind_ok hc'
  simp only [pure, Except.pure, Except.ok.injEq] at hc'
  -- `c0` gives an originated route.
  unfold originB at horiginB
  rw [getD_origin] at horiginB
  dsimp only at horiginB
  rw [hp] at horiginB
  simp only [List.any_eq_true] at horiginB
  obtain ⟨⟨name, mech⟩, hnm, hcase⟩ := horiginB
  split at hcase
  case h_2 => cases hcase
  rename_i pol hpol
  split at hcase
  case h_2 => cases hcase
  rename_i y0 hy0
  have hy0orig : y0 ∈ originated := by
    have hnm' : (name, mech) ∈ (if network.routers[oo].config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
    obtain ⟨zs, hzs⟩ := collect_each horig hnm'
    refine collect_mem horig hnm' hzs ?_
    simp only [hpol] at hzs
    refine collect_mem hzs (x := c0) ?_ (zs := #[y0]) ?_ (by simp)
    · rw [hold]; exact Array.mem_toList_iff.mpr hown
    · rw [show Bgp.redistribute _ p pol mech c0 = .ok (some y0) from hy0]; rfl
  have hy0n : y0.network = FatTree.dst := (Reasoning.redistribute_network hy0).trans hnet
  obtain ⟨y1, hy1, hy1n⟩ := localBest_network (p := p) hy0orig
  obtain ⟨y, hy, hsk⟩ := evictSameSource_source (rs := localBest p originated ++
    (announced ++ received ++ external).filter (fun x => match x.nextHop with
      | .ip nh => x.protocol == .aggregate || Bgp.resolvable (Rib.ofRoutes (network.states Y network.routers[oo].index).main) nh
      | _ => true) ++ aggs) (x := y1) (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  have hycands : y ∈ cands := by rw [← hc'] at *; exact hy
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hsk
    simp only [sourceKey] at this
    rw [this, hy1n, hy0n]
  -- The route `y1` comes from a route of the main RIB for the destination.
  obtain ⟨⟨name', mech'⟩, hnm', zs, hzs, hy1zs⟩ := Reasoning.mem_collect horig (mem_localBest hy1)
  dsimp only at hzs
  split at hzs
  · simp only [pure, Except.pure, Except.ok.injEq] at hzs; subst hzs; simp at hy1zs
  rename_i pol' hpol'
  obtain ⟨x, hx, zs', hzs', hy1zs'⟩ := Reasoning.mem_collect hzs hy1zs
  obtain ⟨o, ho, hzs'⟩ := bind_ok hzs'
  simp only [pure, Except.pure, Except.ok.injEq] at hzs'
  subst hzs'
  cases o with
  | none => simp at hy1zs'
  | some y1' =>
    simp only [Option.toArray_some, Array.mem_singleton] at hy1zs'
    subst hy1zs'
    have hxn : x.network = FatTree.dst := by
      rw [← Reasoning.redistribute_network ho, hy1n, hy0n]
    have hxU : x ∈ U1 origin := by
      rw [hold] at hx
      exact (Every.ofKeeps (hY oo).1).1 x (Array.mem_toList_iff.mp hx)
        (by show blk x.network = true; simp [blk, hxn])
    have hyG : y ∈ G origin := by
      unfold origSrcB at hsrcB
      rw [getD_origin] at hsrcB
      dsimp only at hsrcB
      rw [hp] at hsrcB
      simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hsrcB
      rcases hsrcB x hxU with h | h
      · exact absurd hxn h
      have h := h (name', mech') hnm'
      simp only [hpol', ho] at h
      have := (Array.all_eq_true'.mp h) y (hcU y hycands hyn)
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Array.contains_iff_mem] at this
      rcases this with h | h
      · exact absurd hsk h
      · exact h
    obtain ⟨hall, b, hb, hbn⟩ := select_G oo hp hcU hycands hyn hyG
    have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
        (Rib.ofRoutes (network.states Y network.routers[oo].index).main)
        (network.states Y network.routers[oo].index).bgp cands).2 := congrArg Prod.snd hsel
    rw [← hbest] at hall hb
    have hbG := hall b hb hbn
    refine ⟨b, hb, hbn, hbG, ?_⟩
    simp only [Array.all_eq_true'] at hself
    simp [hself b hbG]

/-! ## The CB-edges -/

/-- **CB-edge**: once router `u` selects a route of `G u` that it advertises, and router `v`
resolves the addresses of its neighbors, every update makes `v` select one of `G v`. -/
theorem edge_sel (v : Fin network.size) (hv : v.val ≠ origin) {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (hE : edgeB v.val l = true) (u : Fin network.size)
    (hu : u.val = l.sender) {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w))
    (hsrc : Q u .sel (Y u)) (hconn : Q v .conn (Y v)) :
    Q v .sel (network.system.update v Y #[]) := by
  obtain ⟨st, hst, heq, hinv⟩ := update_spec v hY
  rw [heq]
  have hfv := router_facts v
  have hidx := hfv.1
  have hold : network.states Y network.routers[v].index = Y v := by
    rw [hidx]; exact states_fin Y v
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨p, hp⟩ := bgp_some v
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  have hcU := cands_U1 v hY hp hc
  -- What `u` sends.
  obtain ⟨r, hr, hrn, hrG, hrk⟩ := hsrc
  have hk : network.routers[l.sender]? = some network.routers[u] := by
    rw [← hu]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hsu : network.states Y l.sender = Y u := by rw [← hu]; exact states_fin Y u
  have hxs0 := hxs
  rw [hsu] at hxs
  unfold edgeB at hE
  rw [hk] at hE
  dsimp only at hE
  have hE := (Array.all_eq_true'.mp hE) r (hu ▸ hrG)
  split at hE
  case h_2 => cases hE
  rename_i y hey
  split at hE
  case h_2 => cases hE
  rename_i z hz
  rw [getD_eq] at hz
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq,
    Array.contains_iff_mem] at hE
  obtain ⟨⟨hzn, hnh⟩, hsrcG⟩ := hE
  obtain ⟨pu, hpu⟩ := bgp_some u
  have hfu := router_facts u
  have hyx : y ∈ xs := by
    refine exports_mem_keep hxs hpu (hfv.2.2.2.2.1 l hl).1 hr ?_ hey
    rw [hfu.2.2.1, Bool.true_and]; exact hrk
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[v].index).main) z = true := by
    unfold resolvedIn nhOk at *
    split
    · rename_i nh hnh'
      rw [hnh'] at hnh
      simp only at hnh
      rw [hold, hconn nh (Array.contains_iff_mem.mp hnh), Bool.or_true]
    · rfl
  obtain ⟨y', hy', hsk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs0 y hyx z hz hres
  have hy'n : y'.network = FatTree.dst := by
    have := congrArg Prod.fst hsk
    simp only [sourceKey] at this
    rw [this, hzn]
  have hy'U := hcU y' hy' hy'n
  have hy'G : y' ∈ G v.val := by
    rcases hsrcG y' hy'U with h | h
    · exact absurd hsk h
    · exact h
  obtain ⟨hall, b, hb, hbn⟩ := select_G v hp hcU hy' hy'n hy'G
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (network.states Y network.routers[v].index).main)
      (network.states Y network.routers[v].index).bgp cands).2 := congrArg Prod.snd hsel
  rw [← hbest] at hall hb
  -- The main RIB takes a selected route.
  obtain ⟨hbase, hGnr⟩ := hfv.2.2.2.2.2.2.2 hv
  obtain ⟨others, hothers, hmain⟩ := step_main_block hst (blk1_router v) hbase
    (states_keeps1 hY _) (fun l _ => states_keeps1 hY _) (fun l _ => states_keeps1 hY _)
  rw [hp] at hmain
  dsimp only at hmain
  have hmp : (Bgp.ribSettings p).multipath = false := by
    have := hfv.2.2.2.1
    rw [hp] at this
    simpa using this
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  rw [hexp] at hmain
  have hbnr := hGnr b (hall b hb hbn)
  have hex : ∃ m ∈ st.main, m.network = FatTree.dst := by
    rw [hmain]
    exact mainRib_nonempty ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩),
      hbn, hbnr⟩
  obtain ⟨m, hmst, hmn⟩ := hex
  have hm := hmst
  rw [hmain] at hm
  rcases Array.mem_append.mp (mem_mainRib hm) with h | h
  · exact absurd (by show blk m.network = true; simp [blk, hmn]) (hothers m h)
  · have hmb := (Array.mem_filter.mp h).1
    refine ⟨m, hmb, hmn, hall m hmb hmn, ?_⟩
    rw [hmain, isActive_mainRib hm, Bool.or_true]

/-! ## The CB-graph -/

theorem mem_edges {e : Edge network.size Idx} (he : e ∈ edges) :
    ∃ v : Fin network.size, v.val ≠ origin ∧ ∃ l ∈ network.routers[v].bgpLinks,
      edgeB v.val l = true ∧ e.src.val = l.sender ∧ e.dst = v ∧ e.prem = .sel ∧
      e.own = [.conn] ∧ e.concl = .sel := by
  unfold edges at he
  obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp he
  split at hv
  · cases hv
  rename_i hvo
  obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp hv
  obtain ⟨hl, hlE⟩ := List.mem_filter.mp hl
  split at hle
  · simp only [Option.some.injEq] at hle
    subst hle
    exact ⟨v, hvo, l, Array.mem_toList_iff.mp hl, hlE, rfl, rfl, rfl, rfl, rfl⟩
  · cases hle

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

/-- The CB-graph. -/
def graph : SystemCBGraph network.system (Quiet network) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    have := edges_ne
    simp only [List.all_eq_true, bne_iff_ne, ne_eq] at this
    exact this e he
  inv_empty _ := ⟨keepsBlock_empty, keepsBlock_empty⟩
  inv_update v Y x hx hY := by
    have hx' : x = #[] := hx
    subst hx'
    obtain ⟨st, _, heq, hinv⟩ := update_spec v hY
    show Inv v (network.system.update v Y #[])
    rw [heq]; exact hinv
  root_update r hr Y x hx hY hown := by
    have hx' : x = #[] := hx
    subst hx'
    unfold roots at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      exact root_conn v hY
    · rw [dif_pos origin_lt] at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact root_conn0 hY
      · exact root_sel0 hY (hown .conn0 (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    have hx' : x = #[] := hx
    subst hx'
    obtain ⟨v, hv, l, hl, hE, hs, hd, hp, ho, hc⟩ := mem_edges he
    rw [hp] at hsrc
    rw [ho] at hown
    rw [hc]
    have hconn := hown .conn (by simp)
    revert hconn
    rw [hd]
    intro hconn
    exact edge_sel v hv hl hE e.src hs hY hsrc hconn

/-- The predicates the requirement needs: every router selects a route of `G`. -/
def targets : List (Fin network.size × Idx) := (List.finRange network.size).map (·, .sel)

theorem targets_connected : ∀ f ∈ targets, Connected graph.roots graph.edges f.1 f.2 := by
  intro f hf
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
  have := all_connected
  simp only [List.all_eq_true] at this
  exact Connected.of_connected (this v (List.mem_finRange v))

end FatTree.Irregular.K4.Sol
