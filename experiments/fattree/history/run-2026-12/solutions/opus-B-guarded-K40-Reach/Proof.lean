import experiments.fattree.runs.trial.Defs

/-!
# `Reach` from a CB-graph, for any network that passes `allChecks`

The CB-graph (`cbGraph`) has, for each router `v`,
* the invariant `Inv v`: the routes of `v` for the destination are among `Uof T v`
  (`KeepsBlock`), and its main RIB is built by `mainRib`;
* the converged predicates `Q v .base` (its `baseZero` routes are in its main RIB) and
  `Q v .dst` (it selects a BGP route for the destination).

Its roots are `(v, .base)` for every `v`, and `(orig, .dst)`, which needs `(orig, .base)`; its
edges are `parent v → v`, from `.dst` to `.dst`, which need `(v, .base)`. Eventual stability
comes from `SystemCBGraph.eventuallyStable_chains`, with one chain per router.
-/

namespace FatTree.ReachCB

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
open LeanBatfish.Reasoning

/-! ## Lemmas about one update -/

theorem mem_setIfInBounds_of_ne {acc : Array Route} {i j : Nat} {r : Route} (h : j < acc.size)
    (hji : j ≠ i) : acc[j] ∈ acc.setIfInBounds i r := by
  have h' : j < (acc.setIfInBounds i r).size := by simpa using h
  have : (acc.setIfInBounds i r)[j] = acc[j] := by
    rw [Array.getElem_setIfInBounds]
    all_goals simp [Ne.symm hji, h]
  exact this ▸ Array.getElem_mem h'

def LBCover (acc : Array Route) (f : Array Route) (r : Route) : Prop :=
  (∀ y ∈ acc, ∃ y' ∈ f, y'.network = y.network) ∧ ∃ y' ∈ f, y'.network = r.network

theorem localBest_step_cover (p : BgpProcess) (acc : Array Route) (r : Route) :
    LBCover acc (
      let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) r := by
  unfold LBCover
  dsimp only
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, ⟨r, Array.mem_push_self, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpred, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    split
    · simp only [Array.set!_eq_setIfInBounds]
      refine ⟨fun y hy => ?_, ⟨r, Array.mem_setIfInBounds hlt, rfl⟩⟩
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
      by_cases hji : j = i
      · subst hji; exact ⟨r, Array.mem_setIfInBounds hlt, hpred.1.symm⟩
      · exact ⟨acc[j], mem_setIfInBounds_of_ne hj hji, rfl⟩
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hpred.1⟩⟩

/-- `localBest` keeps a route for each network it is given one for. -/
theorem localBest_cover {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (init : Array Route), (x ∈ l ∨ ∃ y ∈ init, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) init,
        y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro init h; simpa using h
  | cons a as ih =>
    intro init h
    simp only [List.foldl_cons]
    have hc := localBest_step_cover p init a
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ih _ (Or.inr hc.2)
      · exact ih _ (Or.inl h)
    · obtain ⟨y', hy', hn⟩ := hc.1 y hy
      exact ih _ (Or.inr ⟨y', hy', hn.trans hyx⟩)

/-- A router sends, over a session without add-path that advertises inactive routes, the
export of each of its best paths (`exports_mem`, without the main RIB). -/
theorem exports_mem_adv {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) :
    e ∈ xs := by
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
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- The routes the router originates by redistribution reach its candidates, up to their
source. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hpm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x y : Route} (hx : x ∈ old.main)
    (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ y₁, (∃ name' mech' pol', (name', mech') ∈ bgpOrigination r.config p ∧
        name'.bind r.config.routingPolicies.find? = some pol' ∧
        ∃ x₁ ∈ old.main, Bgp.redistribute r.config p pol' mech' x₁ = .ok (some y₁)) ∧
      y₁.network = y.network ∧ ∃ z ∈ cands, sourceKey z = sourceKey y₁ := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, h1, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hpm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hpm
  obtain ⟨zs, hzs⟩ := collect_each h1 hpm'
  simp only [hpol] at hzs
  have hyo : y ∈ originated := by
    refine collect_mem h1 hpm' (zs := zs) (by simpa [hpol] using hzs) ?_
    refine collect_mem hzs (Array.mem_toList_iff.mpr hx) (zs := #[y]) ?_ (by simp)
    simp [hy, bind, Except.bind, pure, Except.pure]
  obtain ⟨y₁, hy₁, hn⟩ := localBest_cover (p := p) hyo
  have hy₁o := mem_localBest hy₁
  obtain ⟨⟨name', mech'⟩, hnm, zs', hzs', hy₁z⟩ := mem_collect h1 hy₁o
  have hfrom : ∃ name' mech' pol', (name', mech') ∈ bgpOrigination r.config p ∧
      name'.bind r.config.routingPolicies.find? = some pol' ∧ ∃ x₁ ∈ old.main,
      Bgp.redistribute r.config p pol' mech' x₁ = .ok (some y₁) := by
    simp only [] at hzs'
    split at hzs'
    · simp [pure, Except.pure] at hzs'; subst hzs'; simp at hy₁z
    · rename_i pol' hpol'
      obtain ⟨x₁, hx₁, ws, hws, hy₁w⟩ := mem_collect hzs' hy₁z
      refine ⟨name', mech', pol', hnm, hpol', x₁, Array.mem_toList_iff.mp hx₁, ?_⟩
      simp only [bind, Except.bind, pure, Except.pure] at hws
      split at hws
      · cases hws
      · rename_i o ho
        simp only [Except.ok.injEq] at hws
        subst hws
        cases o with
        | none => simp at hy₁w
        | some o => simp at hy₁w; subst hy₁w; exact ho
  obtain ⟨z, hz, hzk⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ _) (Array.mem_append_left _ (Array.mem_append_left _ hy₁))
  exact ⟨y₁, hfrom, hn, z, hz, hzk⟩

/-! ## The invariant and the converged predicates -/

section Graph

variable (N : Network) (orig : Fin N.size) (T : Array (Array Route))

/-- The invariant: the router's routes for the destination are among `Uof T v`, and its main
RIB is built by `mainRib`. -/
def Inv (v : Fin N.size) (s : RouterState) : Prop :=
  KeepsBlock blk (Uof T v) s ∧ ∃ rs, s.main = mainRib rs

/-- The converged predicates. -/
def Q (v : Fin N.size) : Idx → RouterState → Prop
  | .base, s => ∀ c ∈ baseZero N.routers[v], c ∈ s.main
  | .dst, s => ∃ r ∈ s.bgpBest, r.network = FatTree.dst ∧ r.bgp.isSome = true

/-- What `allChecks` gives. -/
structure Facts : Prop where
  step : N.stepCheck = true
  index : ∀ i : Fin N.size, N.routers[i].index = i.val
  block : ∀ i : Fin N.size, N.blockRouterCheck blk (Uof T) (fun _ _ => #[]) N.routers[i] = true
  dom : ∀ i : Fin N.size, domOkB N.routers[i] (Uof T i) = true
  redist : ∀ i : Fin N.size, redistBgpB N.routers[i] (Uof T i) = true
  origin : origOkB N.routers[orig] = true
  edges : ∀ e ∈ cbEdges N orig, e.src ≠ e.dst ∧ edgeOkB N (Uof T) e.src e.dst = true
  chains : ∀ f ∈ targets N,
    chainsOk (cbRoots N orig) (cbEdges N orig) 0 f.1 f.2 (chainOf N orig (edgePos N orig) f) = true

theorem facts_of (hr : ∀ i : Fin N.size, routerOkAll N T i = true)
    (hg : graphChecks N orig T = true) : Facts N orig T := by
  simp only [routerOkAll, Bool.and_eq_true, beq_iff_eq] at hr
  simp only [graphChecks, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨horig, hedges⟩, hchains⟩ := hg
  refine ⟨?_, fun i => (hr i).1.1.1.2, fun i => (hr i).1.1.2, fun i => (hr i).1.2,
    fun i => (hr i).2, horig, fun e he => hedges e he, hchains⟩
  simp only [Network.stepCheck, Array.all_eq_true]
  intro i hi
  exact (hr ⟨i, hi⟩).1.1.1.1

/-- The checks of all routers, from chunks of `w` routers. -/
theorem routers_of_chunks (w c : Nat) (hsize : N.size ≤ c * w)
    (hc : ∀ j < c, chunkB N T (j * w) ((j + 1) * w) = true) :
    ∀ i : Fin N.size, routerOkAll N T i = true := by
  intro i
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · subst h; have := i.isLt; rw [Nat.mul_zero] at hsize; omega
    · exact h
  have hj : i.val / w < c := by
    have := i.isLt
    exact (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
  have h := hc _ hj
  simp only [chunkB, List.all_eq_true, List.mem_range'_1] at h
  have hlo : i.val / w * w ≤ i.val := Nat.div_mul_le_self _ _
  have hhi : i.val < (i.val / w + 1) * w := by
    rw [Nat.add_mul, Nat.one_mul]; have := Nat.lt_div_mul_add (a := i.val) hw; omega
  have := h i.val ⟨hlo, by omega⟩
  simpa [i.isLt] using this

/-- Every router index below `n` is in one of the ranges `L`. -/
def coverB (L : List (Nat × Nat)) (n : Nat) : Bool :=
  (List.range n).all fun i => L.any fun p => p.1 ≤ i && i < p.2

/-- The checks of all routers, from chunks that cover them. -/
theorem routers_of_list (L : List (Nat × Nat)) (hcov : coverB L N.size = true)
    (hL : ∀ p ∈ L, chunkB N T p.1 p.2 = true) :
    ∀ i : Fin N.size, routerOkAll N T i = true := by
  intro i
  simp only [coverB, List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hcov
  obtain ⟨p, hp, hlo, hhi⟩ := hcov i.val i.isLt
  have h := hL p hp
  simp only [chunkB, List.all_eq_true, List.mem_range'_1] at h
  have := h i.val ⟨hlo, by omega⟩
  simpa [i.isLt] using this

variable {N orig T}

theorem states_self (Y : Fin N.size → RouterState) (v : Fin N.size) : N.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

theorem states_keeps {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N T w (Y w)) (k : Nat) :
    KeepsBlock blk (Uof T k) (N.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).1
  · exact keepsBlock_empty

/-- A route nothing beats is in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem mem_baseZero {r : Router} {c : Route} (h : c ∈ baseZero r) :
    c ∈ r.base ∧ c.nonRouting = false ∧ c.admin = 0 ∧ c.metric = 0 := by
  simp only [baseZero, Array.mem_filter, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  exact ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩

/-- An update, from states within the invariant and no input, is a successful step. -/
theorem update_step (hF : Facts N orig T) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Quiet N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st ∧ N.system.update v Y x = st := by
  refine update_ok N hF.step v Y x ?_
  intro a ha
  simp only [Quiet] at hx
  subst hx
  simp at ha

theorem inv_update (hF : Facts N orig T) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Quiet N v x) (hY : ∀ w, Inv N T w (Y w)) :
    Inv N T v (N.system.update v Y x) := by
  obtain ⟨st, hst, hu⟩ := update_step hF v Y x hx
  rw [hu]
  have hidx := hF.index v
  refine ⟨?_, ?_⟩
  · have := step_block hst (hF.block v) (by rw [hidx]; exact states_keeps hY _)
      (by simp only [Quiet] at hx; subst hx; simp)
      (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
    rwa [hidx] at this
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
    exact ⟨_, hmain⟩

/-- `(v, base)`: an update puts the router's `baseZero` routes in its main RIB. -/
theorem base_update (hF : Facts N orig T) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Quiet N v x) : Q N v .base (N.system.update v Y x) := by
  obtain ⟨st, hst, hu⟩ := update_step hF v Y x hx
  rw [hu]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro c hc
  obtain ⟨hb, hnr, ha, hm⟩ := mem_baseZero hc
  rw [hmain]
  refine mem_mainRib_zero ?_ hnr ha hm
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))

/-- The BGP RIB selects a route with BGP attributes for the destination when it has a candidate
for it with BGP attributes. -/
theorem dst_of_cand (hF : Facts N orig T) {v : Fin N.size} {p : BgpProcess}
    (hp : N.routers[v].bgp = some p) {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    (hold : KeepsBlock blk (Uof T v) old)
    (hX : ∀ l ∈ N.routers[v].bgpLinks, KeepsBlock blk (Uof T l.sender) (X l.sender))
    {cands : Array Route}
    (hc : N.routers[v].bgpCandidates N.routers p X old oldMain #[] = .ok cands)
    {st : RouterState}
    (hres : (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) oldMain old.bgp cands)
    {y : Route} (hy : y ∈ cands) (hyn : y.network = FatTree.dst) (hyb : y.bgp.isSome = true) :
    Q N v .dst st := by
  have hidx := hF.index v
  have hbc := hF.block v
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at hbc
  have hEvery := bgpCandidates_block hp hc hbc.2 (by rw [hidx]; exact hold) (by simp) hX
  rw [hidx] at hEvery
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) oldMain old.bgp cands).2 := by
    rw [← hres]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p) (main := oldMain)
    (old := old.bgp) hy
  have hinU : ∀ c ∈ cands, c.network = FatTree.dst → c ∈ Uof T v := fun c hc hcn =>
    hEvery c hc (by simp [InBlock, blk, hcn])
  have hdom := hF.dom v
  simp only [domOkB, hp] at hdom
  have hS := selectBgp_dominant (st := Bgp.ribSettings p) (main := oldMain) (old := old.bgp)
    (S := fun s => s.bgp.isSome = true) ⟨y, hy, hyn, hyb⟩ (by
      intro c hc hcn hcS s hs hsn hsS igp arr
      have h1 := of_inU hdom (hinU c hc hcn) (by simp [InBlock, blk, hcn])
      simp only [Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · exact absurd h1 hcS
      have h2 := of_inU h1 (hinU s hs hsn) (by simp [InBlock, blk, hsn])
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq] at h2
      rcases h2 with h2 | ⟨⟨⟨hl1, hl2⟩, hc1⟩, hc2⟩
      · rw [hsS] at h2; cases h2
      simp only [noLocalTieB, Bool.not_eq_true'] at hl1 hl2
      refine ⟨?_, ?_⟩
      · rw [Bgp.comparePreference_eq_prefCmp _ igp arr c s (by simp [hl1]) (by omega)]; exact hc1
      · rw [Bgp.comparePreference_eq_prefCmp _ igp arr s c (by simp [hl2]) (by omega)]; exact hc2)
    b hb (hbn.trans hyn)
  exact ⟨b, hbest ▸ hb, hbn.trans hyn, hS⟩

theorem mem_cbEdges {e : Edge N.size Idx} (he : e ∈ cbEdges N orig) :
    e.prem = .dst ∧ e.own = [.base] ∧ e.concl = .dst := by
  simp only [cbEdges, List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff] at he
  obtain ⟨_, _, _, rfl⟩ := he
  exact ⟨rfl, rfl, rfl⟩

theorem mem_cbRoots {r : Root N.size Idx} (hr : r ∈ cbRoots N orig) :
    (r.router = orig ∧ r.own = [.base] ∧ r.concl = .dst) ∨ (r.own = [] ∧ r.concl = .base) := by
  simp only [cbRoots, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hr
  rcases hr with rfl | ⟨_, rfl⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- `(orig, dst)`: the origin, with its `baseZero` routes in its main RIB, selects its own route
for the destination. -/
theorem orig_update (hF : Facts N orig T) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Quiet N orig x) (hY : ∀ w, Inv N T w (Y w)) (hown : Q N orig .base (Y orig)) :
    Q N orig .dst (N.system.update orig Y x) := by
  obtain ⟨st, hst, hu⟩ := update_step hF orig Y x hx
  rw [hu]
  simp only [Quiet] at hx
  subst hx
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  have hidx := hF.index orig
  rw [hidx, states_self] at hbgp
  have ho := hF.origin
  unfold origOkB at ho
  split at ho
  · rename_i p hp
    simp only [List.any_eq_true] at ho
    obtain ⟨⟨name, mech⟩, hpm, ho⟩ := ho
    split at ho
    · rename_i pol hpol
      simp only [Array.any_eq_true'] at ho
      obtain ⟨c, hc, ho⟩ := ho
      split at ho
      · rename_i y hy
        simp only [Bool.and_eq_true, blk, beq_iff_eq] at ho
        obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
        obtain ⟨y₁, ⟨name', mech', pol', hpm', hpol', x₁, hx₁, hy₁⟩, hn, z, hz, hzk⟩ :=
          bgpCandidates_orig hcands hpm hpol (hown c hc) hy
        -- What the origin redistributes has BGP attributes.
        have hx₁U : x₁ ∈ Uof T orig := by
          refine (Every.ofKeeps (hY orig).1).1 x₁ hx₁ ?_
          show blk x₁.network = true
          rw [← redistribute_network hy₁, hn]; simp [blk, ho.1]
        have hrd := hF.redist orig
        simp only [redistBgpB, hp, List.all_eq_true] at hrd
        have hrd := hrd _ hpm'
        simp only [hpol'] at hrd
        have hrd := of_inU hrd hx₁U (by
          show blk x₁.network = true
          rw [← redistribute_network hy₁, hn]; simp [blk, ho.1])
        simp only [hy₁] at hrd
        have hzn : z.network = FatTree.dst := by
          have := congrArg Prod.fst hzk
          simp only [sourceKey] at this
          rw [this, hn, ho.1]
        have hzb : z.bgp.isSome = true := by
          have := congrArg (fun k => k.2.1.isSome) hzk
          simp only [sourceKey, Option.isSome_map] at this
          rw [this]; exact hrd
        exact dst_of_cand hF hp (hY orig).1 (fun l _ => states_keeps hY _) hcands hres hz hzn hzb
      · cases ho
    · cases ho
  · cases ho

/-- An edge `u → v`: once `u` selects a route for the destination, `v`, with its `baseZero`
routes in its main RIB, selects one too. -/
theorem dst_update (hF : Facts N orig T) {u v : Fin N.size} (hok : edgeOkB N (Uof T) u v = true)
    (Y : Fin N.size → RouterState) (x : Input)
    (hx : Quiet N v x) (hY : ∀ w, Inv N T w (Y w)) (hsrc : Q N u .dst (Y u))
    (hown : Q N v .base (Y v)) :
    Q N v .dst (N.system.update v Y x) := by
  obtain ⟨st, hst, hu⟩ := update_step hF v Y x hx
  rw [hu]
  simp only [Quiet] at hx
  subst hx
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  have hidx := hF.index v
  rw [hidx, states_self] at hbgp
  simp only [edgeOkB, Bool.and_eq_true, Option.isSome_iff_exists,
    Array.any_eq_true'] at hok
  obtain ⟨⟨⟨pu, hpu⟩, ⟨pv, hpv⟩⟩, l, hl, hlu, hlink⟩ := hok
  simp only [beq_iff_eq] at hlu
  simp only [linkOkB, Bool.and_eq_true, Bool.not_eq_true'] at hlink
  obtain ⟨⟨hap, hadv⟩, hlink⟩ := hlink
  obtain ⟨r0, hr0, hr0n, hr0b⟩ := hsrc
  have hr0U : r0 ∈ Uof T u := (Every.ofKeeps (hY u).1).2.2.1 r0 hr0 (by simp [InBlock, blk, hr0n])
  have ht := of_inU hlink hr0U (by simp [InBlock, blk, hr0n])
  simp only [hr0b, Bool.not_true, Bool.false_or] at ht
  split at ht
  · rename_i e he
    split at ht
    · rename_i z hz
      simp only [Bool.and_eq_true, blk, beq_iff_eq] at ht
      obtain ⟨⟨hzn, hzb⟩, hres⟩ := ht
      obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hpv hbgp
      have hk : N.routers[l.sender]? = some N.routers[u] := by
        rw [hlu]; simp
      obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
      have hsu : N.states Y l.sender = Y u := by rw [hlu]; exact states_self Y u
      have hxs' := hxs
      rw [hsu] at hxs'
      have hex := exports_mem_adv hxs' hpu hap hadv hr0 he
      have hrv : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
        unfold resolvesB at hres
        unfold resolvedIn
        split
        · rename_i nh hnh
          rw [hnh] at hres
          simp only [Bool.or_eq_true, beq_iff_eq, Array.any_eq_true', Bool.and_eq_true,
            Bool.not_eq_true', List.any_eq_true, List.mem_range] at hres ⊢
          rcases hres with hres | ⟨c, hc, hnf, len, hlen, hnet⟩
          · exact Or.inl hres
          · right
            obtain ⟨rs, hrs⟩ := (hY v).2
            have hcm := hown c hc
            rw [hrs] at hcm ⊢
            simp only [hlen, ↓reduceDIte] at hnet
            simp only [beq_iff_eq] at hnet
            exact resolvable_mainRib hcm hnf hlen hnet
        · rfl
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hex z hz hrv
      have hyn : y.network = FatTree.dst := by
        have := congrArg Prod.fst hyk
        simp only [sourceKey] at this
        rw [this, hzn]
      have hyb : y.bgp.isSome = true := by
        have := congrArg (fun k => k.2.1.isSome) hyk
        simp only [sourceKey, Option.isSome_map] at this
        rw [this]; exact hzb
      exact dst_of_cand hF hpv (hY v).1 (fun l _ => states_keeps hY _) hcands hsel hy hyn hyb
    · cases ht
  · cases ht

instance (N : Network) : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)

/-- **The CB-graph.** -/
def cbGraph (hF : Facts N orig T) : SystemCBGraph N.system (Quiet N) Idx ({} : RouterState) where
  Inv := Inv N T
  Q := Q N
  roots := cbRoots N orig
  edges := cbEdges N orig
  edge_ne e he := (hF.edges e he).1
  inv_empty v := ⟨keepsBlock_empty, #[], rfl⟩
  inv_update v Y x hx hY := inv_update hF v Y x hx hY
  root_update r hr Y x hx hY hown := by
    rcases mem_cbRoots hr with ⟨hro, hrown, hrc⟩ | ⟨_, hrc⟩
    · rw [hrc]
      have hown' := hown .base (by simp [hrown])
      revert hx hown'
      rw [hro]
      intro hx hown'
      exact orig_update hF Y x hx hY hown'
    · rw [hrc]; exact base_update hF r.router Y x hx
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨hprem, hown', hconcl⟩ := mem_cbEdges he
    rw [hconcl]
    rw [hprem] at hsrc
    exact dst_update hF (hF.edges e he).2 Y x hx hY hsrc (hown .base (by simp [hown']))

/-- **`Reach` is eventually stable** in any network that passes the checks. -/
theorem reach_of_checks (hr : ∀ i : Fin N.size, routerOkAll N T i = true)
    (hg : graphChecks N orig T = true) :
    N.system.EventuallyStable (Quiet N) N.init (Reach.Requirement N) := by
  have hF := facts_of N orig T hr hg
  have hes := (cbGraph hF).eventuallyStable_chains (X := N.init) (fun v => ⟨keepsBlock_empty, #[], rfl⟩)
    (targets N) 0 (chainOf N orig (edgePos N orig)) hF.chains (Reach.Requirement N)
    (fun Y _ hQ i => by
      obtain ⟨r, hr, hn, _⟩ := hQ (i, .dst) (by simp [targets])
      exact ⟨r, hr, hn⟩)
    [] [] (by simp) (by simp)
  intro ψ hψ env henv
  exact hes ψ (hψ.fairExcept []) env henv

end Graph

end FatTree.ReachCB
