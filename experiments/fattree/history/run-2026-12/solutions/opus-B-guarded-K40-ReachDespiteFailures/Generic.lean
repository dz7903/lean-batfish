import LeanBatfishLib
import experiments.fattree.spec.Properties.ReachDespiteFailures
import Std.Data.HashMap

/-!
# A CB-graph for reaching the destination, for any network passing computed checks

The invariant of a router keeps the routes for the destination `dst` among a computed list
`U` of the router (`KeepsBlock`), and every route usable for forwarding (`AllFwd`). The
converged predicates:

* `conn`: the main RIB resolves the router's BGP session addresses (and holds a route for `dst`
  when the router has a connected one). A CB-root of every router.
* `sel`: the router selects a BGP best path for `dst` that it sends to its neighbors. A CB-root
  at the router that originates `dst`, and a CB-edge over every BGP session on which each route
  of `U` for `dst` gets through.

Everything about the concrete network is a Boolean check, computed once.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph LeanBatfish.Reasoning

/-- The block of the destination. -/
def blk (p : Prefix) : Bool := decide (p = dst)

theorem blk_iff {p : Prefix} : blk p = true ↔ p = dst := by simp [blk]

/-- The index of the converged predicates: `false` for `conn`, `true` for `sel` (a type whose
equality and hash run natively in the library's chain search). -/
abbrev Idx := Bool

/-- A locally originated BGP route that the router sends from its BGP RIB. -/
def selfB (r : Router) (b : Route) : Bool :=
  r.config.exportBgpFromBgpRib && (b.bgp.map (·.receivedFrom)) == some .self

/-- The router sends its best path `b`. -/
def KeepOk (r : Router) (s : RouterState) (b : Route) : Prop :=
  (Rib.ofRoutes s.main).isActive b = true ∨ selfB r b = true

def ConnQ (r : Router) (s : RouterState) : Prop :=
  (∃ rs, s.main = mainRib rs) ∧
  (∀ l ∈ r.bgpLinks, Bgp.resolvable (Rib.ofRoutes s.main) l.session.remoteIp = true) ∧
  (∀ c ∈ r.base, c.nonRouting = false → c.network = dst → ∃ y ∈ s.main, y.network = dst)

/-- A best path the edges rely on: sent from the BGP RIB, or at a router with no connected
route for `dst`. -/
def goodB (r : Router) (b : Route) : Bool :=
  selfB r b || r.base.all (outsideB blk ·.network)

def SelQ (r : Router) (s : RouterState) : Prop :=
  ∃ b ∈ s.bgpBest, b.network = dst ∧ KeepOk r s b ∧ goodB r b = true

/-! ## Checks -/

/-- Each session address is in the prefix of a connected (base) routing route. -/
def connChk (r : Router) : Bool :=
  r.bgpLinks.all fun l => r.base.any fun c =>
    !c.nonRouting && decide (c.network = Prefix.make l.session.remoteIp c.network.len)

/-- What the router selects for `dst` it sends: either every route for `dst` it may hold is a
routing one and none of its own routes is for `dst` (then the best path is the main RIB's
route), or each is sent from the BGP RIB or is the only routing one, and it has a connected
route for `dst`. -/
def selChk (r : Router) (Uv : Array Route) : Bool :=
  (r.base.all (outsideB blk ·.network) && Uv.all (fun x => !blk x.network || !x.nonRouting)) ||
  ((Uv.all fun x => !blk x.network || selfB r x ||
      (!x.nonRouting && Uv.all fun y => !blk y.network || y.nonRouting || decide (y = x))) &&
    r.base.any (fun c => blk c.network && !c.nonRouting))

/-- What router `r` may receive for `dst` from outside its own origination: nothing. -/
def noRecvChk (N : Network) (U : Nat → Array Route) (r : Router) : Bool :=
  r.announcements.all (outsideB blk ·.network) &&
  (match r.bgp with
    | some p => p.aggregates.all (outsideB blk ·.network)
    | none => true) &&
  r.bgpLinks.all fun l =>
    match N.routers[l.sender]? with
    | some k => !l.session.reverse.additionalPaths &&
        l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
        inU blk (U l.sender) (sendFitsB blk #[] k l.session.reverse r.config l.session)
    | none => true

/-- Every routing route for `dst` the router may hold is originated in BGP by one policy. -/
def origChk (r : Router) (Uv : Array Route) : Bool :=
  r.base.any (fun c => blk c.network && !c.nonRouting) &&
  match r.bgp with
  | some p => (bgpOrigination r.config p).any fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => Uv.all fun x => !blk x.network || x.nonRouting ||
          (match Bgp.redistribute r.config p pol mech x with
            | .ok (some o) => blk o.network
            | _ => false)
      | none => false
  | none => false

/-- Over the session `l` of router `r`: every route of the sender's `U` for `dst` is exported
and imported, as a route for `dst` with the session's address as next hop. -/
def edgeChk (N : Network) (U : Nat → Array Route) (i : Nat) (r : Router) (l : BgpLink) : Bool :=
  l.sender != i && r.bgp.isSome &&
  match N.routers[l.sender]? with
  | some k => k.bgp.isSome && !l.session.reverse.additionalPaths &&
      (U l.sender).all fun x => !blk x.network || !goodB k x ||
        (match Bgp.exportRoute k.config l.session.reverse x with
          | .ok (some e) => (match Bgp.importRoute r.config l.session e with
              | .ok (some z) => decide (z.network = dst) && decide (z.nextHop = .ip l.session.remoteIp)
              | _ => false)
          | _ => false)
  | none => false

def multiOff (r : Router) : Bool :=
  match r.bgp with
  | some p => !(Bgp.ribSettings p).multipath
  | none => false

/-- The checks on router `i`. -/
def routerChk (N : Network) (U : Nat → Array Route) (i : Nat) (r : Router) : Bool :=
  r.index == i && fwdRouterB r && N.blockRouterCheck blk U (fun _ _ => #[]) r && multiOff r &&
    connChk r && selChk r (U i) &&
    (r.base.all (outsideB blk ·.network) || noRecvChk N U r)

/-! ## The CB-graph -/

section
variable (N : Network) (U : Nat → Array Route) (e0 : Fin N.size)

def Inv (v : Fin N.size) (s : RouterState) : Prop := KeepsBlock blk (U v.val) s ∧ AllFwd s

def Q (v : Fin N.size) : Idx → RouterState → Prop
  | false => ConnQ N.routers[v]
  | true => SelQ N.routers[v]

def roots : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, own := [], concl := false }) ++
    [{ router := e0, own := [false], concl := true }]

def linkEdges (v : Fin N.size) : List (Edge N.size Idx) :=
  N.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size then
      if edgeChk N U v.val N.routers[v] l then
        some { src := ⟨l.sender, h⟩, prem := true, dst := v, own := [false], concl := true }
      else none
    else none

def edges : List (Edge N.size Idx) := (List.finRange N.size).flatMap (linkEdges N U)

end


/-! ## Facts about one update -/

/-- `exports_mem`, for a best path the router keeps for any reason. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hact : KeepOk k ks r) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  have hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s ||
      (Rib.ofRoutes ks.main).isActive r) = true := by
    rcases hact with h | h
    · simp [h]
    · simp only [selfB] at h; simp [h]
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
    · simp only [hkeep, ite_true]
      simp [he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem mainRib_routing {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y.nonRouting = false := by
  unfold mainRib at hy
  have := (Array.mem_filter.mp (mem_bestBy hy)).2
  simpa using this

/-- `localBest` keeps a route of each network it is given. -/
theorem localBest_net {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    -- After one step, `a` and every network of `acc` are still represented.
    have hstep : ∀ z, (z = a ∨ z ∈ acc) → ∃ y ∈ (
        let mech := (a.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push a
        | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc),
        y.network = z.network := by
      intro z hz
      simp only []
      split
      · rcases hz with rfl | hz
        · exact ⟨z, Array.mem_push_self, rfl⟩
        · exact ⟨z, Array.mem_push_of_mem _ hz, rfl⟩
      · rename_i i hi
        have hi' := Array.findIdx?_eq_some_iff_getElem.mp hi
        obtain ⟨hlt, hpi, _⟩ := hi'
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        have hmemset : a ∈ acc.set! i a := by
          rw [Array.set!_eq_setIfInBounds]
          have hsz : i < (acc.setIfInBounds i a).size := by simp [hlt]
          have := Array.getElem_mem hsz
          rwa [Array.getElem_setIfInBounds_self] at this
        split
        · -- `a` replaces the route at `i`, which has its network.
          rcases hz with rfl | hz
          · exact ⟨z, hmemset, rfl⟩
          · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hz
            by_cases hij : i = j
            · subst hij
              exact ⟨a, hmemset, hpi.1.symm⟩
            · refine ⟨acc[j], ?_, rfl⟩
              rw [Array.set!_eq_setIfInBounds]
              rw [← Array.getElem_setIfInBounds_ne hj hij]
              exact Array.getElem_mem _
        · rcases hz with rfl | hz
          · exact ⟨acc[i], Array.getElem_mem _, hpi.1⟩
          · exact ⟨z, hz, rfl⟩
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hstep x (Or.inl rfl))
      · exact Or.inl h
    · obtain ⟨y', hy', hy'n⟩ := hstep y (Or.inr hy)
      exact Or.inr ⟨y', hy', hy'n.trans hyx⟩

/-- At a router that receives nothing for `dst`, every BGP candidate for `dst` is originated by
redistribution, so it is not a routing route. -/
theorem cands_nonRouting {N : Network} {U : Nat → Array Route} {r : Router} {p : BgpProcess}
    (hp : r.bgp = some p) {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (h : r.bgpCandidates N.routers p X old oldMain #[] = .ok cands)
    (hc : noRecvChk N U r = true)
    (hX : ∀ l ∈ r.bgpLinks, KeepsBlock blk (U l.sender) (X l.sender))
    {y : Route} (hy : y ∈ cands) (hyb : blk y.network = true) : y.nonRouting = true := by
  simp only [noRecvChk, hp, Bool.and_eq_true] at hc
  obtain ⟨⟨hann, hagg⟩, hlinks⟩ := hc
  rcases bgpCandidates_from h hy with ⟨pol, mech, x, _, hred⟩ | ⟨a, ha, hann'⟩ |
      ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hy'⟩
  · exact redistribute_nonRouting hred
  · exfalso
    have := Array.all_eq_true'.mp hann a ha
    rw [← announcementRoute_network hann'] at this
    exact outside_of_outsideB this hyb
  · exfalso
    have hl' := Array.all_eq_true'.mp hlinks l hl
    simp only [hk, Bool.and_eq_true, Bool.not_eq_true'] at hl'
    obtain ⟨⟨hadd, hgen⟩, hU⟩ := hl'
    have hfit := received_fits hxs (hX l hl) hadd
      (fun g hg => Array.all_eq_true'.mp hgen g hg) hU hx himp
    have := hfit hyb
    simp at this
  · simp at ha
  · exfalso
    obtain ⟨a, ha, hnet⟩ := aggregateRoutes_network hys y hy'
    have := Array.all_eq_true'.mp hagg a ha
    rw [← hnet] at this
    exact outside_of_outsideB this hyb

/-! ## The verification conditions -/

section
variable {N : Network} {U : Nat → Array Route}

theorem allFwd_empty : AllFwd ({} : RouterState) := fun y hy => by
  have : ({} : RouterState).routes = #[] := rfl
  rw [this] at hy
  simp at hy

theorem states_inv {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) ∧ AllFwd (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact ⟨keepsBlock_empty, allFwd_empty⟩

theorem states_val (Y : Fin N.size → RouterState) (v : Fin N.size) : N.states Y v.val = Y v := by
  simp [Network.states]

theorem routerChk_parts {v : Fin N.size} (h : routerChk N U v.val N.routers[v] = true) :
    N.routers[v].index = v.val ∧ fwdRouterB N.routers[v] = true ∧
    N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[v] = true ∧ multiOff N.routers[v] = true ∧
    connChk N.routers[v] = true ∧ selChk N.routers[v] (U v.val) = true ∧
    (N.routers[v].base.all (outsideB blk ·.network) || noRecvChk N U N.routers[v]) = true := by
  simp only [routerChk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- An update that succeeds keeps the invariant. -/
theorem step_inv {v : Fin N.size} (hc : routerChk N U v.val N.routers[v] = true)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U w (Y w)) {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : Inv N U v st := by
  obtain ⟨hidx, hfwd, hblock, -, -, -, -⟩ := routerChk_parts hc
  have hold : KeepsBlock blk (U N.routers[v].index) (N.states Y N.routers[v].index) := by
    rw [hidx]; exact (states_inv hY v.val).1
  refine ⟨?_, step_fwd h hfwd (fun k => (states_inv hY k).2) (by simp)⟩
  have := step_block (menu := fun _ _ => #[]) h hblock hold (by simp)
    (fun l _ => (states_inv hY l.sender).1) (fun l _ => (states_inv hY l.sender).1)
    (fun l _ => (states_inv hY l.sender).1)
  rwa [hidx] at this

/-- The update of router `v`, on quiet input. -/
theorem update_step (hstep : N.stepCheck = true) (v : Fin N.size) (Y : Fin N.size → RouterState)
    {x : Input} (hx : Quiet N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update v Y x = st := by
  have hx' : x = #[] := hx
  subst hx'
  exact update_ok N hstep v Y #[] (by simp)

/-- After an update, the main RIB is a `mainRib` and has a forwarding route for each routing base
route's prefix. -/
theorem step_main_base {r : Router} {X : Nat → RouterState} {st : RouterState}
    (h : r.step N.routers X #[] = .ok st) (hf : AllFwd st) :
    (∃ rs, st.main = mainRib rs) ∧ ∀ c ∈ r.base, c.nonRouting = false →
      ∃ y ∈ st.main, y.network = c.network ∧ y.nonForwarding = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  refine ⟨⟨_, hmain⟩, fun c hc hnr => ?_⟩
  obtain ⟨y, hy, hyn⟩ : ∃ y ∈ st.main, y.network = c.network := by
    rw [hmain]; exact mainRib_nonempty ⟨c, by simp [hc], rfl, hnr⟩
  exact ⟨y, hy, hyn, hf.tables.1 y hy⟩

theorem conn_of_step {r : Router} {X : Nat → RouterState} {st : RouterState}
    (h : r.step N.routers X #[] = .ok st) (hf : AllFwd st) (hc : connChk r = true) :
    ConnQ r st := by
  obtain ⟨⟨rs, hrs⟩, hb⟩ := step_main_base h hf
  refine ⟨⟨rs, hrs⟩, fun l hl => ?_, fun c hc hnr hdst => ?_⟩
  · obtain ⟨c, hc, hcc⟩ := Array.any_eq_true'.mp (Array.all_eq_true'.mp hc l hl)
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcc
    obtain ⟨hnr, hnet⟩ := hcc
    obtain ⟨y, hy, hyn, hyf⟩ := hb _ hc hnr
    rw [hrs] at hy ⊢
    exact resolvable_mainRib hy hyf (len := c.network.len.val) (hl := c.network.len.isLt)
      (by rw [hyn]; exact hnet)
  · obtain ⟨y, hy, hyn, _⟩ := hb c hc hnr
    exact ⟨y, hy, hyn.trans hdst⟩

/-- What a router selects for `dst` after an update, it sends. -/
theorem sel_of_step {v : Fin N.size} (hc : routerChk N U v.val N.routers[v] = true)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U w (Y w)) {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st)
    {b0 : Route} (hb0 : b0 ∈ st.bgpBest) (hb0n : b0.network = dst) : SelQ N.routers[v] st := by
  obtain ⟨hidx, hfwd, hblock, hmulti, -, hsel, hrecv⟩ := routerChk_parts hc
  have hinv := step_inv hc hY h
  have hU : ∀ y ∈ st.main ++ st.bgp ++ st.bgpBest, y.network = dst → y ∈ U v.val := by
    intro y hy hyn
    exact hinv.1.1 y hy (by simp [InBlock, blk, hyn])
  have hb0U : b0 ∈ U v.val := hU b0 (by simp [hb0]) hb0n
  have hblk0 : blk b0.network = true := by simp [blk, hb0n]
  simp only [selChk, Bool.or_eq_true, Bool.and_eq_true] at hsel
  rcases hsel with ⟨hbase, hall⟩ | ⟨hall, hconn⟩
  · -- The best path is the main RIB's only route for `dst`.
    have hold : KeepsBlock blk (U N.routers[v].index) (N.states Y N.routers[v].index) := by
      rw [hidx]; exact (states_inv hY v.val).1
    obtain ⟨others, hothers, hmain⟩ := step_main_block (menu := fun _ _ => #[]) h hblock
      hbase hold (fun l _ => (states_inv hY l.sender).1)
      (fun l _ => (states_inv hY l.sender).1)
    have hnr0 : b0.nonRouting = false := by
      have := Array.all_eq_true'.mp hall b0 hb0U
      simpa [hblk0] using this
    have hmulti' : multiOff N.routers[v] = true := hmulti
    unfold multiOff at hmulti'
    cases hp : N.routers[v].bgp with
    | none => rw [hp] at hmulti'; cases hmulti'
    | some p =>
      rw [hp] at hmulti'
      have hmp : (Bgp.ribSettings p).multipath = false := by simpa using hmulti'
      have hex : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
        simp [exposed, hmp]
      rw [hp] at hmain
      simp only [hex] at hmain
      obtain ⟨y, hy, hyn⟩ : ∃ y ∈ st.main, y.network = dst := by
        rw [hmain]
        exact mainRib_nonempty
          ⟨b0, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb0, by simp [hnr0]⟩), hb0n, hnr0⟩
      rw [hmain] at hy
      have hy' := mem_mainRib hy
      rcases Array.mem_append.mp hy' with hyo | hyb
      · exact absurd (by simp [InBlock, blk, hyn]) (hothers y hyo)
      · refine ⟨y, (Array.mem_filter.mp hyb).1, hyn, Or.inl ?_, by simp only [goodB, Bool.or_eq_true]; exact Or.inr hbase⟩
        rw [hmain]; exact isActive_mainRib hy
  · -- The best path is sent from the BGP RIB, or is the main RIB's route for `dst`.
    have h0 := Array.all_eq_true'.mp hall b0 hb0U
    simp only [hblk0, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true'] at h0
    rcases h0 with h' | ⟨hnr, huniq⟩
    · exact ⟨_, hb0, hb0n, Or.inr h', by simp only [goodB, Bool.or_eq_true]; exact Or.inl h'⟩
    · have hgood : goodB N.routers[v] b0 = true := by
        simp only [Bool.or_eq_true] at hrecv
        rcases hrecv with hout | hnrc
        · simp only [goodB, Bool.or_eq_true]; exact Or.inr hout
        · exfalso
          have hmulti' : multiOff N.routers[v] = true := hmulti
          unfold multiOff at hmulti'
          cases hp : N.routers[v].bgp with
          | none => rw [hp] at hmulti'; cases hmulti'
          | some p =>
            obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
            obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
            have hb0c : b0 ∈ cands := by
              have hb0' : b0 ∈ (selectBgp (Bgp.ribSettings p)
                  (Rib.ofRoutes (N.states Y N.routers[v].index).main)
                  (N.states Y N.routers[v].index).bgp cands).2 := by rw [← hres]; exact hb0
              exact mem_selectBgp (Or.inr hb0')
            have := cands_nonRouting hp hcands hnrc (fun l _ => (states_inv hY l.sender).1) hb0c hblk0
            rw [hnr] at this; cases this
      obtain ⟨c, hc, hcc⟩ := Array.any_eq_true'.mp hconn
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcc
      obtain ⟨hcb, hcnr⟩ := hcc
      obtain ⟨⟨rs, hrs⟩, hb⟩ := step_main_base h hinv.2
      obtain ⟨y, hy, hyn, _⟩ := hb _ hc hcnr
      have hyd : y.network = dst := hyn.trans (by simpa [blk] using hcb)
      have hyU := hU y (by simp [hy]) hyd
      have hynr : y.nonRouting = false := by
        rw [hrs] at hy; exact mainRib_routing hy
      have hu := Array.all_eq_true'.mp huniq y hyU
      simp [blk, hyd, hynr] at hu
      subst hu
      refine ⟨_, hb0, hb0n, Or.inl ?_, hgood⟩
      rw [hrs] at hy ⊢
      exact isActive_mainRib hy

end

section
variable {N : Network} {U : Nat → Array Route}

theorem states_lt (Y : Fin N.size → RouterState) {k : Nat} (h : k < N.size) :
    N.states Y k = Y ⟨k, h⟩ := by
  simp [Network.states, h]

/-- A CB-edge: over a session that passes `edgeChk`, a router whose neighbor sends a best path
for `dst` selects one, and sends it. -/
theorem edge_step {v : Fin N.size} (hc : routerChk N U v.val N.routers[v] = true)
    {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) (hs : l.sender < N.size)
    (he : edgeChk N U v.val N.routers[v] l = true)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U w (Y w))
    (hsrc : SelQ N.routers[l.sender] (Y ⟨l.sender, hs⟩)) (hown : ConnQ N.routers[v] (Y v))
    {st : RouterState} (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st) :
    SelQ N.routers[v] st := by
  obtain ⟨hidx, -, -, -, -, -, -⟩ := routerChk_parts hc
  have hk : N.routers[l.sender]? = some N.routers[l.sender] := Array.getElem?_eq_getElem hs
  simp only [edgeChk, hk, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at he
  obtain ⟨⟨-, hrb⟩, ⟨hkb, hap⟩, hall⟩ := he
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hrb
  obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp hkb
  obtain ⟨b, hb, hbn, hkeep, hgood⟩ := hsrc
  have hbU : b ∈ U l.sender := (hY ⟨l.sender, hs⟩).1.1 b (by simp [hb]) (by simp [InBlock, blk, hbn])
  have hcheck := Array.all_eq_true'.mp hall b hbU
  simp only [blk, hbn, decide_true, Bool.not_true, Bool.false_or, hgood] at hcheck
  split at hcheck
  case h_2 => cases hcheck
  rename_i e hexp
  split at hcheck
  case h_2 => cases hcheck
  rename_i z himp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨hzn, hznh⟩ := hcheck
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  rw [states_lt Y hs] at hxs
  have hexs : e ∈ xs := exports_mem' hxs hpk hap hb hkeep hexp
  have hresv : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    rw [hidx, states_val]
    unfold resolvedIn
    rw [hznh]
    simp [hown.2.1 l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs
    (by rw [states_lt Y hs]; exact hxs) e hexs z himp hresv
  have hyn : y.network = dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hzn]
  obtain ⟨b0, hb0, hb0n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main) (N.states Y N.routers[v].index).bgp
      cands).2 := by rw [← hres]
  rw [← hbest] at hb0
  exact sel_of_step hc hY h hb0 (hb0n.trans hyn)

/-- The CB-root of the origin: with a connected route for `dst` in its main RIB, the router
originates `dst` in BGP, selects it, and sends it. -/
theorem orig_step {v : Fin N.size} (hc : routerChk N U v.val N.routers[v] = true)
    (ho : origChk N.routers[v] (U v.val) = true)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U w (Y w))
    (hown : ConnQ N.routers[v] (Y v))
    {st : RouterState} (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st) :
    SelQ N.routers[v] st := by
  obtain ⟨hidx, -, -, -, -, -, -⟩ := routerChk_parts hc
  unfold origChk at ho
  simp only [Bool.and_eq_true] at ho
  obtain ⟨hbase, ho⟩ := ho
  obtain ⟨c, hc', hcc⟩ := Array.any_eq_true'.mp hbase
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcc
  obtain ⟨y, hy, hyn⟩ := hown.2.2 c hc' hcc.2 (by simpa [blk] using hcc.1)
  obtain ⟨rs, hrs⟩ := hown.1
  have hynr : y.nonRouting = false := by rw [hrs] at hy; exact mainRib_routing hy
  have hyU : y ∈ U v.val := (hY v).1.1 y (by simp [hy]) (by simp [InBlock, blk, hyn])
  cases hp : N.routers[v].bgp with
  | none => rw [hp] at ho; cases ho
  | some p =>
  rw [hp] at ho
  obtain ⟨⟨name, mech⟩, hnm, hpol⟩ := List.any_eq_true.mp ho
  split at hpol
  case h_2 => cases hpol
  rename_i pol hfind
  have hy' := Array.all_eq_true'.mp hpol y hyU
  simp only [blk, hyn, decide_true, Bool.not_true, Bool.false_or, hynr] at hy'
  split at hy'
  case h_2 => cases hy'
  rename_i o hred
  have hon : o.network = dst := by simpa [blk] using hy'
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
  -- `o` is originated, so the candidates have a route for `dst`.
  have hcand : ∃ y ∈ cands, y.network = dst := by
    unfold Router.bgpCandidates at hcands
    obtain ⟨originated, horig, hcands⟩ := bind_ok hcands
    obtain ⟨_, _, hcands⟩ := bind_ok hcands
    obtain ⟨_, _, hcands⟩ := bind_ok hcands
    obtain ⟨_, _, hcands⟩ := bind_ok hcands
    obtain ⟨_, _, hcands⟩ := bind_ok hcands
    simp only [pure, Except.pure, Except.ok.injEq] at hcands
    subst hcands
    have hnm' : (name, mech) ∈ (if N.routers[v].config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
    obtain ⟨zs, hzs⟩ := collect_each horig hnm'
    have hozs : o ∈ zs := by
      simp only [hfind] at hzs
      have hyl : y ∈ (N.states Y N.routers[v].index).main.toList := by
        rw [hidx, states_val]; exact Array.mem_toList_iff.mpr hy
      exact collect_mem hzs hyl (zs := #[o]) (by rw [hred]; rfl)
        (by simp)
    have hoo := collect_mem horig hnm' hzs hozs
    obtain ⟨y1, hy1, hy1n⟩ := localBest_net (p := p) hoo
    obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source
      (Array.mem_append_left _ (Array.mem_append_left _ hy1) : y1 ∈ _ ++ _ ++ _)
    refine ⟨y2, hy2, ?_⟩
    have := congrArg Prod.fst hy2k
    simp only [sourceKey] at this
    rw [this, hy1n, hon]
  obtain ⟨y3, hy3, hy3n⟩ := hcand
  obtain ⟨b0, hb0, hb0n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hy3
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main) (N.states Y N.routers[v].index).bgp
      cands).2 := by rw [← hres]
  rw [← hbest] at hb0
  exact sel_of_step hc hY h hb0 (hb0n.trans hy3n)

end

section
variable {N : Network} {U : Nat → Array Route} {e0 : Fin N.size}

theorem mem_roots {r : Root N.size Idx} (h : r ∈ roots N e0) :
    (∃ v, r = { router := v, own := [], concl := false }) ∨
      r = { router := e0, own := [false], concl := true } := by
  simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton] at h
  rcases h with ⟨v, rfl⟩ | rfl
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr rfl

theorem mem_edges {e : Edge N.size Idx} (h : e ∈ edges N U) :
    ∃ v : Fin N.size, ∃ l ∈ N.routers[v].bgpLinks, ∃ hs : l.sender < N.size,
      edgeChk N U v.val N.routers[v] l = true ∧
      e = { src := ⟨l.sender, hs⟩, prem := true, dst := v, own := [false], concl := true } := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and] at h
  obtain ⟨v, hv⟩ := h
  simp only [linkEdges, List.mem_filterMap] at hv
  obtain ⟨l, hl, hle⟩ := hv
  split at hle
  · rename_i hs
    split at hle
    · rename_i hc
      simp only [Option.some.injEq] at hle
      exact ⟨v, l, Array.mem_toList_iff.mp hl, hs, hc, hle.symm⟩
    · cases hle
  · cases hle

variable (hstep : N.stepCheck = true)
  (hchk : ∀ v : Fin N.size, routerChk N U v.val N.routers[v] = true)
  (horig : origChk N.routers[e0] (U e0.val) = true)

/-- **The CB-graph.** -/
def graph : SystemCBGraph N.system (Quiet N) Idx ({} : RouterState) where
  Inv := Inv N U
  Q := Q N
  roots := roots N e0
  edges := edges N U
  edge_ne e he := by
    obtain ⟨v, l, _, hs, hc, rfl⟩ := mem_edges he
    simp only [edgeChk, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    intro heq
    exact hc.1.1 (congrArg Fin.val heq)
  inv_empty _ := ⟨keepsBlock_empty, allFwd_empty⟩
  inv_update v Y x hx hY := by
    obtain ⟨st, hst, hupd⟩ := update_step hstep v Y hx
    show Inv N U v (N.system.update v Y x)
    rw [hupd]
    exact step_inv (hchk v) hY hst
  root_update r hr Y x hx hY hown := by
    rcases mem_roots hr with ⟨v, rfl⟩ | rfl
    · obtain ⟨st, hst, hupd⟩ := update_step hstep v Y hx
      show ConnQ N.routers[v] (N.system.update v Y x)
      rw [hupd]
      exact conn_of_step hst (step_inv (hchk v) hY hst).2 (routerChk_parts (hchk v)).2.2.2.2.1
    · obtain ⟨st, hst, hupd⟩ := update_step hstep e0 Y hx
      show SelQ N.routers[e0] (N.system.update e0 Y x)
      rw [hupd]
      exact orig_step (hchk e0) horig hY (hown false (by simp)) hst
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨v, l, hl, hs, hc, rfl⟩ := mem_edges he
    obtain ⟨st, hst, hupd⟩ := update_step hstep v Y hx
    show SelQ N.routers[v] (N.system.update v Y x)
    rw [hupd]
    exact edge_step (hchk v) hl hs hc hY hsrc (hown false (by simp)) hst

include hstep hchk horig in
/-- **The property**, from the checks: every edge router selects a route for `dst`, when the
links of any `k` sessions fail, if each edge router ends more than `k` disjoint chains. -/
theorem reach_of_checks (targets : List (Fin N.size × Idx))
    (htargets : ∀ i, IsEdge N i → (i, true) ∈ targets) (k : Nat)
    (cert : Fin N.size × Idx → List Chain)
    (hcert : targets.all (fun f => chainsOk (roots N e0) (edges N U) k f.1 f.2 (cert f)) = true)
    (hnoself : ∀ i : Fin N.size, ∀ l ∈ N.routers[i].bgpLinks, l.sender ≠ i.val)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2) (hk : F.length ≤ k) :
    N.system.EventuallyStableExcept (bothWays N F) (Quiet N) N.init
      (ReachDespiteFailures.Requirement N) := by
  have hX : ∀ v, (graph hstep hchk horig).Inv v (N.init v) :=
    fun _ => ⟨keepsBlock_empty, allFwd_empty⟩
  refine (graph hstep hchk horig).eventuallyStable_chains hX targets k cert
    (fun f hf => List.all_eq_true.mp hcert f hf) _ ?_ (bothWays N F) F hk ?_
  · intro Y _ hQ i hi
    obtain ⟨b, hb, hbn, _⟩ := hQ (i, true) (htargets i hi)
    exact ⟨b, hb, hbn⟩
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨l, hl, hlj⟩ := hF _ hij
    have hne : i ≠ j := fun h => hnoself i l hl (by rw [hlj, h])
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
    · exact ⟨Ne.symm hne, (i, j), hij, by simp [sameLink]⟩

end

/-! ## All the checks, as one Boolean -/

section
variable (N : Network) (U : Nat → Array Route) (e0 : Fin N.size)

def isEdgeB (i : Fin N.size) : Bool := tier (hostOf N i) == some 0

def targetsOf : List (Fin N.size × Idx) :=
  ((List.finRange N.size).filter (isEdgeB N)).map (·, true)

def routersOkB : Bool :=
  (List.finRange N.size).all fun v => routerChk N U v.val N.routers[v]

def noSelfB : Bool :=
  (List.finRange N.size).all fun i => N.routers[i].bgpLinks.all fun l => l.sender != i.val

/-- The positions of the CB-edges, by source and router. -/
def edgeIndex (E : List (Edge N.size Idx)) : Std.HashMap (Nat × Nat) Nat :=
  E.zipIdx.foldl (fun m (e, j) => m.insert (e.src.val, e.dst.val) j) {}

/-- The chains to router `v` (not trusted: `chainsOk` checks them). The root at position
`N.size` is the origin's; through each neighbor `a` of `v` with a CB-edge to `v`, one chain:
`e0 → a → v`, or `e0 → a0 → c → a → v` through the first suitable `c` and `a0`. -/
def chainsFor (m : Std.HashMap (Nat × Nat) Nat) (k : Nat) (v : Fin N.size) : List Chain :=
  if v = e0 then List.replicate (k + 1) { root := N.size, edges := [] } else
  N.routers[v].bgpLinks.toList.filterMap fun l => do
    let a := l.sender
    let j4 ← m[(a, v.val)]?
    match m[(e0.val, a)]? with
    | some j1 => some { root := N.size, edges := [j1, j4] }
    | none =>
      (N.routers[a]?.map (·.bgpLinks.toList)).getD [] |>.findSome? fun lc => do
        let c := lc.sender
        let j3 ← m[(c, a)]?
        (N.routers[c]?.map (·.bgpLinks.toList)).getD [] |>.findSome? fun la => do
          let j2 ← m[(la.sender, c)]?
          let j1 ← m[(e0.val, la.sender)]?
          some { root := N.size, edges := [j1, j2, j3, j4] }

/-- Every target ends more than `k` disjoint chains. -/
@[noinline] def chainsAllWith (R : List (Root N.size Idx)) (E : List (Edge N.size Idx))
    (m : Std.HashMap (Nat × Nat) Nat) (targets : List (Fin N.size × Idx)) (k : Nat) : Bool :=
  targets.all fun f => chainsOk R E k f.1 f.2 (chainsFor N e0 m k f.1)

@[noinline] def chainsAllE (R : List (Root N.size Idx)) (E : List (Edge N.size Idx))
    (targets : List (Fin N.size × Idx)) (k : Nat) : Bool :=
  chainsAllWith N e0 R E (edgeIndex N E) targets k

def allChecksB (k : Nat) : Bool :=
  N.stepCheck && routersOkB N U && origChk N.routers[e0] (U e0.val) &&
    chainsAllE N e0 (roots N e0) (edges N U) (targetsOf N) k &&
    noSelfB N

theorem reach_of_allChecks (k : Nat) (h : allChecksB N U e0 k = true)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2) (hk : F.length ≤ k) :
    N.system.EventuallyStableExcept (bothWays N F) (Quiet N) N.init
      (ReachDespiteFailures.Requirement N) := by
  simp only [allChecksB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hstep, hrouters⟩, horig⟩, hchains⟩, hnoself⟩ := h
  have hchk : ∀ v : Fin N.size, routerChk N U v.val N.routers[v] = true :=
    fun v => List.all_eq_true.mp hrouters v (List.mem_finRange v)
  refine reach_of_checks (U := U) (e0 := e0) hstep hchk horig (targetsOf N) ?_ k
    (fun f => chainsFor N e0 (edgeIndex N (edges N U)) k f.1) hchains ?_ F hF hk
  · intro i hi
    refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩, rfl⟩
    simp only [isEdgeB, beq_iff_eq]
    exact hi
  · intro i l hl
    have := Array.all_eq_true'.mp (List.all_eq_true.mp hnoself i (List.mem_finRange i)) l hl
    simpa using this

end

end FatTree.Trial
