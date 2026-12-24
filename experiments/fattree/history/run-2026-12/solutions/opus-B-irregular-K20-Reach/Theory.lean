import LeanBatfishLib
import experiments.fattree.spec.Properties.Reach

/-!
# A CB-graph for reaching the destination, on any network

Generic part of the proof: for a network `N` and a list of routes `U k` for each router `k`
(what router `k` can hold for the destination), the invariant, the converged predicates and
the CB-graph (`graph`), with its verification conditions proved from checks computed on the
network (`Checks`). The concrete network only has to pass the checks.

* `Inv v`: the router keeps the destination's block in `U v` (`KeepsBlock`) and every route it
  holds is usable for forwarding (`AllFwd`).
* `Q v .conn`: the main RIB has a forwarding route for each prefix of the router's base routes
  (connected and local routes): next hops of its neighbors resolve. A root of every router.
* `Q v .route`: the router selects a BGP route for the destination that it sends on.
  A root at the origin, and an edge over each session whose sender's routes in `U` are all
  exported, imported and resolved.
-/

namespace FatTree.ReachCB

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph Reasoning

/-- The block of the destination. -/
def blk (p : Prefix) : Bool := decide (p = dst)

/-- The converged predicates of a router. -/
inductive Idx where
  | conn
  | route
  deriving DecidableEq, Repr, Hashable

/-! ## Lemmas about one update -/

/-- A router sends the export of each best path it keeps for export: active in its main RIB,
or originated by itself on a router that exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hact : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self))
    {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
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
    · rcases hact with h | ⟨h1, h2⟩
      · simp [h, he, bind, Except.bind, pure, Except.pure]
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- A fold whose steps keep a route of each network they have seen keeps a route of `x`'s
network once it has seen `x`. -/
theorem foldl_network {f : Array Route → Route → Array Route} {x : Route}
    (h1 : ∀ acc a, ∀ z ∈ acc, ∃ w ∈ f acc a, w.network = z.network)
    (h2 : ∀ acc a, ∃ w ∈ f acc a, w.network = a.network) :
    ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | h
    · cases h
    · exact h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨z, hz, hzx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (h2 acc x)
      · exact Or.inl h
    · obtain ⟨w, hw, hwz⟩ := h1 acc a z hz
      exact Or.inr ⟨w, hw, hwz.trans hzx⟩

/-- `localBest` keeps a route of each network it is given. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_network ?_ ?_ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  · intro acc a z hz
    dsimp only
    split
    · exact ⟨z, Array.mem_push_of_mem _ hz, rfl⟩
    · rename_i i hi
      split
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
        obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        simp only [Array.set!_eq_setIfInBounds]
        by_cases hij : i = j
        · subst hij
          refine ⟨a, Array.mem_setIfInBounds hlt, ?_⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          exact hp.1.symm
        · refine ⟨acc[j], ?_, rfl⟩
          rw [Array.mem_iff_getElem]
          exact ⟨j, by simpa using hj, Array.getElem_setIfInBounds_ne hj hij⟩
      · exact ⟨z, hz, rfl⟩
  · intro acc a
    dsimp only
    split
    · exact ⟨a, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hp, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      split
      · simp only [Array.set!_eq_setIfInBounds]
        exact ⟨a, Array.mem_setIfInBounds hlt, rfl⟩
      · exact ⟨acc[i], Array.getElem_mem hlt, hp.1⟩

/-! ## The predicates and the checks -/

section
variable (N : Network) (U : Nat → Array Route)

/-- A route that can be a BGP candidate: originated into BGP (and so non-routing), or learned
over a BGP session. -/
def bgpLikeB (y : Route) : Bool :=
  y.nonRouting || y.protocol == .bgp || y.protocol == .ibgp

/-- The invariant: the routes for the destination are among `U v`, every route is usable for
forwarding, and every best path can be a BGP candidate. -/
def Inv (v : Fin N.size) (X : RouterState) : Prop :=
  KeepsBlock blk (U v.val) X ∧ AllFwd X ∧ ∀ b ∈ X.bgpBest, bgpLikeB b = true

/-- The main RIB has a forwarding route for the prefix of each of the router's base routes. -/
def QConn (r : Router) (X : RouterState) : Prop :=
  ∃ rs, X.main = mainRib rs ∧ ∀ y ∈ r.base, y.nonRouting = false → y.nonForwarding = false →
    ∃ y' ∈ X.main, y'.network = y.network ∧ y'.nonForwarding = false

/-- Router `r` in state `X` sends on its best path `b`. -/
def Sends (r : Router) (X : RouterState) (b : Route) : Prop :=
  (Rib.ofRoutes X.main).isActive b = true ∨
    (r.config.exportBgpFromBgpRib = true ∧ b.bgp.map (·.receivedFrom) = some .self)

/-- The router selects a route for the destination and sends it on. -/
def QRoute (r : Router) (X : RouterState) : Prop :=
  ∃ b ∈ X.bgpBest, b.network = dst ∧ Sends r X b

/-- The converged predicates. -/
def Q (v : Fin N.size) : Idx → RouterState → Prop
  | .conn => QConn N.routers[v]
  | .route => QRoute N.routers[v]

/-- The next hop of `z` resolves through a base route of `r`. -/
def resolvesB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => r.base.any fun y =>
      !y.nonRouting && !y.nonForwarding && decide (y.network = Prefix.make nh y.network.len)
  | _ => true

/-- Every route for the destination that the sender of `l` may hold, it exports over `l`, and
`r` imports it with a next hop that resolves. -/
def linkOk (r : Router) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | some k => k.bgp.isSome && !l.session.reverse.additionalPaths &&
      (U l.sender).all fun x => !blk x.network || !bgpLikeB x ||
        match Bgp.exportRoute k.config l.session.reverse x with
        | .ok (some e) => match Bgp.importRoute r.config l.session e with
          | .ok (some z) => resolvesB r z
          | _ => false
        | _ => false
  | none => false

/-- A router that learns the destination over BGP only. -/
def learnerOk (r : Router) : Bool :=
  (match r.bgp with | some p => !(Bgp.ribSettings p).multipath | none => false) &&
  r.base.all (outsideB blk ·.network) &&
  (U r.index).all fun x => !blk x.network || !x.nonRouting

/-- The origin of the destination: one of its origination policies originates in BGP any
route for it the main RIB may hold, and it sends on any best path it may hold for it. -/
def originOk (r : Router) : Bool :=
  r.config.exportBgpFromBgpRib &&
  (match r.bgp with
   | some p => !(Bgp.ribSettings p).multipath &&
     (bgpOrigination r.config p).any fun (name, mech) =>
       match name.bind r.config.routingPolicies.find? with
       | some pol => (U r.index).all fun x => !blk x.network || x.nonRouting ||
           match Bgp.redistribute r.config p pol mech x with
           | .ok (some _) => true
           | _ => false
       | none => false
   | none => false) &&
  r.base.any (fun y => blk y.network && !y.nonRouting && !y.nonForwarding) &&
  (U r.index).all fun x => !blk x.network || !bgpLikeB x ||
    x.bgp.map (·.receivedFrom) == some .self

/-- The CB-edges into router `v`: over each session whose sender's routes all get through. -/
def edgesAt (v : Fin N.size) : List (Edge N.size Idx) :=
  if learnerOk U N.routers[v] then
    N.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < N.size then
        if l.sender ≠ v.val ∧ linkOk N U N.routers[v] l = true then
          some { src := ⟨l.sender, h⟩, prem := .route, dst := v, own := [.conn], concl := .route }
        else none
      else none
  else []

def edges : List (Edge N.size Idx) := (List.finRange N.size).flatMap (edgesAt N U)

/-- The CB-roots: every router reaches `.conn`; the origin reaches `.route`. -/
def roots (e00 : Fin N.size) : List (Root N.size Idx) :=
  { router := e00, own := [.conn], concl := .route } ::
    (List.finRange N.size).map fun v => { router := v, concl := .conn }

/-- The checks on the network. -/
def checksB (e00 : Fin N.size) : Bool :=
  N.stepCheck &&
  (List.finRange N.size).all (fun v =>
    decide (N.routers[v].index = v.val) &&
    N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[v] &&
    fwdRouterB N.routers[v] && N.routers[v].announcements.isEmpty &&
    (match N.routers[v].bgp with | some p => p.aggregates.isEmpty | none => true)) &&
  originOk U N.routers[e00]

end

/-! ## The verification conditions -/

section VCs
variable {N : Network} {U : Nat → Array Route} {e00 : Fin N.size}

theorem states_val (Y : Fin N.size → RouterState) (v : Fin N.size) :
    N.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, Every, RouterState.routes]

theorem states_inv {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) ∧ AllFwd (N.states Y k) := by
  unfold Network.states
  split
  · rename_i h; exact ⟨(hY ⟨k, h⟩).1, (hY ⟨k, h⟩).2.1⟩
  · exact ⟨keepsBlock_empty, allFwd_empty⟩

structure Checks (N : Network) (U : Nat → Array Route) (e00 : Fin N.size) : Prop where
  step : N.stepCheck = true
  index : ∀ v : Fin N.size, N.routers[v].index = v.val
  block : ∀ v : Fin N.size, N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[v] = true
  fwd : ∀ v : Fin N.size, fwdRouterB N.routers[v] = true
  ann : ∀ v : Fin N.size, N.routers[v].announcements = #[]
  agg : ∀ v : Fin N.size, ∀ p, N.routers[v].bgp = some p → p.aggregates = #[]
  origin : originOk U N.routers[e00] = true

theorem checks_of (h : checksB N U e00 = true) : Checks N U e00 := by
  simp only [checksB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  obtain ⟨⟨hs, hall⟩, ho⟩ := h
  refine ⟨hs, fun v => (hall v).1.1.1.1, fun v => (hall v).1.1.1.2, fun v => (hall v).1.1.2,
    fun v => by simpa using (hall v).1.2, fun v p hp => ?_, ho⟩
  have := (hall v).2
  rw [hp] at this
  simpa using this

/-- An imported route is a BGP route. -/
theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) : y.protocol = .bgp ∨ y.protocol = .ibgp := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals (try (subst h; split <;> simp; done))
  all_goals
    subst h
    first
    | (simp; done)
    | (split <;> simp; done)
    | (rw [Policy.process_protocol (by assumption)]; simp; done)
    | (rw [Policy.process_protocol (by assumption)]; split <;> simp)

/-- Without announcements, aggregates and input, every BGP candidate is originated into BGP or
learned over a session. -/
theorem cands_bgpLike {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain #[] = .ok cands) (hann : r.announcements = #[])
    (hagg : p.aggregates = #[]) : ∀ y ∈ cands, bgpLikeB y = true := by
  intro y hy
  rcases bgpCandidates_from h hy with ⟨pol, mech, x, hx, hr⟩ | ⟨a, ha, _⟩ |
    ⟨l, hl, k, hk, xs, hxs, x, hx, hi⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
  · simp [bgpLikeB, redistribute_nonRouting hr]
  · simp [hann] at ha
  · rcases importRoute_protocol hi with h1 | h1 <;> simp [bgpLikeB, h1]
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy
    simp [hagg] at ha

variable (hc : Checks N U e00)
include hc

theorem update_eq (v : Fin N.size) (Y : Fin N.size → RouterState) {x : Input}
    (hx : Quiet N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st ∧ N.system.update v Y x = st :=
  update_ok N hc.step v Y x (by simp [Quiet] at hx; simp [hx])

theorem step_inv {v : Fin N.size} {Y : Fin N.size → RouterState} {x : Input} (hx : Quiet N v x)
    (hY : ∀ w, Inv N U w (Y w)) {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) x = .ok st) : Inv N U v st := by
  have hidx := hc.index v
  have hx' : x = #[] := hx
  subst hx'
  refine ⟨?_, ?_, ?_⟩
  · have := step_block h (hc.block v) (by rw [hidx]; exact (states_inv hY _).1) (by simp)
      (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
      (fun l _ => (states_inv hY _).1)
    rwa [hidx] at this
  · exact step_fwd h (hc.fwd v) (fun k => (states_inv hY k).2) (by simp)
  · obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
    cases hp : N.routers[v].bgp with
    | none =>
      unfold Router.bgpStep at hbgp
      rw [hp] at hbgp
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hbgp
      simp [← hbgp.2]
    | some p =>
      obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
      intro b hb
      have hsnd := congrArg Prod.snd hsel
      simp only at hsnd
      rw [hsnd] at hb
      exact cands_bgpLike hcands (hc.ann v) (hc.agg v p hp) b (mem_selectBgp (Or.inr hb))

theorem inv_update (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Quiet N v x) (hY : ∀ w, Inv N U w (Y w)) : Inv N U v (N.system.update v Y x) := by
  obtain ⟨st, h, heq⟩ := update_eq hc v Y hx
  rw [heq]
  exact step_inv hc hx hY h

/-- In every update, the main RIB gets a forwarding route for each base route's prefix. -/
theorem conn_update (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Quiet N v x) (hY : ∀ w, Inv N U w (Y w)) :
    QConn N.routers[v] (N.system.update v Y x) := by
  obtain ⟨st, h, heq⟩ := update_eq hc v Y hx
  rw [heq]
  have hinv := step_inv hc hx hY h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  refine ⟨_, hmain, fun y hy hnr _ => ?_⟩
  obtain ⟨y', hy', hn⟩ : ∃ y' ∈ st.main, y'.network = y.network := by
    rw [hmain]
    refine mainRib_nonempty ⟨y, ?_, rfl, hnr⟩
    iterate 5 apply Array.mem_append_left
    exact hy
  exact ⟨y', hy', hn, hinv.2.1.tables.1 y' hy'⟩

end VCs

section Edges
variable {N : Network} {U : Nat → Array Route}

theorem mem_U_of_best {k : Nat} {X : RouterState} (h : KeepsBlock blk (U k) X) {b : Route}
    (hb : b ∈ X.bgpBest) (hn : b.network = dst) : b ∈ U k :=
  (Every.ofKeeps h).2.2.1 b hb (by simp [InBlock, blk, hn])

theorem mem_U_of_main {k : Nat} {X : RouterState} (h : KeepsBlock blk (U k) X) {b : Route}
    (hb : b ∈ X.main) (hn : b.network = dst) : b ∈ U k :=
  (Every.ofKeeps h).1 b hb (by simp [InBlock, blk, hn])

theorem mem_edges {e : Edge N.size Idx} (he : e ∈ edges N U) :
    ∃ l ∈ N.routers[e.dst].bgpLinks, l.sender = e.src.val ∧ e.src ≠ e.dst ∧
      learnerOk U N.routers[e.dst] = true ∧ linkOk N U N.routers[e.dst] l = true ∧
      e.prem = .route ∧ e.own = [.conn] ∧ e.concl = .route := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and] at he
  obtain ⟨v, hv⟩ := he
  unfold edgesAt at hv
  split at hv
  · rename_i hlearn
    simp only [List.mem_filterMap] at hv
    obtain ⟨l, hl', hsome⟩ := hv
    split at hsome
    · split at hsome
      · rename_i hok
        simp only [Option.some.injEq] at hsome
        subst hsome
        refine ⟨l, Array.mem_toList_iff.mp hl', rfl, ?_, hlearn, hok.2, rfl, rfl, rfl⟩
        intro h
        apply hok.1
        have := congrArg Fin.val h
        simpa using this
      · cases hsome
    · cases hsome
  · cases hv

theorem linkOk_spec {r : Router} {l : BgpLink} (h : linkOk N U r l = true) :
    ∃ k, N.routers[l.sender]? = some k ∧ (∃ pk, k.bgp = some pk) ∧
      l.session.reverse.additionalPaths = false ∧
      ∀ x ∈ U l.sender, blk x.network = true → bgpLikeB x = true → ∃ e z,
        Bgp.exportRoute k.config l.session.reverse x = .ok (some e) ∧
        Bgp.importRoute r.config l.session e = .ok (some z) ∧ resolvesB r z = true := by
  unfold linkOk at h
  split at h
  · rename_i k hk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true] at h
    obtain ⟨⟨hb, hap⟩, hall⟩ := h
    refine ⟨k, hk, Option.isSome_iff_exists.mp hb, hap, fun x hx hxb hxl => ?_⟩
    have := (hall x hx).resolve_left (by simp [hxb, hxl])
    split at this
    · rename_i e he
      split at this
      · rename_i z hz
        exact ⟨e, z, he, hz, this⟩
      · cases this
    · cases this
  · cases h

/-- A next hop that resolves through a base route resolves in a main RIB that has that base
route's prefix. -/
theorem resolved_of {r : Router} {X : RouterState} (hown : QConn r X) {z : Route}
    (hz : resolvesB r z = true) : resolvedIn (Rib.ofRoutes X.main) z = true := by
  unfold resolvesB at hz
  unfold resolvedIn
  split
  · rename_i nh hnh
    rw [hnh] at hz
    simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hz
    obtain ⟨y, hy, ⟨hnr, hnf⟩, hnet⟩ := hz
    obtain ⟨rs, hrs, hall⟩ := hown
    obtain ⟨y', hy', hn, hf⟩ := hall y hy hnr hnf
    rw [hrs] at hy' ⊢
    have := resolvable_mainRib hy' hf y.network.len.isLt (ip := nh) (by rw [hn]; exact hnet)
    simp [this]
  · rfl

variable {e00 : Fin N.size} (hc : Checks N U e00)
include hc

theorem route_edge (e : Edge N.size Idx) (he : e ∈ edges N U) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Quiet N e.dst x) (hY : ∀ w, Inv N U w (Y w))
    (hsrc : QRoute N.routers[e.src] (Y e.src)) (hown : QConn N.routers[e.dst] (Y e.dst)) :
    QRoute N.routers[e.dst] (N.system.update e.dst Y x) := by
  obtain ⟨l, hl, hsend, _, hlearn, hlink, -, -, -⟩ := mem_edges he
  obtain ⟨st, h, heq⟩ := update_eq hc e.dst Y hx
  rw [heq]
  have hinv := step_inv hc hx hY h
  have hidx := hc.index e.dst
  simp only [learnerOk, Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true,
    Bool.not_eq_true'] at hlearn
  obtain ⟨⟨hmp, hbase⟩, hU⟩ := hlearn
  cases hp : N.routers[e.dst].bgp with
  | none =>
    have hp' : N.routers[e.dst.val].bgp = none := hp
    simp [hp'] at hmp
  | some p =>
  have hp' : N.routers[e.dst.val].bgp = some p := hp
  have hmp' : (Bgp.ribSettings p).multipath = false := by revert hmp; simp [hp']
  -- The sender sends its best path, and the receiver imports it.
  obtain ⟨k, hk, ⟨pk, hpk⟩, hap, hall⟩ := linkOk_spec hlink
  have hk' : N.routers[l.sender]? = some N.routers[e.src] := by
    rw [hsend]; simp
  rw [hk'] at hk
  cases hk
  obtain ⟨b, hb, hbn, hbs⟩ := hsrc
  have hbU : b ∈ U l.sender := hsend ▸ mem_U_of_best (hY e.src).1 hb hbn
  obtain ⟨e', z, he', hz, hres⟩ := hall b hbU (by simp [blk, hbn]) ((hY e.src).2.2 b hb)
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts h
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk'
  have hxs' := hxs
  rw [hsend, states_val] at hxs'
  have hexp := exports_mem' hxs' hpk hap hb hbs he'
  have hresolved : resolvedIn (Rib.ofRoutes (N.states Y N.routers[e.dst].index).main) z = true := by
    rw [hidx, states_val]
    exact resolved_of hown hres
  obtain ⟨y, hy, hyk⟩ :=
    (bgpCandidates_mem hcands).2 l hl _ hk' xs hxs e' hexp z hz hresolved
  have hyn : y.network = dst :=
    (congrArg Prod.fst hyk).trans ((importRoute_network hz).1.trans
      ((exportRoute_network he').1.trans hbn))
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[e.dst].index).main)
    (old := (N.states Y N.routers[e.dst].index).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[e.dst].index).main)
      (N.states Y N.routers[e.dst].index).bgp cands).2 := by
    rw [← hsel]
  rw [← hbest] at hb'
  -- The receiver's main RIB takes a route of its best paths.
  have hold := states_inv (N := N) (U := U) hY
  obtain ⟨others, hothers, hmain⟩ := step_main_block h (hc.block e.dst)
    (Array.all_eq_true'.mpr hbase) (hold _).1 (fun l _ => (hold _).1) (fun l _ => (hold _).1)
  simp only [hp, exposed, hmp', Bool.not_false, ite_true] at hmain
  have hb'U : b' ∈ U e.dst.val := mem_U_of_best hinv.1 hb' (hb'n.trans hyn)
  have hnr : b'.nonRouting = false := by
    rcases hU b' (hidx ▸ hb'U) with h1 | h1
    · simp [blk, hb'n.trans hyn] at h1
    · exact h1
  obtain ⟨y', hy', hy'n⟩ : ∃ y' ∈ st.main, y'.network = dst := by
    rw [hmain]
    exact mainRib_nonempty ⟨b', Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hnr]⟩),
      hb'n.trans hyn, hnr⟩
  have hy'm := hy'
  rw [hmain] at hy'm
  rcases Array.mem_append.mp (mem_mainRib hy'm) with ho | hf
  · exact absurd (by simp [InBlock, blk, hy'n]) (hothers y' ho)
  · refine ⟨y', (Array.mem_filter.mp hf).1, hy'n, Or.inl ?_⟩
    rw [hmain]
    exact isActive_mainRib hy'm

end Edges

section Root
variable {N : Network} {U : Nat → Array Route}

/-- The candidates include, for a route that a `network` statement originates, a route for its
network. -/
theorem bgpCandidates_network {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hmem : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x z : Route} (hx : x ∈ old.main)
    (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, h1, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  unfold bgpOrigination at hmem
  obtain ⟨zs, hzs⟩ := collect_each h1 hmem
  have hzs' := hzs
  simp only [hpol] at hzs'
  have hz' : z ∈ zs := collect_mem hzs' (Array.mem_toList_iff.mpr hx) (zs := #[z])
    (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  have hzo : z ∈ originated := collect_mem h1 hmem hzs hz'
  obtain ⟨w, hw, hwn⟩ := localBest_network (p := p) hzo
  obtain ⟨y, hy, hyk⟩ := evictSameSource_source
    (Array.mem_append_left aggs (Array.mem_append_left _ hw))
  exact ⟨y, hy, (congrArg Prod.fst hyk).trans hwn⟩

theorem nonRouting_of_mainRib {rs : Array Route} {y : Route} (h : y ∈ mainRib rs) :
    y.nonRouting = false := by
  unfold mainRib at h
  have := (Array.mem_filter.mp (mem_bestBy h)).2
  simpa using this

variable {e00 : Fin N.size} (hc : Checks N U e00)
include hc

theorem route_root (Y : Fin N.size → RouterState) (x : Input) (hx : Quiet N e00 x)
    (hY : ∀ w, Inv N U w (Y w)) (hown : QConn N.routers[e00] (Y e00)) :
    QRoute N.routers[e00] (N.system.update e00 Y x) := by
  obtain ⟨st, h, heq⟩ := update_eq hc e00 Y hx
  rw [heq]
  have hinv := step_inv hc hx hY h
  have hidx := hc.index e00
  have ho := hc.origin
  unfold originOk at ho
  simp only [Bool.and_eq_true, Array.any_eq_true', Array.all_eq_true', Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at ho
  obtain ⟨⟨⟨hexp, hproc⟩, ⟨y0, hy0, ⟨hy0b, hnr0⟩, hnf0⟩⟩, hsel⟩ := ho
  cases hp : N.routers[e00].bgp with
  | none =>
    have hp' : N.routers[e00.val].bgp = none := hp
    rw [hp] at hproc; simp at hproc
  | some p =>
  have hp' : N.routers[e00.val].bgp = some p := hp
  rw [hp] at hproc
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at hproc
  obtain ⟨hmp, ⟨name, mech⟩, hmem, hproc⟩ := hproc
  cases hpol : name.bind N.routers[e00].config.routingPolicies.find? with
  | none =>
    rw [hpol] at hproc; simp at hproc
  | some pol =>
  rw [hpol] at hproc
  simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at hproc
  -- The origin's old main RIB has a route for the destination, which it originates in BGP.
  obtain ⟨rs, hrs, hall⟩ := hown
  have hy0n : y0.network = dst := by simpa [blk] using hy0b
  obtain ⟨y', hy', hy'n, _⟩ := hall y0 hy0 hnr0 hnf0
  have hy'U : y' ∈ U e00.val := mem_U_of_main (hY e00).1 hy' (hy'n.trans hy0n)
  have hy'r : y'.nonRouting = false := by rw [hrs] at hy'; exact nonRouting_of_mainRib hy'
  obtain ⟨z, hz⟩ : ∃ z, Bgp.redistribute N.routers[e00].config p pol mech y' = .ok (some z) := by
    have := hproc y' (hidx ▸ hy'U)
    rcases this with (h1 | h1) | h1
    · simp [blk, hy'n.trans hy0n] at h1
    · simp [hy'r] at h1
    · revert h1
      cases Bgp.redistribute N.routers[e00].config p pol mech y' with
      | error => simp
      | ok o => cases o with
        | none => simp
        | some z => intro _; exact ⟨z, rfl⟩
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, hmain⟩ := step_parts h
  obtain ⟨cands, hcands, hsel'⟩ := Router.bgpStep_cands hp hbgp
  have hy'old : y' ∈ (N.states Y N.routers[e00].index).main := by
    rw [hidx, states_val]; exact hy'
  obtain ⟨y, hy, hyn⟩ := bgpCandidates_network hcands hmem hpol hy'old hz
  have hyn' : y.network = dst := hyn.trans ((redistribute_network hz).trans (hy'n.trans hy0n))
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[e00].index).main)
    (old := (N.states Y N.routers[e00].index).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[e00].index).main)
      (N.states Y N.routers[e00].index).bgp cands).2 := by
    rw [← hsel']
  rw [← hbest] at hb
  have hbn' : b.network = dst := hbn.trans hyn'
  have hbU : b ∈ U e00.val := mem_U_of_best hinv.1 hb hbn'
  refine ⟨b, hb, hbn', Or.inr ⟨hexp, ?_⟩⟩
  rcases hsel b (hidx ▸ hbU) with (h1 | h1) | h1
  · simp [blk, hbn'] at h1
  · simp [hinv.2.2 b hb] at h1
  · exact h1

end Root

/-! ## The CB-graph -/

section Graph
variable (N : Network) (U : Nat → Array Route) (e00 : Fin N.size)

/-- The CB-graph of the network, given the checks. -/
def graph (hc : Checks N U e00) : SystemCBGraph N.system (Quiet N) Idx ({} : RouterState) where
  Inv := Inv N U
  Q := Q N
  roots := roots N e00
  edges := edges N U
  edge_ne e he := by
    obtain ⟨_, _, _, hne, _⟩ := mem_edges he
    exact hne
  inv_empty _ := ⟨keepsBlock_empty, allFwd_empty, by simp⟩
  inv_update v Y x hx hY := inv_update hc v Y x hx hY
  root_update r hr Y x hx hY hown := by
    simp only [roots, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with rfl | ⟨v, rfl⟩
    · exact route_root hc Y x hx hY (hown .conn (by simp))
    · exact conn_update hc v Y x hx hY
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨_, _, _, _, _, _, hprem, hown', hconcl⟩ := mem_edges he
    rw [hprem] at hsrc
    rw [hconcl]
    exact route_edge hc e he Y x hx hY hsrc (hown .conn (by simp [hown']))

/-- Whether every router's `.route` ends a chain of the CB-graph, by computation. -/
def chainsB : Bool :=
  let R := roots N e00
  let E := edges N U
  let S := Search.make R E
  (List.finRange N.size).all fun v => chainsOk R E 0 v .route (S.findChains 1 v .route)

/-- **Every router reaches the destination**, on a network that passes the checks. -/
theorem reach_of (h : (checksB N U e00 && chainsB N U e00) = true) :
    N.system.EventuallyStable (Quiet N) N.init (Reach.Requirement N) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨hc, hch⟩ := h
  refine (graph N U e00 (checks_of hc)).eventuallyStable (X := N.init)
    (fun _ => ⟨keepsBlock_empty, allFwd_empty, by simp [Network.init]⟩)
    ((List.finRange N.size).map fun v => (v, Idx.route)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    simp only [chainsB, List.all_eq_true, List.mem_finRange, true_implies] at hch
    have := connected_of_chainsOk (F := []) (hch v) [] (by simp) (by simp)
    simp only [avoiding_nil] at this
    exact this
  · intro Y _ hQ i
    obtain ⟨b, hb, hbn, _⟩ := hQ (i, .route) (by simp)
    exact ⟨b, hb, hbn⟩

end Graph

end FatTree.ReachCB
