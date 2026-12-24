import experiments.fattree.runs.trial.Lemmas
import experiments.fattree.spec.Properties.ReachDespiteFailures

/-!
# A CB-graph for reaching `dst` in a quiet network

For any network `N` with an origin router `o`, and a list `U k` of the routes for `dst` each
router `k` may hold, the CB-graph `graph` of `N.system`, under checks computed on `N` and `U`:

* invariant: the router keeps the block `dst` in `U` (`KeepsBlock`) and all its routes are
  usable for forwarding (`AllFwd`);
* `conn`: the main RIB is a `mainRib` with a forwarding route for each base prefix (a CB-root
  of every router);
* `has`: a best path for `dst` the router sends (originated or active), not the connected
  route (a CB-root of `o` needing `conn`, and a CB-edge over each session that passes every
  route of `U` for `dst`, needing `conn` of the receiver to resolve the next hop).
-/

namespace FatTree.RFProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph Reasoning

/-- The block of the destination. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

inductive Idx
  | conn
  | has
  deriving DecidableEq, Hashable, Repr

section
variable (N : Network) (U : Nat → Array Route) (o : Fin N.size)

def Inv (v : Fin N.size) (s : RouterState) : Prop := KeepsBlock blk (U v.val) s ∧ AllFwd s

def Q : Fin N.size → Idx → RouterState → Prop
  | v, .conn, s => ∃ rs, s.main = mainRib rs ∧ ∀ b ∈ N.routers[v].base, b.nonRouting = false →
      ∃ y ∈ mainRib rs, y.network = b.network ∧ y.nonForwarding = false
  | v, .has, s => ∃ r ∈ s.bgpBest, r.network = FatTree.dst ∧ keepB N.routers[v] s r = true ∧
      (r.nonRouting = true ∨ 20 ≤ r.admin)

/-! ## Checks -/

/-- Checks on every router. -/
def routerOkB (r : Router) : Bool :=
  r.config.keepsAdmin && r.announcements.isEmpty && r.externalPeers.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.bgpLinks.all fun l =>
    decide (20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) &&
      l.sender != r.index

def netOkB : Bool :=
  N.stepCheck && N.routers.all fwdRouterB &&
  N.routers.all (N.blockRouterCheck blk U fun _ _ => #[]) &&
  (List.finRange N.size).all (fun i => N.routers[i].index == i.val) &&
  N.routers.all routerOkB

/-- A router other than the origin holds no route for `dst` of its own, and only routing
routes for it. -/
def nonOriginOkB (v : Fin N.size) : Bool :=
  v == o || (N.routers[v].base.all (outsideB blk ·.network) &&
    (U v.val).all fun x => !blk x.network || !x.nonRouting)

def redistOkB (r : Router) (p : BgpProcess) (x : Route) : Bool :=
  (bgpOrigination r.config p).any fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol => match Bgp.redistribute r.config p pol mech x with
      | .ok (some _) => true
      | _ => false
    | none => false

/-- The origin has a base route for `dst`, originates a route from each routing route for
`dst`, and its other routes for `dst` are originated. -/
def originOkB : Bool :=
  N.routers[o].config.exportBgpFromBgpRib &&
  N.routers[o].base.any (fun b => blk b.network && !b.nonRouting) &&
  match N.routers[o].bgp with
  | some p => (U o.val).all fun x => !blk x.network ||
      ((!(x.nonRouting || decide (20 ≤ x.admin)) ||
          (x.bgp.map (·.receivedFrom)) == some .self) &&
        (x.nonRouting || redistOkB N.routers[o] p x))
  | none => false

/-- The next hop of `z` resolves through a base route of `r`. -/
def resolvesB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate || r.base.any fun b =>
      !b.nonRouting && (List.finRange 33).any fun len => b.network == Prefix.make nh len
  | _ => true

/-- Router `k` sends each route of `Uk` for `dst` that can be a best path over the session `l`
of router `r`, and `r` takes it, with a next hop that resolves. -/
def sendOkB (r k : Router) (l : BgpLink) (Uk : Array Route) : Bool :=
  k.bgp.isSome && !l.session.reverse.additionalPaths &&
  Uk.all fun x => !blk x.network || !(x.nonRouting || decide (20 ≤ x.admin)) ||
    match Bgp.exportRoute k.config l.session.reverse x with
    | .ok (some e) => (match Bgp.importRoute r.config l.session e with
      | .ok (some z) => resolvesB r z
      | _ => false)
    | _ => false

def mkEdge (v : Fin N.size) (l : BgpLink) : Option (Edge N.size Idx) :=
  if h : l.sender < N.size then
    if decide (v ≠ o) && sendOkB N.routers[v] N.routers[l.sender] l (U l.sender) then
      some { src := ⟨l.sender, h⟩, prem := .has, dst := v, own := [.conn], concl := .has }
    else none
  else none

def edges : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap fun v => N.routers[v].bgpLinks.toList.filterMap (mkEdge N U o v)

def roots : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, own := [], concl := .conn }) ++
    [{ router := o, own := [.conn], concl := .has }]

end

/-! ## The verification conditions -/

section
variable {N : Network} {U : Nat → Array Route} {o : Fin N.size}

theorem netOk_parts (h : netOkB N U = true) :
    N.stepCheck = true ∧ (∀ r ∈ N.routers, fwdRouterB r = true) ∧
    (∀ r ∈ N.routers, N.blockRouterCheck blk U (fun _ _ => #[]) r = true) ∧
    (∀ i : Fin N.size, N.routers[i].index = i.val) ∧ (∀ r ∈ N.routers, routerOkB r = true) := by
  simp only [netOkB, Bool.and_eq_true, Array.all_eq_true', List.all_eq_true,
    List.mem_finRange, true_implies, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem routerOk_parts {r : Router} (h : routerOkB r = true) :
    r.config.keepsAdmin = true ∧ r.announcements = #[] ∧ r.externalPeers = #[] ∧
    (∃ p, r.bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false) ∧
    ∀ l ∈ r.bgpLinks, 20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session) ∧
      l.sender ≠ r.index := by
  simp only [routerOkB, Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true',
    decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, ?_, h5⟩
  split at h4
  · rename_i p hp
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at h4
    exact ⟨p, hp, h4.1, h4.2⟩
  · cases h4

theorem update_eq (hnet : netOkB N U = true) (v : Fin N.size) (Y : Fin N.size → RouterState)
    {x : Input} (hx : FatTree.Quiet N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st ∧ N.system.update v Y x = st :=
  update_ok N (netOk_parts hnet).1 v Y x (by intro a ha; simp [FatTree.Quiet] at hx; subst hx; simp at ha)

theorem states_inv (Y : Fin N.size → RouterState) (hY : ∀ w, Inv N U w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) ∧ AllFwd (N.states Y k) := by
  unfold Network.states
  by_cases hk : k < N.size
  · simp only [hk, ↓reduceDIte]; exact hY _
  · simp only [hk, ↓reduceDIte]; exact ⟨keepsBlock_empty, by simp [AllFwd, Every, RouterState.routes]⟩

theorem states_val (Y : Fin N.size → RouterState) (v : Fin N.size) : N.states Y v.val = Y v := by
  unfold Network.states
  simp only [v.isLt, ↓reduceDIte]

theorem inv_step (hnet : netOkB N U = true) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ w, Inv N U w (Y w)) {x : Input} (hx : FatTree.Quiet N v x) {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) x = .ok st) : Inv N U v st := by
  obtain ⟨_, hfwd, hblock, hidx, _⟩ := netOk_parts hnet
  simp only [FatTree.Quiet] at hx
  subst hx
  have hmem : N.routers[v] ∈ N.routers := Array.getElem_mem _
  refine ⟨?_, ?_⟩
  · have := step_block h (hblock _ hmem) (by rw [hidx]; exact (states_inv Y hY _).1)
      (by intro a ha; simp at ha) (fun l _ => (states_inv Y hY _).1)
      (fun l _ => (states_inv Y hY _).1) (fun l _ => (states_inv Y hY _).1)
    rwa [hidx] at this
  · exact step_fwd h (hfwd _ hmem) (fun k => (states_inv Y hY k).2) (by intro a ha; simp at ha)

/-- The candidates of a router's update, and its BGP RIB as their selection. -/
theorem step_cands (hnet : netOkB N U = true) (v : Fin N.size) {Y : Fin N.size → RouterState}
    {x : Input} {st : RouterState} (h : N.routers[v].step N.routers (N.states Y) x = .ok st) :
    ∃ p, N.routers[v].bgp = some p ∧ ∃ cands,
      N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) x = .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands ∧
      ∀ y ∈ cands, y.nonRouting = false → 20 ≤ y.admin := by
  obtain ⟨_, _, _, hidx, hrok⟩ := netOk_parts hnet
  obtain ⟨hadm, hann, hext, ⟨p, hp, hagg, _⟩, hlinks⟩ := routerOk_parts (hrok _ (Array.getElem_mem _))
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts h
  rw [hidx, states_val] at hbgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨p, hp, cands, hc, hsel, ?_⟩
  exact bgpCandidates_admin hc hadm hann hagg (by simp [hext]) (fun l hl => (hlinks l hl).1)

/-- What `conn` gives: the next hop of a route that passes `resolvesB` resolves. -/
theorem resolved_of_conn {v : Fin N.size} {s : RouterState} (hc : Q N v .conn s) {z : Route}
    (hz : resolvesB N.routers[v] z = true) : resolvedIn (Rib.ofRoutes s.main) z = true := by
  obtain ⟨rs, hmain, hb⟩ := hc
  unfold resolvesB at hz
  unfold resolvedIn
  split
  · rename_i nh hnh
    rw [hnh] at hz
    simp only [Bool.or_eq_true] at hz ⊢
    rcases hz with hz | hz
    · exact Or.inl hz
    · right
      simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
        List.mem_finRange, true_and, beq_iff_eq] at hz
      obtain ⟨b, hbm, hnr, len, hlen⟩ := hz
      obtain ⟨y, hy, hyn, hyf⟩ := hb b hbm hnr
      rw [hmain]
      exact resolvable_mainRib hy hyf (len := len.val) len.isLt (by rw [hyn, hlen])
  · rfl

/-- The CB-root of every router: `conn`. -/
theorem conn_update (hnet : netOkB N U = true) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : FatTree.Quiet N v x) (hY : ∀ w, Inv N U w (Y w)) :
    Q N v .conn (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq hnet v Y hx
  rw [heq]
  have hinv := inv_step hnet v Y hY hx hst
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun b hb hnr => ?_⟩
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := b.network) (rs := N.routers[v].base ++ stat ++ gens ++ _ ++ _ ++ _)
    ⟨b, by simp only [Array.mem_append, or_assoc]; exact Or.inl hb, rfl, hnr⟩
  refine ⟨y, hy, hyn, ?_⟩
  rw [← hmain] at hy
  exact (AllFwd.tables hinv.2).1 y hy

/-- The routes of the selection for `dst` are among `U`. -/
theorem best_in_U (hinv : Inv N U v st) {b : Route} (hb : b ∈ st.bgpBest)
    (hbn : b.network = FatTree.dst) : b ∈ U v.val :=
  (Every.ofKeeps hinv.1).2.2.1 b hb (by simp [InBlock, blk, hbn])

theorem origin_update (hnet : netOkB N U = true) (horig : originOkB N U o = true)
    (Y : Fin N.size → RouterState) (x : Input) (hx : FatTree.Quiet N o x) (hY : ∀ w, Inv N U w (Y w))
    (hown : Q N o .conn (Y o)) : Q N o .has (N.system.update o Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq hnet o Y hx
  rw [heq]
  have hinv := inv_step hnet o Y hY hx hst
  obtain ⟨p, hp, cands, hc, hsel, hadm⟩ := step_cands hnet o hst
  simp only [originOkB, Bool.and_eq_true, Array.any_eq_true', Bool.not_eq_true'] at horig
  obtain ⟨⟨hexp, b0, hb0, hb0blk, hb0nr⟩, hU⟩ := horig
  rw [hp] at hU
  simp only [Array.all_eq_true'] at hU
  -- The old main RIB has a routing route for `dst`, in `U`.
  obtain ⟨rs, hmain, hconn⟩ := hown
  obtain ⟨y, hy, hyn, _⟩ := hconn b0 hb0 hb0nr
  have hyblk : blk y.network = true := by rw [hyn]; exact hb0blk
  have hynr : y.nonRouting = false := by
    have := (Array.mem_filter.mp (mem_bestBy hy)).2
    simpa using this
  have hyU : y ∈ U o.val :=
    (Every.ofKeeps (hY o).1).1 y (by rw [hmain]; exact hy) hyblk
  have hyok := hU y hyU
  simp only [hyblk, Bool.not_true, Bool.false_or, Bool.and_eq_true, hynr, Bool.false_or] at hyok
  obtain ⟨_, hred⟩ := hyok
  simp only [redistOkB, List.any_eq_true] at hred
  obtain ⟨⟨name, mech⟩, hpol, hred⟩ := hred
  split at hred
  case h_2 => cases hred
  rename_i pol hpolf
  split at hred
  case h_2 => cases hred
  rename_i z hz
  simp only [] at hz
  -- `z` is originated, so a candidate for `dst` survives.
  have hzn : z.network = FatTree.dst := by
    rw [redistribute_network hz, hyn]; simpa [blk] using hb0blk
  have hcand : ∃ c ∈ cands, c.network = FatTree.dst := by
    unfold Router.bgpCandidates at hc
    obtain ⟨originated, horigd, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    simp only [pure, Except.pure, Except.ok.injEq] at hc
    subst hc
    have hzo : z ∈ originated := by
      have hpm : (name, mech) ∈ (if N.routers[o].config.exportBgpFromBgpRib = true then
          [(p.redistributionPolicy, OriginMechanism.redistribute),
            (p.independentNetworkPolicy, .network)]
          else [(p.redistributionPolicy, .redistribute)]) := by
        simpa [bgpOrigination] using hpol
      obtain ⟨zs, hzs⟩ := collect_each horigd hpm
      have hzs' := hzs
      simp only [hpolf] at hzs'
      have hz_in : z ∈ zs := collect_mem hzs' (x := y)
        (Array.mem_toList_iff.mpr (by rw [hmain]; exact hy)) (zs := #[z])
        (by have hz' : Bgp.redistribute N.routers[o.val].config p pol mech y = .ok (some z) := hz
            simp [hz', bind, Except.bind, pure, Except.pure]) (by simp)
      exact collect_mem horigd hpm hzs hz_in
    obtain ⟨z', hz', hz'n⟩ := localBest_network p hzo
    obtain ⟨c, hcm, hck⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
      (x := z') (Array.mem_append_left _ (Array.mem_append_left _ hz'))
    refine ⟨c, hcm, ?_⟩
    have : c.network = z'.network := congrArg Prod.fst hck
    rw [this, hz'n, hzn]
  obtain ⟨c, hcm, hcn⟩ := hcand
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y o).main) (old := (Y o).bgp) hcm
  rw [← hsel] at hb
  rw [hcn] at hbn
  have hbU := best_in_U hinv hb hbn
  have hbc : b ∈ cands := mem_selectBgp (Or.inr (by rw [← hsel]; exact hb))
  have hbok := hU b hbU
  have hbblk : blk b.network = true := by simp [blk, hbn]
  simp only [hbblk, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hbok
  have hnra : b.nonRouting = true ∨ 20 ≤ b.admin := by
    cases hnr : b.nonRouting
    · exact Or.inr (hadm b hbc hnr)
    · exact Or.inl rfl
  refine ⟨b, hb, hbn, ?_, hnra⟩
  rcases hbok.1 with h | h
  · exfalso
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    rcases hnra with h' | h'
    · rw [h.1] at h'; cases h'
    · exact h.2 h'
  · unfold keepB; rw [hexp, h]; rfl


theorem exposed_single {st : Bgp.RibSettings} (h : st.multipath = false) (kept best : Array Route) :
    exposed st kept best = best := by
  unfold exposed; simp [h]

theorem has_edge (hnet : netOkB N U = true) (hnon : ∀ v, nonOriginOkB N U o v = true)
    (v : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) (h : l.sender < N.size)
    (hne : v ≠ o) (hok : sendOkB N.routers[v] N.routers[l.sender] l (U l.sender) = true)
    (Y : Fin N.size → RouterState) (x : Input) (hx : FatTree.Quiet N v x)
    (hY : ∀ w, Inv N U w (Y w)) (hsrc : Q N ⟨l.sender, h⟩ .has (Y ⟨l.sender, h⟩))
    (hconn : Q N v .conn (Y v)) : Q N v .has (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq hnet v Y hx
  rw [heq]
  have hinv := inv_step hnet v Y hY hx hst
  obtain ⟨p, hp, cands, hc, hsel, hadm⟩ := step_cands hnet v hst
  obtain ⟨_, _, hblock, hidx, _⟩ := netOk_parts hnet
  let u : Fin N.size := ⟨l.sender, h⟩
  obtain ⟨r, hr, hrn, hkeep, hnra⟩ := hsrc
  have hrU : r ∈ U l.sender := best_in_U (hY u) hr hrn
  simp only [sendOkB, Bool.and_eq_true, Option.isSome_iff_exists, Bool.not_eq_true',
    Array.all_eq_true'] at hok
  obtain ⟨⟨⟨pk, hpk⟩, hap⟩, hall⟩ := hok
  have hr' := hall r hrU
  have hrblk : blk r.network = true := by simp [blk, hrn]
  have hnra' : (r.nonRouting || decide (20 ≤ r.admin)) = true := by
    rcases hnra with h' | h' <;> simp [h']
  simp only [hrblk, hnra', Bool.not_true, Bool.false_or] at hr'
  split at hr'
  case h_2 => cases hr'
  rename_i e he
  split at hr'
  case h_2 => cases hr'
  rename_i z hz
  have hk : N.routers[l.sender]? = some N.routers[u] := by
    simp [u, Array.getElem?_eq_getElem h]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  rw [show N.states Y l.sender = Y u from states_val Y u] at hxs
  have hem : e ∈ xs := exports_mem' hxs hpk hap hr hkeep he
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := resolved_of_conn hconn hr'
  obtain ⟨c, hcm, hck⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs
    (by rw [show N.states Y l.sender = Y u from states_val Y u]; exact hxs) e hem z hz hres
  have hcn : c.network = FatTree.dst := by
    have h1 : c.network = z.network := congrArg Prod.fst hck
    rw [h1, (importRoute_network hz).1, (exportRoute_network he).1, hrn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hcm
  rw [← hsel] at hb
  rw [hcn] at hbn
  have hbU := best_in_U hinv hb hbn
  have hnv := hnon v
  simp only [nonOriginOkB, Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.and_eq_true,
    Array.all_eq_true', Bool.not_eq_true'] at hnv
  obtain ⟨hbase, hUnr⟩ := hnv
  have hbblk : blk b.network = true := by simp [blk, hbn]
  have hbnr : b.nonRouting = false := by
    have := hUnr b hbU
    simp only [hbblk, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at this
    exact this.resolve_left (by simp)
  have hmem : N.routers[v] ∈ N.routers := Array.getElem_mem _
  obtain ⟨others, hout, hmain⟩ := step_main_block hst (hblock _ hmem)
    (Array.all_eq_true'.mpr hbase)
    (by rw [hidx]; exact (states_inv Y hY _).1)
    (fun l _ => (states_inv Y hY _).1) (fun l _ => (states_inv Y hY _).1)
  obtain ⟨_, _, _, ⟨p', hp', _, hmp⟩, _⟩ :=
    routerOk_parts ((netOk_parts hnet).2.2.2.2 _ hmem)
  rw [hp] at hp'
  cases hp'
  simp only [hp, exposed_single hmp] at hmain
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := FatTree.dst)
    (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn, hbnr⟩
  have hyin := mem_mainRib hy
  rcases Array.mem_append.mp hyin with hyo | hyb
  · exfalso
    exact hout y hyo (by simp [InBlock, blk, hyn])
  · obtain ⟨hyb, hynr⟩ := Array.mem_filter.mp hyb
    have hyc : y ∈ cands := mem_selectBgp (Or.inr (by rw [← hsel]; exact hyb))
    refine ⟨y, hyb, hyn, ?_, Or.inr (hadm y hyc (by simpa using hynr))⟩
    unfold keepB
    rw [hmain, isActive_mainRib hy]
    simp

theorem edge_mem {e : Edge N.size Idx} (he : e ∈ edges N U o) :
    ∃ v : Fin N.size, ∃ l ∈ N.routers[v].bgpLinks, ∃ h : l.sender < N.size, v ≠ o ∧
      sendOkB N.routers[v] N.routers[l.sender] l (U l.sender) = true ∧
      e = { src := ⟨l.sender, h⟩, prem := .has, dst := v, own := [.conn], concl := .has } := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at he
  obtain ⟨v, l, hl, hmk⟩ := he
  unfold mkEdge at hmk
  split at hmk
  · rename_i h
    split at hmk
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [Option.some.injEq] at hmk
      exact ⟨v, l, Array.mem_toList_iff.mp hl, h, hc.1, hc.2, hmk.symm⟩
    · cases hmk
  · cases hmk

/-- **The CB-graph.** -/
def graph (hnet : netOkB N U = true) (horig : originOkB N U o = true)
    (hnon : ∀ v, nonOriginOkB N U o v = true) :
    SystemCBGraph N.system (FatTree.Quiet N) Idx ({} : RouterState) where
  Inv := Inv N U
  Q := Q N
  roots := roots N o
  edges := edges N U o
  edge_ne e he := by
    obtain ⟨v, l, hl, h, _, _, rfl⟩ := edge_mem he
    obtain ⟨_, _, _, hidx, hrok⟩ := netOk_parts hnet
    have := ((routerOk_parts (hrok _ (Array.getElem_mem (i := v.val) v.isLt))).2.2.2.2 l hl).2
    intro heq
    apply this
    have := congrArg Fin.val heq
    simp only at this
    rw [this]
    exact (hidx v).symm
  inv_empty v := ⟨keepsBlock_empty, by simp [AllFwd, Every, RouterState.routes]⟩
  inv_update v Y x hx hY := by
    obtain ⟨st, hst, heq⟩ := update_eq hnet v Y hx
    rw [heq]
    exact inv_step hnet v Y hY hx hst
  root_update r hr Y x hx hY hown := by
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · exact conn_update hnet v Y x hx hY
    · exact origin_update hnet horig Y x hx hY (hown .conn (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨v, l, hl, h, hne, hok, rfl⟩ := edge_mem he
    exact has_edge hnet hnon v hl h hne hok Y x hx hY hsrc (hown .conn (by simp))

end

end FatTree.RFProof
