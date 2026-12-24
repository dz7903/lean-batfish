import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Helpers

/-!
# A CB-graph for "every router selects a route for the destination"

Stated for any network `N`, a list `U v` of the routes for the destination (`FatTree.dst`)
each router may hold, and the index `e0` of the router that originates the destination. The
facts the graph needs of the network are Boolean checks (`Checks`), computed on the fat tree.

* `Inv v`: every route is usable for forwarding, the routes for the destination are among
  `U v` (`KeepsBlock`), and the main RIB holds no non-routing route.
* `Q v .conn`: the main RIB has a route for the network of each connected route, and resolves
  the addresses of their networks. A CB-root of every router: every update gets it.
* `Q v .dst`: the router selects a route of `U v` for the destination that it keeps for export:
  active in its main RIB, or at `e0` its own redistributed route.
* A CB-root at `e0` (own `.conn`) gives `.dst`; a CB-edge `u → v` (own `.conn`) gives `v`
  `.dst` from `u`'s `.dst`, on the links where every route of `U u` for the destination gets
  through (`edgeCheckN`).
-/

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning IndexedCBGraph

/-! ## Definitions -/

/-- The block: the destination. -/
def blk (n : Prefix) : Bool := decide (n = FatTree.dst)

def menu : Nat → Ip → Array Route := fun _ _ => #[]

inductive Idx | conn | dst
  deriving DecidableEq, Hashable, Repr

instance : BEq Idx := instBEqOfDecidableEq

def attrOf (k : Router) (g : Route) : Option RoutingPolicy :=
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- `nh` is in the network of a routing route of the base of `r`. -/
def coveredB (r : Router) (nh : Ip) : Bool :=
  r.base.any fun c => !c.nonRouting &&
    (List.finRange 33).any fun len => decide (c.network = Prefix.make nh len)

/-- The next hop of `z` resolves at `v` once its main RIB has its base routes. -/
def resolvesB (v : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => coveredB v nh
  | _ => true

/-- What `u` sends of `x` over link `l` of `v` is imported by `v` and resolves. -/
def sendOkB (u v : Router) (l : BgpLink) (x : Route) : Bool :=
  match Bgp.exportRoute u.config l.session.reverse x with
  | .ok (some e) => match Bgp.importRoute v.config l.session e with
    | .ok (some z) => resolvesB v z
    | _ => false
  | _ => false

section
variable (N : Network) (U : Nat → Array Route) (e0 : Nat)

/-- The check of a CB-edge from `u` over link `l` of `v`. -/
def edgeCheckN (u v : Nat) (l : BgpLink) : Bool :=
  match N.routers[u]?, N.routers[v]? with
  | some ru, some rv =>
    v != e0 && !l.session.reverse.additionalPaths &&
    (U u).all fun x => !blk x.network || (u == e0 && !x.nonRouting) ||
      (sendOkB ru rv l x && (u != e0 || x.bgp.map (·.receivedFrom) == some .self))
  | _, _ => false

def edgesOfN (chk : Nat → Nat → BgpLink → Bool) : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap fun v =>
    (N.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < N.size then
        if chk l.sender v l then
          some { src := ⟨l.sender, h⟩, prem := .dst, dst := v, own := [.conn], concl := .dst }
        else none
      else none)

def rootsOfN (e0F : Fin N.size) : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, own := [], concl := .conn }) ++
    [{ router := e0F, own := [.conn], concl := .dst }]

/-- The checks on each router. -/
def routerCheck (i : Fin N.size) : Bool :=
  let r := N.routers[i]
  r.index == i.val && N.blockRouterCheck blk U menu r && fwdRouterB r &&
  (match r.bgp with | some p => !(Bgp.ribSettings p).multipath | none => false) &&
  r.bgpLinks.all (fun l => l.sender != i.val) &&
  (i.val == e0 || (r.base.all (outsideB blk ·.network) &&
    (U i).all fun x => !blk x.network || !x.nonRouting))

def noImp (c : Configuration) (s : Bgp.Session) : EvalM (Option Route) → Bool
  | .ok (some y) => noRoute (Bgp.importRoute c s y)
  | _ => true

/-- The checks on the origin. -/
def e0Check : Bool :=
  match N.routers[e0]? with
  | some r =>
    r.announcements.isEmpty && r.config.exportBgpFromBgpRib &&
    r.base.any (fun c => blk c.network && !c.nonRouting) &&
    (match r.bgp with
      | some p => p.aggregates.isEmpty &&
        (match p.redistributionPolicy.bind r.config.routingPolicies.find? with
          | some pol => (U e0).all fun x => !blk x.network || x.nonRouting ||
              (match Bgp.redistribute r.config p pol .redistribute x with
                | .ok (some _) => true
                | _ => false)
          | none => false)
      | none => false) &&
    r.bgpLinks.all fun l => match N.routers[l.sender]? with
      | some k => !l.session.reverse.additionalPaths &&
          l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
          inU blk (U l.sender) (fun w => noImp r.config l.session (Bgp.exportRoute k.config l.session.reverse w) &&
            (w.isBgpRoute || noImp r.config l.session
              (Bgp.exportMainRibRoute k.config l.session.reverse w (attrOf k))))
      | none => true
  | none => false

structure Checks : Prop where
  step : N.stepCheck = true
  routers : (List.finRange N.size).all (routerCheck N U e0) = true
  origin : e0Check N U e0 = true

def Inv (v : Fin N.size) (s : RouterState) : Prop :=
  AllFwd s ∧ KeepsBlock blk (U v) s ∧ ∀ y ∈ s.main, y.nonRouting = false

def Q (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, s => ∀ c ∈ N.routers[v].base, c.nonRouting = false →
      (∃ y ∈ s.main, y.network = c.network) ∧
      ∀ ip (len : Fin 33), c.network = Prefix.make ip len →
        Bgp.resolvable (Rib.ofRoutes s.main) ip = true
  | .dst, s => ∃ r ∈ s.bgpBest, r.network = FatTree.dst ∧ r ∈ U v ∧
      (if v.val = e0 then r.nonRouting = true else (Rib.ofRoutes s.main).isActive r = true)

end

/-! ## Facts -/

section
variable {N : Network} {U : Nat → Array Route} {e0 : Nat}

theorem keeps_best {U' : Array Route} {x : RouterState} (h : KeepsBlock blk U' x) :
    Every (Fits blk U') x.bgpBest := fun y hy => h.1 y (by simp [hy])

theorem keeps_main {U' : Array Route} {x : RouterState} (h : KeepsBlock blk U' x) :
    Every (Fits blk U') x.main := fun y hy => h.1 y (by simp [hy])

theorem blk_dst {n : Prefix} : blk n = true ↔ n = FatTree.dst := by
  simp [blk]

theorem routerCheck_spec (hc : Checks N U e0) (i : Fin N.size) :
    N.routers[i].index = i.val ∧ N.blockRouterCheck blk U menu N.routers[i] = true ∧
    fwdRouterB N.routers[i] = true ∧
    (∃ p, N.routers[i].bgp = some p ∧ (Bgp.ribSettings p).multipath = false) ∧
    (∀ l ∈ N.routers[i].bgpLinks, l.sender ≠ i.val) ∧
    (i.val ≠ e0 → N.routers[i].base.all (outsideB blk ·.network) = true ∧
      ∀ x ∈ U i, blk x.network = true → x.nonRouting = false) := by
  have h := hc.routers
  simp only [List.all_eq_true] at h
  have h := h i (List.mem_finRange i)
  simp only [routerCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hidx, hblock⟩, hfwd⟩, hbgp⟩, hlinks⟩, hrest⟩ := h
  refine ⟨hidx, hblock, hfwd, ?_, ?_, ?_⟩
  · revert hbgp
    cases N.routers[i].bgp with
    | none => simp
    | some p => intro h; exact ⟨p, rfl, by simpa using h⟩
  · simp only [Array.all_eq_true', bne_iff_ne, ne_eq] at hlinks
    exact hlinks
  · intro hne
    simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.and_eq_true, Array.all_eq_true',
      Bool.not_eq_true'] at hrest
    refine ⟨Array.all_eq_true'.mpr hrest.1, fun x hx hb => ?_⟩
    rcases hrest.2 x hx with h | h
    · rw [hb] at h; cases h
    · exact h

theorem upd (hc : Checks N U e0) (v : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update v Y #[] = st :=
  update_ok N hc.step v Y #[] (by simp)

theorem states_val (Y : Fin N.size → RouterState) (v : Fin N.size) : N.states Y v.val = Y v := by
  simp [Network.states]

theorem allFwd_empty : AllFwd {} := by
  simp [AllFwd, Every, RouterState.routes]

theorem states_inv {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U w (Y w)) (k : Nat) :
    AllFwd (N.states Y k) ∧ KeepsBlock blk (U k) (N.states Y k) := by
  unfold Network.states
  split
  · rename_i h
    exact ⟨(hY ⟨k, h⟩).1, (hY ⟨k, h⟩).2.1⟩
  · exact ⟨allFwd_empty, keepsBlock_empty⟩

theorem inv_step (hc : Checks N U e0) (v : Fin N.size) {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N U w (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : Inv N U v st := by
  obtain ⟨hidx, hblock, hfwd, _⟩ := routerCheck_spec hc v
  refine ⟨step_fwd hst hfwd (fun k => (states_inv hY k).1) (by simp), ?_, ?_⟩
  · have := step_block (menu := menu) hst hblock (states_inv hY _).2 (by simp)
      (fun l _ => (states_inv hY _).2) (fun l _ => (states_inv hY _).2)
      (fun l _ => (states_inv hY _).2)
    rwa [hidx] at this
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
    intro y hy
    rw [hmain] at hy
    exact mainRib_routing hy

theorem inv_update (hc : Checks N U e0) (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Quiet N v x) (hY : ∀ w, Inv N U w (Y w)) : Inv N U v (N.system.update v Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, hst, heq⟩ := upd hc v Y
  rw [heq]
  exact inv_step hc v hY hst

theorem conn_root (hc : Checks N U e0) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ w, Inv N U w (Y w)) : Q N U e0 v .conn (N.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := upd hc v Y
  rw [heq]
  have hinv := inv_step hc v hY hst
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro c hc' hnr
  have hex : ∃ y ∈ st.main, y.network = c.network := by
    rw [hmain]
    exact mainRib_nonempty ⟨c, Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hc')))), rfl, hnr⟩
  refine ⟨hex, fun ip len hnet => ?_⟩
  obtain ⟨y, hy, hyn⟩ := hex
  have hf : y.nonForwarding = false := hinv.1.tables.1 y hy
  rw [hmain] at hy ⊢
  exact resolvable_mainRib hy hf len.2 (hyn.trans hnet)

theorem e0Check_spec (hc : Checks N U e0) (v : Fin N.size) (hv : v.val = e0) :
    let r := N.routers[v]
    r.announcements = #[] ∧ r.config.exportBgpFromBgpRib = true ∧
    (∃ c ∈ r.base, c.network = FatTree.dst ∧ c.nonRouting = false) ∧
    (∃ p pol, r.bgp = some p ∧ p.aggregates = #[] ∧
      p.redistributionPolicy.bind r.config.routingPolicies.find? = some pol ∧
      ∀ x ∈ U e0, blk x.network = true → x.nonRouting = false →
        ∃ y, Bgp.redistribute r.config p pol .redistribute x = .ok (some y)) ∧
    (∀ l ∈ r.bgpLinks, ∀ k, N.routers[l.sender]? = some k →
      l.session.reverse.additionalPaths = false ∧
      (∀ g ∈ l.session.reverse.localEnd.peer.generatedRoutes, outsideB blk g.network = true) ∧
      inU blk (U l.sender) (fun w => noImp r.config l.session (Bgp.exportRoute k.config l.session.reverse w) &&
            (w.isBgpRoute || noImp r.config l.session
              (Bgp.exportMainRibRoute k.config l.session.reverse w (attrOf k)))) = true) := by
  intro r
  have h := hc.origin
  have hr : N.routers[e0]? = some r := by
    subst hv; simp [r]
  simp only [e0Check, hr] at h
  simp only [Bool.and_eq_true, Array.isEmpty_iff, Array.any_eq_true, Array.all_eq_true'] at h
  obtain ⟨⟨⟨⟨hann, hexp⟩, hbase⟩, hbgp⟩, hlinks⟩ := h
  refine ⟨hann, hexp, ?_, ?_, ?_⟩
  · obtain ⟨i, hi, hc⟩ := hbase
    simp only [Bool.not_eq_true', blk_dst] at hc
    exact ⟨_, Array.getElem_mem hi, hc⟩
  · revert hbgp
    cases r.bgp with
    | none => simp
    | some p =>
      simp only [Bool.and_eq_true, Array.isEmpty_iff]
      intro ⟨hagg, h⟩
      revert h
      cases hpol : p.redistributionPolicy.bind r.config.routingPolicies.find? with
      | none => simp
      | some pol =>
        intro h
        refine ⟨p, pol, rfl, hagg, hpol, fun x hx hb hnr => ?_⟩
        simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at h
        rcases h x hx with (h | h) | h
        · rw [hb] at h; cases h
        · rw [hnr] at h; cases h
        · revert h
          cases Bgp.redistribute r.config p pol .redistribute x with
          | error => simp
          | ok o => cases o with
            | none => simp
            | some y => intro _; exact ⟨y, rfl⟩
  · intro l hl k hk
    have h := hlinks l hl
    simp only [hk, Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at h
    exact ⟨h.1.1, h.1.2, h.2⟩

/-- The candidates of the BGP RIB, from a router's update. -/
theorem cands_of (hc : Checks N U e0) (v : Fin N.size) {Y : Fin N.size → RouterState}
    {st : RouterState} (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) :
    ∃ p cands, N.routers[v].bgp = some p ∧
      N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) #[] =
        .ok cands ∧ st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
  obtain ⟨hidx, _, _, ⟨p, hp, _⟩, _⟩ := routerCheck_spec hc v
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [hidx, states_val] at hbgp
  obtain ⟨cands, hcands, heq⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨p, cands, hp, hcands, by rw [← heq]⟩

theorem e0_root (hc : Checks N U e0) (v : Fin N.size) (hv : v.val = e0)
    (Y : Fin N.size → RouterState) (hY : ∀ w, Inv N U w (Y w)) (hconn : Q N U e0 v .conn (Y v)) :
    Q N U e0 v .dst (N.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := upd hc v Y
  rw [heq]
  have hinv := inv_step hc v hY hst
  obtain ⟨hann, hexp, ⟨c, hcb, hcn, hcnr⟩, ⟨p', pol, hp', hagg, hpol, hred⟩, hlinks⟩ :=
    e0Check_spec hc v hv
  obtain ⟨p, cands, hp, hcands, hbest⟩ := cands_of hc v hst
  have hpp : p' = p := by rw [hp] at hp'; exact (Option.some.inj hp').symm
  rw [hpp] at hagg hpol hred
  -- The old main RIB has a route for the destination: the connected route.
  obtain ⟨⟨y, hy, hyn⟩, _⟩ := hconn c hcb hcnr
  have hyb : blk y.network = true := blk_dst.mpr (hyn.trans hcn)
  have hyU : y ∈ U v := (hY v).2.1.1 y (by simp [hy]) hyb
  have hynr := (hY v).2.2 y hy
  obtain ⟨z, hz⟩ := hred y (by rw [← hv]; exact hyU) hyb hynr
  -- A candidate for the destination.
  have hcand : ∃ w ∈ cands, w.network = FatTree.dst := by
    have hcands' := hcands
    unfold Router.bgpCandidates at hcands'
    obtain ⟨originated, horig, h⟩ := bind_ok hcands'
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
        (if N.routers[v].config.exportBgpFromBgpRib = true then
          [(p.redistributionPolicy, OriginMechanism.redistribute),
            (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
      split <;> simp
    obtain ⟨zs, hzs⟩ := collect_each horig hmem
    have hzz : z ∈ zs := by
      simp only [hpol] at hzs
      exact collect_mem hzs (x := y) (zs := #[z]) (Array.mem_toList_iff.mpr hy)
        (by have hz' : Bgp.redistribute N.routers[v.val].config p pol .redistribute y = .ok (some z) := hz
            simp [hz', bind, Except.bind, pure, Except.pure]) (by simp)
    have hzo := collect_mem horig hmem hzs hzz
    obtain ⟨w, hw, hwn⟩ := localBest_network p _ z hzo
    obtain ⟨w', hw', hwk⟩ := evictSameSource_source
      (rs := localBest p originated ++ _ ++ _) (Array.mem_append_left _ (Array.mem_append_left _ hw))
    refine ⟨w', hw', ?_⟩
    have : w'.network = w.network := congrArg Prod.fst hwk
    rw [this, hwn, redistribute_network hz, hyn, hcn]
  obtain ⟨w, hw, hwn⟩ := hcand
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hw
  rw [← hbest] at hb
  rw [hwn] at hbn
  have hbb : blk b.network = true := blk_dst.mpr hbn
  have hbU : b ∈ U v := hinv.2.1.1 b (by simp [hb]) hbb
  refine ⟨b, hb, hbn, hbU, ?_⟩
  simp only [hv, ite_true]
  -- The selected route was redistributed.
  have hbc : b ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hb))
  rcases bgpCandidates_from hcands hbc with ⟨_, _, _, _, hr⟩ | ⟨a, ha, _⟩ |
      ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
  · exact redistribute_nonRouting hr
  · rw [hann] at ha; simp at ha
  · exfalso
    obtain ⟨hadd, hgen, hin⟩ := hlinks l hl k hk
    have hxin : InBlock blk x := by
      show blk x.network = true
      rw [← (importRoute_network himp).1]; exact hbb
    obtain ⟨w, hwU, hwin, hw⟩ := exports_inBlock hxs (keeps_best (states_inv hY _).2)
      (keeps_main (states_inv hY _).2) hadd hgen hx hxin
    have ht := of_inU hin hwU hwin
    simp only [Bool.and_eq_true, Bool.or_eq_true] at ht
    rcases hw with hw | ⟨hnb, hw⟩
    · have := ht.1
      rw [hw] at this
      exact noRoute_ok this himp
    · rcases ht.2 with h | h
      · rw [hnb] at h; cases h
      · unfold attrOf at h
        rw [hw] at h
        exact noRoute_ok h himp
  · simp at ha
  · exfalso
    obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys b hy
    rw [hagg] at ha; simp at ha


/-- A route for the destination that a router other than `e0` selects is active. -/
theorem active_of (hc : Checks N U e0) (v : Fin N.size) (hv : v.val ≠ e0)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U w (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st)
    {b : Route} (hb : b ∈ st.bgpBest) (hbn : b.network = FatTree.dst) :
    (Rib.ofRoutes st.main).isActive b = true := by
  obtain ⟨hidx, hblock, _, ⟨p, hp, hmp⟩, _, hrest⟩ := routerCheck_spec hc v
  obtain ⟨hbase, hnr⟩ := hrest hv
  have hinv := inv_step hc v hY hst
  have hbb : blk b.network = true := blk_dst.mpr hbn
  have hbU : b ∈ U v := hinv.2.1.1 b (by simp [hb]) hbb
  have hbnr := hnr b hbU hbb
  obtain ⟨others, hothers, hmain⟩ := step_main_block hst hblock hbase (states_inv hY _).2
    (fun l _ => (states_inv hY _).2) (fun l _ => (states_inv hY _).2)
  rw [hp] at hmain
  simp only at hmain
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  rw [hexp] at hmain
  obtain ⟨_, cands, hp', _, hbest⟩ := cands_of hc v hst
  rw [hp] at hp'
  cases hp'
  rw [hmain]
  apply isActive_mainRib
  refine mem_mainRib_of_only (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩))
    hbnr ?_
  intro y hy hyn _
  rcases Array.mem_append.mp hy with hy | hy
  · exfalso
    apply hothers y hy
    show blk y.network = true
    rw [hyn]; exact hbb
  · have hy := (Array.mem_filter.mp hy).1
    rw [hbest] at hy hb
    exact selectBgp_unique hy hb hyn

theorem mem_edgesOfN {chk : Nat → Nat → BgpLink → Bool} {e : Edge N.size Idx}
    (he : e ∈ edgesOfN N chk) :
    ∃ v : Fin N.size, ∃ l ∈ N.routers[v].bgpLinks, ∃ h : l.sender < N.size, chk l.sender v l = true ∧
      e = { src := ⟨l.sender, h⟩, prem := .dst, dst := v, own := [.conn], concl := .dst } := by
  simp only [edgesOfN, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at he
  obtain ⟨v, l, hl, he⟩ := he
  split at he
  · rename_i h
    split at he
    · rename_i hchk
      exact ⟨v, l, Array.mem_toList_iff.mp hl, h, hchk, (Option.some.inj he).symm⟩
    · cases he
  · cases he

theorem edge_update (hc : Checks N U e0) (v : Fin N.size) (l : BgpLink)
    (hl : l ∈ N.routers[v].bgpLinks) (h : l.sender < N.size)
    (hchk : edgeCheckN N U e0 l.sender v l = true)
    (Y : Fin N.size → RouterState) (hY : ∀ w, Inv N U w (Y w))
    (hsrc : Q N U e0 ⟨l.sender, h⟩ .dst (Y ⟨l.sender, h⟩)) (hown : Q N U e0 v .conn (Y v)) :
    Q N U e0 v .dst (N.system.update v Y #[]) := by
  obtain ⟨u, hu⟩ : ∃ u : Fin N.size, u = ⟨l.sender, h⟩ := ⟨_, rfl⟩
  rw [← hu] at hsrc
  have hsu : l.sender = u.val := by rw [hu]
  have hku : N.routers[l.sender]? = some N.routers[u] := by subst hu; simp
  have hkv : N.routers[v.val]? = some N.routers[v] := by simp
  simp only [edgeCheckN, hku, hkv, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
    Array.all_eq_true'] at hchk
  obtain ⟨⟨hve, hadd⟩, hall⟩ := hchk
  simp only [hsu] at hall
  obtain ⟨r, hr, hrn, hrU, hrc⟩ := hsrc
  have hrb : blk r.network = true := blk_dst.mpr hrn
  have hr' := hall r hrU
  simp only [hrb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', bne_iff_ne, ne_eq] at hr'
  -- What `u` sends gets through.
  have hsend : sendOkB N.routers[u] N.routers[v] l r = true ∧
      (¬ (u : Nat) = e0 ∨ r.bgp.map (·.receivedFrom) = some .self) := by
    rcases hr' with ⟨hue, hnr⟩ | h'
    · exfalso
      have : (u : Nat) = e0 := hue
      simp only [this, ite_true] at hrc
      rw [hrc] at hnr; cases hnr
    · exact h'
  obtain ⟨hok, hkeep⟩ := hsend
  unfold sendOkB at hok
  split at hok
  case h_2 => cases hok
  rename_i e hexp
  split at hok
  case h_2 => cases hok
  rename_i z himp
  -- The update of `v`.
  obtain ⟨st, hst, heq⟩ := upd hc v Y
  rw [heq]
  have hinv := inv_step hc v hY hst
  obtain ⟨p, cands, hp, hcands, hbest⟩ := cands_of hc v hst
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hku
  obtain ⟨_, _, _, ⟨pu, hpu, _⟩, _⟩ := routerCheck_spec hc u
  rw [hsu, states_val] at hxs
  have he : e ∈ xs := by
    refine exports_mem' hxs hpu hadd hr ?_ hexp
    by_cases hue : (u : Nat) = e0
    · right
      obtain ⟨_, hexpb, _⟩ := e0Check_spec hc u hue
      refine ⟨hexpb, ?_⟩
      rcases hkeep with h | h
      · exact absurd hue h
      · exact h
    · left
      simpa [hue] using hrc
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvesB at hok
    unfold resolvedIn
    split
    · rename_i nh hnh
      rw [hnh] at hok
      simp only [coveredB, Array.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq] at hok
      obtain ⟨i, hi, hnr, len, hnet⟩ := hok
      have := (hown _ (Array.getElem_mem hi) hnr).2 nh len hnet
      simp [this]
    · rfl
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hku xs (by rw [hsu, states_val]; exact hxs)
    e he z himp hres
  have hyn : y.network = FatTree.dst := by
    have : y.network = z.network := congrArg Prod.fst hyk
    rw [this, (importRoute_network himp).1, (exportRoute_network hexp).1, hrn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  rw [← hbest] at hb
  rw [hyn] at hbn
  refine ⟨b, hb, hbn, hinv.2.1.1 b (by simp [hb]) (blk_dst.mpr hbn), ?_⟩
  simp only [hve, ite_false]
  exact active_of hc v hve hY hst hb hbn

/-- **The CB-graph.** -/
def graph (hc : Checks N U e0) (e0F : Fin N.size) (he0 : e0F.val = e0) :
    SystemCBGraph N.system (FatTree.Quiet N) Idx ({} : RouterState) where
  Inv := Inv N U
  Q := Q N U e0
  roots := rootsOfN N e0F
  edges := edgesOfN N (edgeCheckN N U e0)
  edge_ne := by
    intro e he
    obtain ⟨v, l, hl, h, _, rfl⟩ := mem_edgesOfN he
    obtain ⟨_, _, _, _, hself, _⟩ := routerCheck_spec hc v
    intro heq
    exact hself l hl (congrArg Fin.val heq)
  inv_empty := fun _ => ⟨allFwd_empty, keepsBlock_empty, by simp⟩
  inv_update := fun v Y x hx hY => inv_update hc v Y x hx hY
  root_update := by
    intro r hr Y x hx hY hown
    have hx : x = #[] := hx
    subst hx
    simp only [rootsOfN, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · exact conn_root hc v Y hY
    · exact e0_root hc e0F he0 Y hY (hown .conn (by simp))
  edge_update := by
    intro e he Y x hx hY hsrc hown
    have hx : x = #[] := hx
    subst hx
    obtain ⟨v, l, hl, h, hchk, rfl⟩ := mem_edgesOfN he
    exact edge_update hc v l hl h hchk Y hY hsrc (hown .conn (by simp))

end

def targetsOfN (N : Network) : List (Fin N.size × Idx) :=
  ((List.finRange N.size).filter fun i => decide (FatTree.tier (FatTree.hostOf N i) = some 0)).map
    (·, .dst)

instance (N : Network) : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)

/-- **Every edge router selects a route for the destination when any `k` links fail**, from
the checks and `k + 1` link-disjoint chains to each edge router's `.dst`. -/
theorem reach_of_chains (N : Network) (U : Nat → Array Route) (e0 : Nat) (hc : Checks N U e0)
    (e0F : Fin N.size) (he0 : e0F.val = e0) (certs : Fin N.size × Idx → List Chain) (k : Nat)
    (hchains : (targetsOfN N).all (fun f => chainsOk (rootsOfN N e0F)
      (edgesOfN N (edgeCheckN N U e0)) k f.1 f.2 (certs f)) = true)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2)
    (hk : F.length ≤ k) :
    N.system.EventuallyStableExcept (FatTree.bothWays N F) (FatTree.Quiet N) N.init
      (FatTree.ReachDespiteFailures.Requirement N) := by
  refine (graph hc e0F he0).eventuallyStable_chains (X := N.init)
    (fun v => (graph hc e0F he0).inv_empty v) (targetsOfN N) k certs ?_ _ ?_ (FatTree.bothWays N F) F hk ?_
  · intro f hf
    simp only [List.all_eq_true] at hchains
    exact hchains f hf
  · intro Y _ hQ i hi
    have hmem : (i, Idx.dst) ∈ targetsOfN N := by
      simp only [targetsOfN, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq, Prod.mk.injEq, and_true]
      exact ⟨i, hi, rfl⟩
    obtain ⟨r, hr, hrn, _⟩ := hQ _ hmem
    exact ⟨r, hr, hrn⟩
  · intro x hx
    simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    have hne : i ≠ j := by
      obtain ⟨l, hl, hs⟩ := hF _ hij
      obtain ⟨_, _, _, _, hself, _⟩ := routerCheck_spec hc i
      intro h
      subst h
      exact hself l hl hs
    refine ⟨?_, ⟨i, j⟩, hij, ?_⟩
    · rcases hx with rfl | rfl
      · exact hne
      · exact fun h => hne h.symm
    · rcases hx with rfl | rfl <;> simp [sameLink]

end FatTree.Irregular.K12.Proof
