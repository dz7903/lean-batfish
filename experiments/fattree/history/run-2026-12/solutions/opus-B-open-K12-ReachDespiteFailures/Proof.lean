import experiments.fattree.runs.trial.Data
import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph of a network that passes the checks of `Data.lean`

Stated for any network `N`, universe `U`, route `c0` and router `o` (the origin) that pass
`Checks`, and instantiated in `Solution.lean` with the fat tree.
-/

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

namespace FatTree.Open.K12

variable {N : Network} {U : Nat → Array Route} {c0 : Route} {o : Fin N.size}

/-- The invariant: the routes for the destination are among `U`, and every route forwards. -/
def InvN (U : Nat → Array Route) (v : Fin N.size) (s : RouterState) : Prop :=
  KeepsBlock blk (U v.val) s ∧ AllFwd s

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, RouterState.routes, Every]

theorem states_inv {Y : Fin N.size → RouterState} (hY : ∀ w, InvN U w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) ∧ AllFwd (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact ⟨keepsBlock_empty, allFwd_empty⟩

theorem index_eq (hc : Checks N U c0 o) (v : Fin N.size) : N.routers[v].index = v.val := by
  have := hc.index
  simp only [indexOkN, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies] at this
  exact this v

theorem states_self (Y : Fin N.size → RouterState) (v : Fin N.size) : N.states Y v.val = Y v := by
  simp [Network.states]

theorem open_nh {v : Fin N.size} {x : Input} (hx : Open N v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

theorem open_fwd {v : Fin N.size} {x : Input} (hx : Open N v x) : ∀ a ∈ x, Fwd a.2 := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

/-- **An update**: it succeeds, keeps the invariant, and is the step on the input. -/
theorem step_spec (hc : Checks N U c0 o) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Open N v x) (hY : ∀ w, InvN U w (Y w)) :
    ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st ∧ N.system.update v Y x = st ∧
      InvN U v st := by
  obtain ⟨st, hst, hupd⟩ := update_ok N hc.step v Y x (open_nh hx)
  refine ⟨st, hst, hupd, ?_, ?_⟩
  · -- What comes from outside for the destination is rejected: filter it out.
    have hwan : wanOk N.routers[v] = true := by
      have := hc.wan
      simp only [wanOkN, Array.all_eq_true'] at this
      exact this _ (Array.getElem_mem _)
    have hst' := hst
    rw [step_filter N.routers N.routers[v] (N.states Y) x (fun a => !blk a.2.network)] at hst'
    · have hcheck : N.blockRouterCheck blk U menu0 N.routers[v] = true := by
        have := hc.block
        simp only [blockOkN, Array.all_eq_true'] at this
        exact this _ (Array.getElem_mem _)
      have := step_block hst' hcheck
        (by rw [index_eq hc]; exact (states_inv hY _).1)
        (by
          intro a ha hin
          have := (Array.mem_filter.mp ha).2
          simp only [InBlock] at hin
          simp [hin] at this)
        (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
        (fun l _ => (states_inv hY _).1)
      rwa [index_eq hc] at this
    · intro a ha hpa e he
      simp only [Bool.not_eq_false', blk, beq_iff_eq] at hpa
      simp only [wanOk, Array.all_eq_true'] at hwan
      have := hwan e he
      split at this
      · rename_i P hP
        exact importRoute_none hP (by rw [hpa]; exact this) (open_nh hx a ha)
      · cases this
  · have hfwd : fwdRouterB N.routers[v] = true := by
      have := hc.fwd
      simp only [fwdOkN, Array.all_eq_true'] at this
      exact this _ (Array.getElem_mem _)
    exact step_fwd hst hfwd (fun k => (states_inv hY k).2) (open_fwd hx)


/-- The converged predicates. -/
def QN (N : Network) (c0 : Route) (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, s => ∀ ip ∈ nhs N.routers[v], Bgp.resolvable (Rib.ofRoutes s.main) ip = true
  | .c0, s => c0 ∈ s.main
  | .has, s => ∃ r ∈ s.bgpBest, r.network = FatTree.dst ∧ r ≠ c0 ∧
      ((N.routers[v].config.exportBgpFromBgpRib = true ∧
        r.bgp.map (·.receivedFrom) = some .self) ∨ (Rib.ofRoutes s.main).isActive r = true)

theorem nonRouting_of_mainRib {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_bestBy hy)).2
  simpa using this

theorem mainRib_has {rs : Array Route} {b : Route} (hb : b ∈ rs) (hbr : b.nonRouting = false) :
    ∃ y ∈ mainRib rs, y.network = b.network := by
  obtain ⟨y, hy, hyn, _⟩ := bestBy_least (key := Rib.mainPreference)
    (rs := rs.filter (!·.nonRouting)) (Array.mem_filter.mpr ⟨hb, by simp [hbr]⟩)
  exact ⟨y, hy, hyn⟩

theorem main_has_base {main base a b c d e : Array Route}
    (hm : main = mainRib (base ++ a ++ b ++ c ++ d ++ e)) {r : Route} (hr : r ∈ base)
    (hnr : r.nonRouting = false) : ∃ y ∈ main, y.network = r.network := by
  subst hm; exact mainRib_has (by simp [hr]) hnr

/-- **CB-root**: the next hops of a router's sessions resolve after any update. -/
theorem root_conn (hc : Checks N U c0 o) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Open N v x) (hY : ∀ w, InvN U w (Y w)) :
    QN N c0 v .conn (N.system.update v Y x) := by
  obtain ⟨st, hst, hupd, hinv⟩ := step_spec hc v Y x hx hY
  rw [hupd]
  obtain ⟨ospfRes, isisRes, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro ip hip
  have hcon : connOk N.routers[v] ip = true := by
    have := hc.conn
    simp only [connOkN, Array.all_eq_true'] at this
    exact this _ (Array.getElem_mem _) ip hip
  simp only [connOk, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcon
  obtain ⟨b, hb, hbr, hbn⟩ := hcon
  obtain ⟨y, hy, hyn⟩ := main_has_base hmain hb hbr
  have hfwd : y.nonForwarding = false := hinv.2.tables.1 y hy
  rw [hmain] at hy ⊢
  exact resolvable_mainRib hy hfwd (by decide) (hyn.trans hbn)


/-- What `originOkN` says. -/
theorem origin_facts (hc : Checks N U c0 o) :
    N.routers[o].config.exportBgpFromBgpRib = true ∧ N.routers[o].announcements = #[] ∧
    N.routers[o].externalPeers = #[] ∧ c0 ∈ N.routers[o].base ∧ blk c0.network = true ∧
    c0.nonRouting = false ∧ c0.protocol = .connected ∧
    (∃ p, N.routers[o].bgp = some p ∧ p.aggregates = #[] ∧ ∃ pol,
      p.redistributionPolicy.bind N.routers[o].config.routingPolicies.find? = some pol ∧
      ∃ o', Bgp.redistribute N.routers[o].config p pol .redistribute c0 = .ok (some o')) ∧
    ∀ x ∈ U o, blk x.network = true →
      x = c0 ∨ (x.nonRouting = true ∧ x.bgp.map (·.receivedFrom) = some .self) := by
  have h := hc.origin
  simp only [originOkN, Bool.and_eq_true, Array.isEmpty_iff, Array.contains_iff_mem,
    Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_⟩
  · split at h8
    · rename_i p hp
      simp only [Bool.and_eq_true, Array.isEmpty_iff] at h8
      refine ⟨p, hp, h8.1, ?_⟩
      have h8 := h8.2
      split at h8
      · rename_i pol hpol
        refine ⟨pol, hpol, ?_⟩
        split at h8
        · exact ⟨_, ‹_›⟩
        · cases h8
      · cases h8
    · cases h8
  · intro x hx hb
    simp only [Array.all_eq_true'] at h9
    have := h9 x hx
    simp only [hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
      Bool.and_eq_true] at this
    exact this


/-- The BGP part of a step at router `v`. -/
theorem step_bgp (hc : Checks N U c0 o) {v : Fin N.size} {Y : Fin N.size → RouterState}
    {x : Input} {st : RouterState} (hst : N.routers[v].step N.routers (N.states Y) x = .ok st)
    {p : BgpProcess} (hp : N.routers[v].bgp = some p) :
    ∃ cands, N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main)
      x = .ok cands ∧ st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main)
        (Y v).bgp cands).2 := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [index_eq hc, states_self] at hbgp
  obtain ⟨cands, hcands, heq⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨cands, hcands, congrArg Prod.snd heq⟩

/-- The origin never selects its connected route as a BGP best path. -/
theorem not_c0_best (hc : Checks N U c0 o) {Y : Fin N.size → RouterState} {x : Input}
    {st : RouterState} (hst : N.routers[o].step N.routers (N.states Y) x = .ok st) :
    ∀ b ∈ st.bgpBest, b ≠ c0 := by
  obtain ⟨_, hann, hext, _, _, hnr, hproto, ⟨p, hp, hagg, _⟩, _⟩ := origin_facts hc
  obtain ⟨cands, hcands, hbest⟩ := step_bgp hc hst hp
  intro b hb hbc
  subst hbc
  rw [hbest] at hb
  have hb := mem_selectBgp (Or.inr hb)
  rcases bgpCandidates_from hcands hb with ⟨pol, mech, y, _, hy⟩ | ⟨a, ha, _⟩ |
      ⟨l, _, k, _, xs, _, y, _, hy⟩ | ⟨a, _, e, he, _⟩ | ⟨ys, hys, hy⟩
  · rw [redistribute_nonRouting hy] at hnr; cases hnr
  · rw [hann] at ha; simp at ha
  · rcases importRoute_protocol hy with h | h <;> rw [hproto] at h <;> cases h
  · rw [hext] at he; simp at he
  · obtain ⟨a, ha, _⟩ := Reasoning.aggregateRoutes_network hys _ hy
    rw [hagg] at ha; simp at ha

/-- **CB-root**: the origin's main RIB has its connected route for the destination. -/
theorem root_c0 (hc : Checks N U c0 o) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Open N o x) (hY : ∀ w, InvN U w (Y w)) :
    QN N c0 o .c0 (N.system.update o Y x) := by
  obtain ⟨st, hst, hupd, hinv⟩ := step_spec hc o Y x hx hY
  rw [hupd]
  show c0 ∈ st.main
  obtain ⟨_, _, _, hbase, hblk, hnr, _, _, honly⟩ := origin_facts hc
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨y, hy, hyn⟩ := main_has_base hmain hbase hnr
  have hyin : blk y.network = true := by rw [hyn]; exact hblk
  have hyU := (Every.ofKeeps hinv.1).1 y hy hyin
  have hynr : y.nonRouting = false := by
    have hy' := hy
    rw [hmain] at hy'
    exact nonRouting_of_mainRib hy'
  rcases honly y hyU hyin with rfl | ⟨h, _⟩
  · exact hy
  · rw [hynr] at h; cases h


/-- **CB-root**: once its main RIB has its connected route, the origin has a best path for the
destination that it advertises. -/
theorem root_has (hc : Checks N U c0 o) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Open N o x) (hY : ∀ w, InvN U w (Y w)) (hown : QN N c0 o .c0 (Y o)) :
    QN N c0 o .has (N.system.update o Y x) := by
  obtain ⟨st, hst, hupd, hinv⟩ := step_spec hc o Y x hx hY
  rw [hupd]
  obtain ⟨hexp, _, _, _, hblk, _, _, ⟨p, hp, _, pol, hpol, o', hred⟩, honly⟩ := origin_facts hc
  obtain ⟨cands, hcands, hbest⟩ := step_bgp hc hst hp
  -- The origin's redistributed route is a candidate.
  have hcand : ∃ c ∈ cands, c.network = FatTree.dst := by
    have hcands' := hcands
    unfold Router.bgpCandidates at hcands'
    obtain ⟨originated, horig, h⟩ := Model.bind_ok hcands'
    obtain ⟨_, _, h⟩ := Model.bind_ok h
    obtain ⟨_, _, h⟩ := Model.bind_ok h
    obtain ⟨_, _, h⟩ := Model.bind_ok h
    obtain ⟨_, _, h⟩ := Model.bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
        (if N.routers[o].config.exportBgpFromBgpRib = true then
          [(p.redistributionPolicy, OriginMechanism.redistribute),
            (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
      split <;> simp
    obtain ⟨zs, hzs0⟩ := collect_each horig hmem
    have hzs := hzs0
    simp only [hpol] at hzs
    have ho'zs : o' ∈ zs := collect_mem hzs (x := c0) (zs := #[o'])
      (Array.mem_toList_iff.mpr hown)
      (by simp only [Fin.getElem_fin] at hred ⊢; simp [hred, bind, Except.bind, pure, Except.pure])
      (by simp)
    have ho' := collect_mem horig hmem hzs0 ho'zs
    obtain ⟨y, hy, hyn⟩ := localBest_network p ho'
    obtain ⟨y', hy', hy'k⟩ := evictSameSource_source
      (Array.mem_append_left _ (Array.mem_append_left _ hy))
    refine ⟨y', hy', ?_⟩
    have : y'.network = y.network := congrArg Prod.fst hy'k
    rw [this, hyn, Reasoning.redistribute_network hred]
    simpa [blk] using hblk
  obtain ⟨c, hc', hcn⟩ := hcand
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y o).main) (old := (Y o).bgp) hc'
  rw [← hbest] at hb
  have hbne := not_c0_best hc hst b hb
  have hbin : blk b.network = true := by simp [blk, hbn, hcn]
  have hbU := (Every.ofKeeps hinv.1).2.2.1 b hb hbin
  refine ⟨b, hb, hbn.trans hcn, hbne, ?_⟩
  rcases honly b hbU hbin with h | ⟨_, h⟩
  · exact absurd h hbne
  · exact Or.inl ⟨hexp, h⟩


theorem bgp_of (hc : Checks N U c0 o) (v : Fin N.size) :
    ∃ p, N.routers[v].bgp = some p ∧ (Bgp.ribSettings p).multipath = false := by
  have h := hc.bgp
  simp only [bgpOkN, Array.all_eq_true'] at h
  have h := h _ (Array.getElem_mem (i := v.val) v.isLt)
  simp only [Fin.getElem_fin] at h ⊢
  split at h
  · rename_i p hp
    exact ⟨p, hp, by simpa using h⟩
  · cases h

theorem routing_of (hc : Checks N U c0 o) {v : Fin N.size} (hv : v ≠ o) :
    ∀ x ∈ U v, blk x.network = true → x.nonRouting = false ∧ x ≠ c0 := by
  have h := hc.routing
  simp only [routingOkN, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    beq_iff_eq, Array.all_eq_true'] at h
  intro x hx hb
  rcases h v with h | h
  · exact absurd h hv
  · have := h x hx
    simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
      bne_iff_ne, ne_eq] at this
    exact this.resolve_left (by simp)

theorem base_of (hc : Checks N U c0 o) {v : Fin N.size} (hv : v ≠ o) :
    N.routers[v].base.all (outsideB blk ·.network) = true := by
  have h := hc.base
  simp only [baseOkN, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    beq_iff_eq] at h
  rcases h v with h | h
  · exact absurd h hv
  · exact h

/-- **CB-edge**: over a session that passes `edgeOkN`, once the sender has a best path for the
destination that it advertises, and the receiver's next hops resolve, the receiver has one. -/
theorem edge_has (hc : Checks N U c0 o) {v : Fin N.size} (hv : v ≠ o) {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) (hs : l.sender < N.size)
    (hok : edgeOkN N U c0 N.routers[v] l = true)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Open N v x) (hY : ∀ w, InvN U w (Y w))
    (hsrc : QN N c0 ⟨l.sender, hs⟩ .has (Y ⟨l.sender, hs⟩)) (hown : QN N c0 v .conn (Y v)) :
    QN N c0 v .has (N.system.update v Y x) := by
  obtain ⟨st, hst, hupd, hinv⟩ := step_spec hc v Y x hx hY
  rw [hupd]
  obtain ⟨pv, hpv, hmp⟩ := bgp_of hc v
  obtain ⟨cands, hcands, hbest⟩ := step_bgp hc hst hpv
  -- The sender's best path.
  obtain ⟨r, hr, hrn, hrc0, hkeep⟩ := hsrc
  have hk : N.routers[l.sender]? = some N.routers[l.sender] := Array.getElem?_eq_getElem hs
  unfold edgeOkN at hok
  rw [hk] at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isSome_iff_exists,
    Array.all_eq_true'] at hok
  obtain ⟨⟨hap, pk, hpk⟩, hall⟩ := hok
  have hrin : blk r.network = true := by simp [blk, hrn]
  have hrU : r ∈ U l.sender := (Every.ofKeeps (hY ⟨l.sender, hs⟩).1).2.2.1 r hr hrin
  have hr' := hall r hrU
  simp only [hrin, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq, hrc0,
    false_or] at hr'
  split at hr'
  case h_2 => cases hr'
  rename_i e he
  split at hr'
  case h_2 => cases hr'
  rename_i z hz
  -- What the sender sends.
  obtain ⟨xs, hxs0⟩ := bgpCandidates_exports hcands hl hk
  have hxs := hxs0
  rw [states_self (v := ⟨l.sender, hs⟩)] at hxs
  have hexp : e ∈ xs := exports_mem' hxs hpk hap hr hkeep he
  -- The receiver's candidates.
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvesB at hr'
    unfold resolvedIn
    split
    · rename_i nh hnh
      rw [hnh] at hr'
      simp only [Bool.or_eq_true, beq_iff_eq, Array.contains_iff_mem] at hr' ⊢
      rcases hr' with h | h
      · exact Or.inl h
      · exact Or.inr (hown nh h)
    · rfl
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs0 e hexp z hz hres
  have hyn : y.network = FatTree.dst := by
    have : y.network = z.network := congrArg Prod.fst hyk
    rw [this, (Reasoning.importRoute_network hz).1, (Reasoning.exportRoute_network he).1, hrn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings pv)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  rw [← hbest] at hb
  have hbin : blk b.network = true := by simp [blk, hbn, hyn]
  have hbU := (Every.ofKeeps hinv.1).2.2.1 b hb hbin
  have hbnr := (routing_of hc hv b hbU hbin).1
  -- Its best path for the destination is in its main RIB.
  have hcheck : N.blockRouterCheck blk U menu0 N.routers[v] = true := by
    have := hc.block
    simp only [blockOkN, Array.all_eq_true'] at this
    exact this _ (Array.getElem_mem _)
  obtain ⟨others, hothers, hmain⟩ := step_main_block hst hcheck (base_of hc hv)
    (by rw [index_eq hc]; exact (states_inv hY _).1)
    (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
  rw [hpv] at hmain
  simp only [exposed, hmp, Bool.not_false, ite_true] at hmain
  obtain ⟨y', hy', hy'n⟩ := mainRib_has (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩)) hbnr
  have hy'in : blk y'.network = true := by rw [hy'n]; exact hbin
  have hy'best : y' ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib hy') with h | h
    · exact absurd hy'in (hothers y' h)
    · exact (Array.mem_filter.mp h).1
  have hy'U := (Every.ofKeeps hinv.1).2.2.1 y' hy'best hy'in
  refine ⟨y', hy'best, by rw [hy'n, hbn, hyn], (routing_of hc hv y' hy'U hy'in).2, Or.inr ?_⟩
  rw [hmain]
  exact isActive_mainRib hy'


/-! ## The CB-graph -/

/-- **The CB-graph** of a network that passes the checks. -/
def graph (hc : Checks N U c0 o) :
    SystemCBGraph N.system (Open N) Idx ({} : RouterState) where
  Inv := InvN U
  Q := QN N c0
  roots := rootsN N o
  edges := edgesN N U c0 o
  edge_ne e he := by
    simp only [edgesN, List.mem_flatMap, List.mem_finRange, true_and] at he
    obtain ⟨v, he⟩ := he
    unfold edgesOfN at he
    split at he
    · cases he
    · simp only [List.mem_filterMap] at he
      obtain ⟨l, _, hl⟩ := he
      split at hl
      · split at hl
        · cases hl
          rename_i _ h
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
          intro heq
          exact h.1 (congrArg Fin.val heq)
        · cases hl
      · cases hl
  inv_empty _ := ⟨keepsBlock_empty, allFwd_empty⟩
  inv_update v Y x hx hY := by
    obtain ⟨st, _, hupd, hinv⟩ := step_spec hc v Y x hx hY
    rw [hupd]; exact hinv
  root_update r hr Y x hx hY hown := by
    simp only [rootsN, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨v, rfl⟩ | rfl | rfl
    · exact root_conn hc v Y x hx hY
    · exact root_c0 hc Y x hx hY
    · exact root_has hc Y x hx hY (hown .c0 (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    simp only [edgesN, List.mem_flatMap, List.mem_finRange, true_and] at he
    obtain ⟨v, he⟩ := he
    unfold edgesOfN at he
    split at he
    · cases he
    · rename_i hv
      simp only [List.mem_filterMap] at he
      obtain ⟨l, hl, hle⟩ := he
      split at hle
      · rename_i hs
        split at hle
        · cases hle
          rename_i h
          simp only [Bool.and_eq_true] at h
          exact edge_has hc hv (Array.mem_toList_iff.mp hl) hs h.2 Y x hx hY hsrc
            (hown .conn (by simp))
        · cases hle
      · cases hle

theorem fromOrigin_of {r : Route} (h : fromOriginB r = true) : FatTree.FromOrigin r := by
  unfold fromOriginB at h
  unfold FatTree.FromOrigin
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    split at h
    · rename_i re hre
      exact ⟨re, hre, h⟩
    · cases h

/-- The requirement follows from the invariant and the converged predicates of the targets. -/
theorem requirement_of (hc : Checks N U c0 o) (Y : Fin N.size → RouterState)
    (hY : ∀ v, InvN U v (Y v)) (hQ : ∀ f ∈ targetsN N, QN N c0 f.1 f.2 (Y f.1)) :
    ReachOriginDespiteFailures.Requirement N Y := by
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · have : (i, Idx.has) ∈ targetsN N := by
      simp only [targetsN, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        Prod.mk.injEq, and_true, beq_iff_eq]
      exact ⟨i, hi, rfl⟩
    obtain ⟨r, hr, hrn, _⟩ := hQ _ this
    exact ⟨r, hr, hrn⟩
  · obtain ⟨hr, hrn⟩ := hr
    have hin : blk r.network = true := by simp [blk, hrn]
    have hrU := (Every.ofKeeps (hY i).1).2.2.1 r hr hin
    have h := hc.origins
    simp only [originsOkN, List.all_eq_true, List.mem_finRange, true_implies,
      Array.all_eq_true'] at h
    have := h i r hrU
    simp only [hin, Bool.not_true, Bool.false_or] at this
    exact fromOrigin_of this

/-- The failed links are links between two routers, each one of `F`. -/
theorem failed_links (hc : Checks N U c0 o) (F : List (Fin N.size × Fin N.size))
    (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2) :
    ∀ x ∈ FatTree.bothWays N F, x.1 ≠ x.2 ∧ ∃ y ∈ F, sameLink x y = true := by
  have hself : ∀ i j : Fin N.size, FatTree.Link N i j → i ≠ j := by
    intro i j ⟨l, hl, hs⟩ hij
    subst hij
    have h := hc.selfLinks
    simp only [selfLinksOkN, List.all_eq_true, List.mem_finRange, true_implies,
      Array.all_eq_true', bne_iff_ne, ne_eq] at h
    exact h i l hl hs
  intro x hx
  simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  obtain ⟨⟨i, j⟩, hij, hx | hx⟩ := hx
  · subst hx
    exact ⟨hself i j (hF _ hij), (i, j), hij, by simp [sameLink]⟩
  · subst hx
    exact ⟨fun h => hself i j (hF _ hij) h.symm, (i, j), hij, by simp [sameLink]⟩

end FatTree.Open.K12
