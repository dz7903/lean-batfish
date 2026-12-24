import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph, for any network that passes the checks

Everything here is generic in the network `N`, the routes `U` each router may hold for the
destination, the origin `o` and its connected route `c0`; `Checks` collects the facts about
them that the solution establishes by computation.
-/

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning LeanBatfish.Theory IndexedCBGraph FatTree

/-- Checks on BGP distances: no policy sets them, the sessions' distances are positive, and
the router has no announcements nor aggregates. -/
def adminOkB (r : Router) : Bool :=
  r.config.keepsAdmin && r.announcements.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty
    | none => false) &&
  r.externalPeers.all (fun e => 1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) &&
  r.bgpLinks.all (fun l => 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))

/-- The origin redistributes `c0` into BGP as a route for the destination. -/
def originB (r : Router) (c0 : Route) : Bool :=
  match r.bgp with
  | some p => (bgpOrigination r.config p).any fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => match okSome (Bgp.redistribute r.config p pol mech c0) with
        | some y => y.network == dst
        | none => false
      | none => false
  | none => false

/-- A list of tiers climbs then descends, decided. -/
def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : UpThenDown l := by
  simp only [upThenDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

def valleyFreeB (N : Network) (i : Fin N.size) (x : Route) : Bool :=
  match pathTiers N i x with
  | some l => upThenDownB l
  | none => false

theorem valleyFree_of {N : Network} {i : Fin N.size} {x : Route} (h : valleyFreeB N i x = true) :
    ValleyFree N i x := by
  unfold valleyFreeB at h
  split at h
  · rename_i l hl; exact ⟨l, hl, upThenDown_of h⟩
  · cases h

/-- The facts about the network that the solution checks by computation. -/
structure Checks (N : Network) (U : Nat → Array Route) (o : Fin N.size) (c0 : Route) : Prop where
  step : N.stepCheck = true
  index : ∀ i : Fin N.size, N.routers[i].index = i.val
  block : ∀ i : Fin N.size, N.blockRouterCheck blk U menu N.routers[i] = true
  fwd : ∀ i : Fin N.size, fwdRouterB N.routers[i] = true
  admin : ∀ i : Fin N.size, adminOkB N.routers[i] = true
  nonRouting : ∀ i : Fin N.size, ∀ x ∈ U i.val, blk x.network = true → x.nonRouting = true →
    x.admin ≠ 0
  noSelf : ∀ i : Fin N.size, ∀ l ∈ N.routers[i].bgpLinks, l.sender ≠ i.val
  origin : originB N.routers[o] c0 = true
  c0_base : c0 ∈ N.routers[o].base
  c0_nr : c0.nonRouting = false
  c0_blk : blk c0.network = true
  c0_only : ∀ x ∈ U o.val, blk x.network = true → x.nonRouting = false → x = c0
  valley : ∀ i : Fin N.size, ∀ x ∈ U i.val, blk x.network = true → valleyFreeB N i x = true

section
variable {N : Network} {U : Nat → Array Route} {o : Fin N.size} {c0 : Route}

def Inv (N : Network) (U : Nat → Array Route) (v : Fin N.size) (s : RouterState) : Prop :=
  KeepsBlock blk (U v.val) s ∧ AllFwd s

def Q (N : Network) (c0 : Route) (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, s => ∀ b ∈ N.routers[v].base, b.nonRouting = false → ∀ ip,
      b.network = Prefix.make ip b.network.len → Bgp.resolvable (Rib.ofRoutes s.main) ip = true
  | .orig, s => c0 ∈ s.main
  | .has, s => ∃ r ∈ s.bgpBest, r.network = dst ∧ r.admin ≠ 0

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, RouterState.routes, Every]

theorem states_keeps {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).1
  · exact keepsBlock_empty

theorem states_fwd {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U w (Y w)) (k : Nat) :
    AllFwd (N.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).2
  · exact allFwd_empty

theorem states_at (Y : Fin N.size → RouterState) (v : Fin N.size) : N.states Y v.val = Y v := by
  unfold Network.states
  simp [v.isLt]

/-- The update of router `v` with no input is its step, which succeeds. -/
theorem update_step (hc : Checks N U o c0) (v : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update v Y #[] = st :=
  update_ok N hc.step v Y #[] (by simp)

theorem step_inv (hc : Checks N U o c0) {v : Fin N.size} {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N U w (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : Inv N U v st := by
  have hk := step_block (menu := menu) hst (hc.block v) (states_keeps hY _) (by simp)
    (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
  rw [hc.index v] at hk
  exact ⟨hk, step_fwd hst (hc.fwd v) (states_fwd hY) (by simp)⟩

theorem inv_update (hc : Checks N U o c0) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Quiet N v x) (hY : ∀ w, Inv N U w (Y w)) :
    Inv N U v (N.system.update v Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_step hc v Y
  rw [heq]
  exact step_inv hc hY hst

theorem mem_rs {b : Route} {B s g o i e : Array Route} (hb : b ∈ B) :
    b ∈ B ++ s ++ g ++ o ++ i ++ e := by
  simp only [Array.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))

theorem mainRib_nr {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) : y.nonRouting = false := by
  unfold mainRib at hy
  have := (Array.mem_filter.mp (mem_bestBy hy)).2
  simpa using this

/-- The connected routes of a router are in its main RIB after an update, and resolve. -/
theorem conn_update (hc : Checks N U o c0) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Quiet N v x) (hY : ∀ w, Inv N U w (Y w)) :
    Q N c0 v .conn (N.system.update v Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_step hc v Y
  rw [heq]
  have hinv := step_inv hc hY hst
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro b hb hnr ip hnet
  have key : ∀ rs, st.main = mainRib rs → b ∈ rs →
      Bgp.resolvable (Rib.ofRoutes st.main) ip = true := by
    intro rs hrs hbrs
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨b, hbrs, rfl, hnr⟩
    have hyf : y.nonForwarding = false := by
      have := (AllFwd.tables hinv.2).1
      rw [hrs] at this
      exact this y hy
    rw [hrs]
    exact resolvable_mainRib hy hyf b.network.len.isLt (by rw [hyn]; exact hnet)
  exact key _ hmain (mem_rs hb)

/-- The origin's connected route to the destination is in its main RIB after an update. -/
theorem orig_update (hc : Checks N U o c0) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Quiet N o x) (hY : ∀ w, Inv N U w (Y w)) :
    Q N c0 o .orig (N.system.update o Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_step hc o Y
  rw [heq]
  have hinv := step_inv hc hY hst
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have key : ∀ rs, st.main = mainRib rs → c0 ∈ rs → c0 ∈ st.main := by
    intro rs hrs hbrs
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨c0, hbrs, rfl, hc.c0_nr⟩
    have hynr := mainRib_nr hy
    rw [← hrs] at hy
    have hblk : blk y.network = true := by rw [hyn]; exact hc.c0_blk
    have hyU : y ∈ U o.val := (Every.ofKeeps hinv.1).1 y hy hblk
    rw [← hc.c0_only y hyU hblk hynr]
    exact hy
  exact key _ hmain (mem_rs hc.c0_base)

theorem bgp_some (hc : Checks N U o c0) (v : Fin N.size) : ∃ p, N.routers[v].bgp = some p := by
  have h := hc.admin v
  unfold adminOkB at h
  split at h
  · exact ⟨_, ‹_›⟩
  · simp at h

/-- A router that has a candidate for the destination selects a route for it. -/
theorem has_of_cand (hc : Checks N U o c0) {v : Fin N.size} {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N U w (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st)
    {p : BgpProcess} (hp : N.routers[v].bgp = some p) {old : RouterState} {oldMain : Rib}
    {cands : Array Route}
    (hcands : N.routers[v].bgpCandidates N.routers p (N.states Y) old oldMain #[] = .ok cands)
    (hsel : (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) oldMain old.bgp cands)
    {c : Route} (hcm : c ∈ cands) (hcn : c.network = dst) : Q N c0 v .has st := by
  have hinv := step_inv hc hY hst
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p) (main := oldMain)
    (old := old.bgp) hcm
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) oldMain old.bgp cands).2 := by
    rw [← hsel]
  rw [← hbest] at hb
  refine ⟨b, hb, hbn.trans hcn, ?_⟩
  have ha := hc.admin v
  simp only [adminOkB, hp, Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true',
    decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨hka, hann⟩, hagg⟩, hext⟩, hlink⟩ := ha
  cases hnr : b.nonRouting
  · have := bgpCandidates_admin hcands hka hann hagg (m := 1) hext hlink b hbc hnr
    omega
  · have hblk : blk b.network = true := by simp [blk, hbn, hcn]
    exact hc.nonRouting v b ((Every.ofKeeps hinv.1).2.2.1 b hb hblk) hblk hnr

theorem okSome_eq {m : EvalM (Option Route)} {y : Route} (h : okSome m = some y) :
    m = .ok (some y) := by
  unfold okSome at h
  split at h <;> simp_all

theorem routeOk_spec {k r : Router} {l : BgpLink} {x : Route} (h : routeOk k r l x = true) :
    ∃ e z, Bgp.exportRoute k.config l.session.reverse x = .ok (some e) ∧
      Bgp.importRoute r.config l.session e = .ok (some z) ∧ z.network = dst ∧ nhOk r z = true := by
  unfold routeOk at h
  split at h
  · rename_i e he
    split at h
    · rename_i z hz
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨e, z, okSome_eq he, okSome_eq hz, h⟩
    · cases h
  · cases h

theorem getElem?_fin (N : Network) (u : Fin N.size) : N.routers[u.val]? = some N.routers[u] := by
  simp

/-- The CB-edges: a router selects a route for the destination once a neighbor whose session
passes the routes of `U` selects one, and its own connected routes are in. -/
theorem has_edge (hc : Checks N U o c0) {u v : Fin N.size} {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) (hlk : linkOk N U u v l = true)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Quiet N v x) (hY : ∀ w, Inv N U w (Y w))
    (hu : Q N c0 u .has (Y u)) (hv : Q N c0 v .conn (Y v)) :
    Q N c0 v .has (N.system.update v Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_step hc v Y
  rw [heq]
  simp only [linkOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Array.all_eq_true',
    Bool.or_eq_true] at hlk
  obtain ⟨⟨⟨⟨hsender, hbu⟩, hap⟩, hadv⟩, hall⟩ := hlk
  obtain ⟨rr, hrr, hrn, hra⟩ := hu
  have hblk : blk rr.network = true := by simp [blk, hrn]
  have hrU : rr ∈ U u.val := (Every.ofKeeps (hY u).1).2.2.1 rr hrr hblk
  have hro : routeOk N.routers[u] N.routers[v] l rr = true := by
    rcases hall rr hrU with (h | h) | h
    · simp [hblk] at h
    · exact absurd h hra
    · exact h
  obtain ⟨pu, hpu⟩ : ∃ p, N.routers[u].bgp = some p := Option.isSome_iff_exists.mp hbu
  obtain ⟨e, z, he, hz, hzn, hnh⟩ := routeOk_spec hro
  obtain ⟨p, hp⟩ := bgp_some hc v
  obtain ⟨_, _, _, _, _, _, h3, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp h3
  have hk : N.routers[l.sender]? = some N.routers[u] := by rw [hsender]; exact getElem?_fin N u
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hxs' : N.routers[u].exports (Y u) l.session.reverse = .ok xs := by
    rw [hsender, states_at] at hxs; exact hxs
  have hex : e ∈ xs := exports_mem_adv hxs' hpu hap hadv hrr he
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    rw [hc.index v, states_at]
    unfold nhOk at hnh
    unfold resolvedIn
    split at hnh
    · rename_i nh hnhe
      simp only [Array.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hnh
      obtain ⟨i, hi, hbnr, hbnet⟩ := hnh
      rw [hnhe]
      simp only [Bool.or_eq_true]
      exact Or.inr (hv _ (Array.getElem_mem hi) hbnr nh hbnet)
    · cases hnh
  obtain ⟨y, hy, hkey⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hex z hz hres
  have hyn : y.network = z.network := by
    unfold sourceKey at hkey
    exact (Prod.mk.inj hkey).1
  exact has_of_cand hc hY hst hp hcands hsel hy (hyn.trans hzn)

/-- The CB-root of the origin: once its connected route to the destination is in its main RIB,
it originates a BGP route for it and selects one. -/
theorem has_root (hc : Checks N U o c0) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Quiet N o x) (hY : ∀ w, Inv N U w (Y w)) (horig : Q N c0 o .orig (Y o)) :
    Q N c0 o .has (N.system.update o Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_step hc o Y
  rw [heq]
  obtain ⟨p, hp⟩ := bgp_some hc o
  obtain ⟨_, _, _, _, _, _, h3, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp h3
  have hold : N.states Y N.routers[o].index = Y o := by rw [hc.index o, states_at]
  -- The route `c0` redistributes into.
  have hor := hc.origin
  unfold originB at hor
  rw [hp] at hor
  simp only [List.any_eq_true] at hor
  obtain ⟨⟨name, mech⟩, hmem, hor⟩ := hor
  simp only [] at hor
  split at hor
  case h_2 => cases hor
  rename_i pol hpol
  split at hor
  case h_2 => cases hor
  rename_i y hy
  have hred := okSome_eq hy
  have hyn : y.network = dst := by simpa using hor
  have hcands' := hcands
  unfold Router.bgpCandidates at hcands'
  obtain ⟨originated, h1, hcands'⟩ := bind_ok hcands'
  obtain ⟨announced, _, hcands'⟩ := bind_ok hcands'
  obtain ⟨received, _, hcands'⟩ := bind_ok hcands'
  obtain ⟨external, _, hcands'⟩ := bind_ok hcands'
  obtain ⟨aggs, _, hcands'⟩ := bind_ok hcands'
  simp only [pure, Except.pure, Except.ok.injEq] at hcands'
  have hmem' : (name, mech) ∈ (if N.routers[o].config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simpa [bgpOrigination] using hmem
  obtain ⟨zs, hzs0⟩ := collect_each h1 hmem'
  have hzs := hzs0
  simp only [hpol] at hzs
  have hc0 : c0 ∈ (N.states Y N.routers[o].index).main.toList := by
    rw [hold]; exact Array.mem_toList_iff.mpr horig
  have hyzs : y ∈ zs := collect_mem hzs hc0 (zs := #[y])
    (by rw [hred]; rfl) (by simp)
  have hyo : y ∈ originated := collect_mem h1 hmem' hzs0 hyzs
  obtain ⟨y', hy', hy'n⟩ := localBest_net p originated hyo
  have hex : ∃ c ∈ cands, c.network = dst := by
    rw [← hcands']
    obtain ⟨y'', hy'', hkey⟩ := evictSameSource_source
      (Array.mem_append_left _ (Array.mem_append_left _ hy'))
    refine ⟨y'', hy'', ?_⟩
    unfold sourceKey at hkey
    exact (Prod.mk.inj hkey).1.trans (hy'n.trans hyn)
  obtain ⟨c, hcm, hcn⟩ := hex
  exact has_of_cand hc hY hst hp hcands hsel hcm hcn

theorem mem_edgesN {e : Edge N.size Idx} (he : e ∈ edgesN N U) :
    e.prem = .has ∧ e.own = [.conn] ∧ e.concl = .has ∧ e.src ≠ e.dst ∧
      edgeOk N U e.src e.dst = true := by
  simp only [edgesN, List.mem_flatMap, List.mem_filterMap] at he
  obtain ⟨v, _, l, _, hsome⟩ := he
  split at hsome
  · split at hsome
    · rename_i h hc'
      simp only [Option.some.injEq] at hsome
      subst hsome
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
      refine ⟨rfl, rfl, rfl, ?_, hc'.2⟩
      intro heq
      exact hc'.1 (congrArg Fin.val heq)
    · cases hsome
  · cases hsome

instance : DecidableEq (N.system.State) := inferInstanceAs (DecidableEq RouterState)

/-- The CB-graph. -/
def graph (hc : Checks N U o c0) : SystemCBGraph N.system (Quiet N) Idx ({} : RouterState) where
  Inv := Inv N U
  Q := Q N c0
  roots := rootsN N o
  edges := edgesN N U
  edge_ne e he := (mem_edgesN he).2.2.2.1
  inv_empty _ := ⟨keepsBlock_empty, allFwd_empty⟩
  inv_update := inv_update hc
  root_update r hr Y x hx hY hown := by
    simp only [rootsN, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with ⟨v, _, rfl⟩ | rfl | rfl
    · exact conn_update hc v Y x hx hY
    · exact orig_update hc Y x hx hY
    · exact has_root hc Y x hx hY (hown .orig (by simp))
  edge_update e he Y x hx hY hprem hown := by
    obtain ⟨hp, ho, hcl, _, hok⟩ := mem_edgesN he
    rw [hp] at hprem
    rw [ho] at hown
    rw [hcl]
    unfold edgeOk at hok
    obtain ⟨l, hl, hlk⟩ := Array.any_eq_true'.mp hok
    exact has_edge hc hl hlk Y x hx hY hprem (hown .conn (by simp))

/-- **The property, for any network that passes the checks.** -/
theorem main (hc : Checks N U o c0) (cert : Fin N.size × Idx → List Chain)
    (hcert : ∀ f ∈ targetsN N, chainsOk (rootsN N o) (edgesN N U) 5 f.1 f.2 (cert f) = true)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2) (hk : F.length ≤ 5) :
    N.system.EventuallyStableExcept (bothWays N F) (Quiet N) N.init
      (ValleyFreeDespiteFailures.Requirement N) := by
  refine (graph hc).eventuallyStable_chains (X := N.init)
    (fun _ => ⟨keepsBlock_empty, allFwd_empty⟩) (targetsN N) 5 cert hcert _ ?_ (bothWays N F) F hk ?_
  · intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · have hmem : (i, Idx.has) ∈ targetsN N := by
        simp only [targetsN, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
        exact ⟨i, by simpa [IsEdge] using hi, rfl⟩
      obtain ⟨r, hr, hrn, _⟩ := hQ _ hmem
      exact ⟨r, hr, hrn⟩
    · obtain ⟨hr, hrn⟩ := hr
      have hblk : blk r.network = true := by simp [blk, hrn]
      exact valleyFree_of (hc.valley i r ((Every.ofKeeps (hY i).1).2.2.1 r hr hblk) hblk)
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    have hne : i ≠ j := by
      obtain ⟨l, hl, hs⟩ := hF _ hij
      intro h
      subst h
      exact hc.noSelf i l hl hs
    refine ⟨?_, ⟨i, j⟩, hij, ?_⟩
    · rcases hx with rfl | rfl
      · exact hne
      · exact Ne.symm hne
    · rcases hx with rfl | rfl <;> simp [sameLink]

/-! ## The checks, computed -/

def allFin (n : Nat) (f : Fin n → Bool) : Bool := (List.finRange n).all f

theorem allFin_spec {n : Nat} {f : Fin n → Bool} (h : allFin n f = true) (i : Fin n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

def checksB (N : Network) (U : Nat → Array Route) (o : Fin N.size) (c0 : Route) : Bool :=
  N.stepCheck &&
  allFin N.size (fun i => N.routers[i].index == i.val) &&
  allFin N.size (fun i => N.blockRouterCheck blk U menu N.routers[i]) &&
  allFin N.size (fun i => fwdRouterB N.routers[i]) &&
  allFin N.size (fun i => adminOkB N.routers[i]) &&
  allFin N.size (fun i => (U i.val).all fun x => !blk x.network || !x.nonRouting || x.admin != 0) &&
  allFin N.size (fun i => N.routers[i].bgpLinks.all fun l => l.sender != i.val) &&
  originB N.routers[o] c0 &&
  N.routers[o].base.contains c0 &&
  !c0.nonRouting &&
  blk c0.network &&
  (U o.val).all (fun x => !blk x.network || x.nonRouting || x == c0) &&
  allFin N.size (fun i => (U i.val).all fun x => !blk x.network || valleyFreeB N i x)

theorem checks_of {N : Network} {U : Nat → Array Route} {o : Fin N.size} {c0 : Route}
    (h : checksB N U o c0 = true) : Checks N U o c0 := by
  simp only [checksB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := h
  refine ⟨h1, fun i => by simpa using allFin_spec h2 i, allFin_spec h3, allFin_spec h4,
    allFin_spec h5, ?_, ?_, h8, Array.contains_iff_mem.mp h9, by simpa using h10, h11, ?_, ?_⟩
  · intro i x hx hb hn
    have := Array.all_eq_true'.mp (allFin_spec h6 i) x hx
    simp_all
  · intro i l hl hs
    have := Array.all_eq_true'.mp (allFin_spec h7 i) l hl
    simp_all
  · intro x hx hb hn
    have := Array.all_eq_true'.mp h12 x hx
    simp_all
  · intro i x hx hb
    have := Array.all_eq_true'.mp (allFin_spec h13 i) x hx
    simp_all

end

end FatTree.Irregular.K12.Sol
