import experiments.fattree.runs.trial.Data
import experiments.fattree.runs.trial.Input

/-!
# The CB-graph of the fat tree, for the destination

Everything here assumes the computed checks (`allChecks Utable = true`).

* The invariant `Inv`: the router's routes for the destination are among `U` (`KeepsBlock`),
  and all its routes are usable for forwarding (`AllFwd`).
* The converged predicates: `conn` (the main RIB resolves the neighbors' addresses, and at
  `edge0_0` holds the connected route for the destination) and `sel` (the router selects a BGP
  route for the destination that a BGP RIB may select).
-/

namespace FatTree.Open.K20.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

attribute [local irreducible] FatTree.Open.K20.network

abbrev U (i : Nat) : Array Route := UT Utable i

theorem routerAt_fin (v : Fin network.size) : routerAt v.val = network.routers[v] := by
  simp [routerAt, Array.getD_eq_getD_getElem?]

theorem mem_routers (v : Fin network.size) : network.routers[v] ∈ network.routers :=
  Array.getElem_mem v.isLt

/-- The parts of the computed checks. -/
structure Checks : Prop where
  step : network.stepCheck = true
  fwd : ∀ r ∈ network.routers, fwdRouterB r = true
  index : ∀ v : Fin network.size, network.routers[v].index = v.val
  sender : ∀ v : Fin network.size, ∀ l ∈ network.routers[v].bgpLinks,
    l.sender < network.size ∧ l.sender ≠ v.val
  ext : ∀ r ∈ network.routers, ∀ e ∈ r.externalPeers, ∃ pol,
    e.2.localEnd.af.importPolicy.bind r.config.routingPolicies.find? = some pol ∧
    rejectFirst r.config pol FatTree.dst = true
  adm : admOkB = true
  conn : ∀ v : Fin network.size, connOkB v.val = true
  block : ∀ r ∈ network.routers, network.blockRouterCheck blk U (fun _ _ => #[]) r = true
  vf : ∀ i : Fin network.size, ∀ r ∈ U i.val, r.network = FatTree.dst → valleyFreeB i r = true
  orig : origOkB Utable = true
  chains : chainsAllB Utable = true

theorem checks_of (h : allChecks Utable = true) : Checks := by
  simp only [allChecks, Bool.and_eq_true, Array.all_eq_true', List.all_eq_true,
    List.mem_range, List.mem_finRange, true_implies] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hstep, hfwd⟩, hidx⟩, hext⟩, hadm⟩, hconn⟩, hblock⟩, hvf⟩, horig⟩, hchains⟩ := h
  refine ⟨hstep, hfwd, ?_, ?_, ?_, hadm, fun v => hconn v.val v.isLt, hblock, ?_, horig, hchains⟩
  · intro v
    simp only [indexOkB, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hidx
    have := (hidx v.val v.isLt).1
    rwa [routerAt_fin] at this
  · intro v l hl
    simp only [indexOkB, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      Array.all_eq_true', decide_eq_true_eq, bne_iff_ne, ne_eq] at hidx
    have := (hidx v.val v.isLt).2
    rw [routerAt_fin] at this
    exact this l hl
  · intro r hr e he
    simp only [extOkB, Array.all_eq_true'] at hext
    have := hext r hr e he
    split at this
    · exact ⟨_, by assumption, this⟩
    · cases this
  · intro i r hr hn
    have := hvf i r hr
    simpa [hn] using this

/-! ## The invariant -/

def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlock blk (U v.val) x ∧ AllFwd x

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, Every, RouterState.routes]

theorem states_inv {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact ⟨keepsBlock_empty, allFwd_empty⟩

theorem open_nextHop {v : Fin network.size} {x : Input} (hx : FatTree.Open network v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨net, path, comms, med, orig, h⟩ := hx a ha
  rw [h]
  rfl

theorem open_fwd {v : Fin network.size} {x : Input} (hx : FatTree.Open network v x) :
    ∀ a ∈ x, Fwd a.2 := by
  intro a ha
  obtain ⟨net, path, comms, med, orig, h⟩ := hx a ha
  rw [h]
  rfl

theorem update_step (hc : Checks) (v : Fin network.size) (Y : Fin network.size → RouterState)
    {x : Input} (hx : FatTree.Open network v x) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network hc.step v Y x (open_nextHop hx)

/-- The routes for the destination from outside leave no trace. -/
theorem step_drop (hc : Checks) (v : Fin network.size) (X : Nat → RouterState) {x : Input}
    (hx : FatTree.Open network v x) :
    network.routers[v].step network.routers X x =
      network.routers[v].step network.routers X (x.filter fun a => !blk a.2.network) := by
  apply step_filter
  rintro ⟨ip, rt⟩ ha hk
  simp only [Bool.not_eq_false'] at hk
  have hnet : rt.network = FatTree.dst := by simpa [blk] using hk
  unfold extImport
  simp only []
  split
  · rfl
  · rename_i ip' s hfind
    have hmem := Array.mem_of_find?_eq_some hfind
    obtain ⟨pol, hpol, hrej⟩ := hc.ext _ (mem_routers v) _ hmem
    rw [← hnet] at hrej
    rw [importRoute_rejectFirst hpol hrej (open_nextHop hx _ ha)]
    rfl

theorem step_inv (hc : Checks) (v : Fin network.size) {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv w (Y w)) {x : Input} (hx : FatTree.Open network v x) {st : RouterState}
    (h : network.routers[v].step network.routers (network.states Y) x = .ok st) : Inv v st := by
  have hidx := hc.index v
  constructor
  · rw [step_drop hc v _ hx] at h
    have := step_block (block := blk) (U := U) (menu := fun _ _ => #[]) (N := network) h
      (hc.block _ (mem_routers v)) (by rw [hidx]; exact (states_inv hY _).1)
      (by
        intro a ha hin
        have := (Array.mem_filter.mp ha).2
        simp only [Bool.not_eq_true'] at this
        rw [hin] at this
        cases this)
      (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
      (fun l _ => (states_inv hY _).1)
    rwa [hidx] at this
  · exact step_fwd h (hc.fwd _ (mem_routers v)) (fun k => (states_inv hY k).2) (open_fwd hx)

theorem update_inv (hc : Checks) (v : Fin network.size) (Y : Fin network.size → RouterState)
    (x : Input) (hx : FatTree.Open network v x) (hY : ∀ w, Inv w (Y w)) :
    Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step hc v Y hx
  rw [heq]
  exact step_inv hc v hY hx hst

/-! ## The converged predicates -/

def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn, x => (∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
    (v.val = e00Nat → ∃ y ∈ x.main, y.network = FatTree.dst ∧ y.nonRouting = false)
  | .sel, x => ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ goodB r = true

theorem mem_mainRib_routing {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y ∈ rs ∧ y.nonRouting = false := by
  unfold mainRib LeanBatfish.bestBy at hy
  have h1 := (Array.mem_filter.mp (mem_dedup hy)).1
  have h2 := Array.mem_filter.mp h1
  exact ⟨h2.1, by simpa using h2.2⟩

/-- The main RIB keeps a route for the network of each routing route offered to it. -/
theorem mainRib_has {rs : Array Route} {b : Route} (hb : b ∈ rs) (hnr : b.nonRouting = false) :
    ∃ y ∈ mainRib rs, y.network = b.network := by
  obtain ⟨y, hy, hn, _⟩ := bestBy_least (key := Rib.mainPreference)
    (rs := rs.filter (!·.nonRouting)) (Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩)
  exact ⟨y, hy, hn⟩

theorem mem_big {b : Route} {A B C D E F : Array Route} (h : b ∈ A) : b ∈ A ++ B ++ C ++ D ++ E ++ F := by
  simp [h]

theorem conn_root (hc : Checks) (v : Fin network.size) {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv w (Y w)) {x : Input} (hx : FatTree.Open network v x) :
    Q v .conn (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step hc v Y hx
  rw [heq]
  have hfwd := (AllFwd.tables (step_inv hc v hY hx hst).2).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hconn := hc.conn v
  simp only [connOkB, Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true, bne_iff_ne,
    ne_eq, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, routerAt_fin] at hconn
  obtain ⟨hl, he⟩ := hconn
  refine ⟨fun l hlm => ?_, fun hv => ?_⟩
  · obtain ⟨i, hi, hb⟩ := hl l hlm
    have hy : ∃ y ∈ st.main, y.network = network.routers[v].base[i].network := by
      rw [hmain]; exact mainRib_has (mem_big (Array.getElem_mem hi)) hb.1
    obtain ⟨y, hy, hyn⟩ := hy
    have hf := hfwd y hy
    rw [hmain] at hy ⊢
    exact resolvable_mainRib hy hf _ (hyn.trans hb.2)
  · rcases he with he | he
    · exact absurd hv he
    · obtain ⟨i, hi, hb⟩ := he
      have hy : ∃ y ∈ st.main, y.network = network.routers[v].base[i].network := by
        rw [hmain]; exact mainRib_has (mem_big (Array.getElem_mem hi)) hb.1
      obtain ⟨y, hy, hyn⟩ := hy
      refine ⟨y, hy, hyn.trans hb.2, ?_⟩
      rw [hmain] at hy
      exact (mem_mainRib_routing hy).2

theorem states_fin (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states]

/-- A router with a candidate for the destination selects a route for it. -/
theorem sel_of_cands (hc : Checks) (v : Fin network.size) {Y : Fin network.size → RouterState}
    {x : Input} (hx : FatTree.Open network v x) {p : BgpProcess} (hp : network.routers[v].bgp = some p)
    (hcand : ∀ cands, network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) x = .ok cands → ∃ c ∈ cands, c.network = FatTree.dst) :
    Q v .sel (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step hc v Y hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [hc.index v, states_fin] at hbgp
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨c, hcm, hcn⟩ := hcand cands hcands
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hcm
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
      cands).2 := congrArg Prod.snd hres
  refine ⟨b, hbest ▸ hb, hbn.trans hcn, ?_⟩
  have hadm := hc.adm
  simp only [admOkB, Array.all_eq_true', Bool.and_eq_true, Array.isEmpty_iff,
    decide_eq_true_eq] at hadm
  obtain ⟨⟨⟨⟨hka, hann⟩, hagg⟩, hext⟩, hlink⟩ := hadm _ (mem_routers v)
  rw [hp] at hagg
  have := bgpCandidates_admin hcands hka hann (by simpa using hagg) (m := 1)
    (fun e he => hext e he) (fun l hl => hlink l hl) b (mem_selectBgp (Or.inr hb))
  unfold goodB
  cases hnr : b.nonRouting
  · simp [this hnr]
  · rfl

theorem inv_main_U {v : Fin network.size} {x : RouterState} (h : Inv v x) {y : Route}
    (hy : y ∈ x.main) (hn : y.network = FatTree.dst) : y ∈ U v.val :=
  (Every.ofKeeps h.1).1 y hy (by simp [InBlock, blk, hn])

theorem inv_best_U {v : Fin network.size} {x : RouterState} (h : Inv v x) {y : Route}
    (hy : y ∈ x.bgpBest) (hn : y.network = FatTree.dst) : y ∈ U v.val :=
  (Every.ofKeeps h.1).2.2.1 y hy (by simp [InBlock, blk, hn])

/-- The CB-root of `edge0_0`: with its connected route for the destination in its main RIB, it
originates a route for it and selects one. -/
theorem sel_root (hc : Checks) (v : Fin network.size) (hv : v.val = e00Nat)
    {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) {x : Input}
    (hx : FatTree.Open network v x) (hown : Q v .conn (Y v)) :
    Q v .sel (network.system.update v Y x) := by
  have horig := hc.orig
  unfold origOkB at horig
  rw [← hv, routerAt_fin] at horig
  split at horig
  · cases horig
  · rename_i p hp
    refine sel_of_cands hc v hx hp fun cands hcands => ?_
    obtain ⟨y, hy, hyn, hynr⟩ := hown.2 hv
    have hyU := inv_main_U (hY v) hy hyn
    simp only [UT] at horig
    have := (Array.all_eq_true'.mp horig) y hyU
    simp only [Bool.or_eq_true, Bool.not_eq_true', hynr, List.any_eq_true] at this
    rcases this with (h | h) | ⟨⟨name, mech⟩, hnm, h⟩
    · simp [blk, hyn] at h
    · cases h
    · split at h
      · rename_i pol hpol
        cases hz : Bgp.redistribute network.routers[v].config p pol mech y with
        | error => rw [hz] at h; cases h
        | ok o =>
          cases o with
          | none => rw [hz] at h; cases h
          | some z =>
            obtain ⟨c, hc', hcn⟩ := bgpCandidates_originated hcands hnm hpol hy hz
            exact ⟨c, hc', hcn.trans ((Reasoning.redistribute_network hz).trans hyn)⟩
      · cases h

theorem mem_edgesOf {e : Edge network.size Idx} (he : e ∈ edgesOf Utable) :
    e.prem = .sel ∧ e.concl = .sel ∧ e.own = [.conn] ∧
      (routerAt e.dst.val).bgpLinks.any (·.sender == e.src.val) = true ∧
      sendsAllB Utable e.src.val e.dst.val = true := by
  simp only [edgesOf, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at he
  obtain ⟨v, u, h⟩ := he
  split at h
  · rename_i hok
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true] at hok
    exact ⟨rfl, rfl, rfl, hok.1, hok.2⟩
  · cases h

/-- A CB-edge: a router that selects a route its neighbor accepts makes the neighbor select
one. -/
theorem sel_edge (hc : Checks) {u v : Fin network.size} (hs : sendsAllB Utable u.val v.val = true)
    {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) {x : Input}
    (hx : FatTree.Open network v x) (hsrc : Q u .sel (Y u)) (hown : Q v .conn (Y v)) :
    Q v .sel (network.system.update v Y x) := by
  unfold sendsAllB at hs
  simp only [Bool.and_eq_true, Bool.not_eq_true', routerAt_fin, Option.isSome_iff_exists] at hs
  obtain ⟨⟨⟨_, ⟨p, hp⟩⟩, ⟨pu, hpu⟩⟩, hs⟩ := hs
  split at hs
  · cases hs
  · rename_i l hfind
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
    obtain ⟨⟨hap, hadv⟩, hall⟩ := hs
    have hl := Array.mem_of_find?_eq_some hfind
    have hlu : l.sender = u.val := by simpa using Array.find?_some hfind
    have hk : network.routers[l.sender]? = some network.routers[u] := by
      rw [hlu]; simp
    refine sel_of_cands hc v hx hp fun cands hcands => ?_
    obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
    rw [hlu, states_fin] at hxs
    obtain ⟨r, hr, hrn, hrg⟩ := hsrc
    have hrU := inv_best_U (hY u) hr hrn
    have := (Array.all_eq_true'.mp hall) r hrU
    simp only [Bool.or_eq_true, Bool.not_eq_true', hrg] at this
    rcases this with (h | h) | h
    · simp [blk, hrn] at h
    · cases h
    · split at h
      · rename_i e' he'
        split at h
        · rename_i z hz
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          have he'm := exports_mem_adv hxs hpu hap hadv hr he'
          have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
            unfold resolvedIn
            rw [h.2]
            simp [hown.1 l hl]
          obtain ⟨c, hcm, hck⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs
            (by rw [hlu, states_fin]; exact hxs) e' he'm z hz hres
          refine ⟨c, hcm, ?_⟩
          have := congrArg Prod.fst hck
          simp only [sourceKey] at this
          rw [this, h.1]
        · cases h
      · cases h

/-! ## The CB-graph -/

/-- **The CB-graph** of the fat tree for the destination. -/
def graph (hc : Checks) :
    SystemCBGraph network.system (FatTree.Open network) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edgesOf Utable
  edge_ne := by
    intro e he
    obtain ⟨_, _, _, hlink, _⟩ := mem_edgesOf he
    simp only [Array.any_eq_true, beq_iff_eq, routerAt_fin] at hlink
    obtain ⟨i, hi, hsi⟩ := hlink
    have := (hc.sender e.dst _ (Array.getElem_mem hi)).2
    intro heq
    rw [hsi, heq] at this
    exact this rfl
  inv_empty := fun _ => ⟨keepsBlock_empty, allFwd_empty⟩
  inv_update := fun v Y x hx hY => update_inv hc v Y x hx hY
  root_update := by
    intro r hr Y x hx hY hown
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_filterMap] at hr
    rcases hr with ⟨v, rfl⟩ | ⟨v, hv⟩
    · exact conn_root hc v hY hx
    · split at hv
      · rename_i hv0
        simp only [Option.some.injEq] at hv
        subst hv
        exact sel_root hc v hv0 hY hx (hown .conn (by simp))
      · cases hv
  edge_update := by
    intro e he Y x hx hY hsrc hown
    obtain ⟨hprem, hconcl, howns, _, hs⟩ := mem_edgesOf he
    rw [hconcl]
    rw [hprem] at hsrc
    rw [howns] at hown
    exact sel_edge hc hs hY hx hsrc (hown .conn (by simp))

/-- The chains certificate: chains found by the library's search. -/
def cert (f : Fin network.size × Idx) : List Chain :=
  (Search.make roots (edgesOf Utable)).findChains 10 f.1 f.2

theorem cert_ok (hc : Checks) :
    ∀ f ∈ targets, chainsOk roots (edgesOf Utable) 9 f.1 f.2 (cert f) = true := by
  have := hc.chains
  simp only [chainsAllB, List.all_eq_true] at this
  exact this

/-- The requirement follows from the invariant and the converged predicates. -/
theorem requirement (hc : Checks) (Y : Fin network.size → RouterState) (hY : ∀ v, Inv v (Y v))
    (hQ : ∀ f ∈ targets, Q f.1 f.2 (Y f.1)) :
    FatTree.ValleyFreeDespiteFailures.Requirement network Y := by
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · have hmem : (i, Idx.sel) ∈ targets := by
      simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      exact ⟨i, by simpa [FatTree.IsEdge] using hi, rfl⟩
    obtain ⟨r, hr, hrn, _⟩ := hQ _ hmem
    exact ⟨r, hr, hrn⟩
  · have hrU := inv_best_U (hY i) hr.1 hr.2
    have := hc.vf i r hrU hr.2
    unfold valleyFreeB at this
    split at this
    · rename_i l hl
      exact ⟨l, hl, upThenDown_of_B this⟩
    · cases this

end FatTree.Open.K20.VF
