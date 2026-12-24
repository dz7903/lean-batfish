import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Lemmas

set_option linter.unusedSimpArgs false
/-!
# The CB-graph of a network that passes the checks

For any network `N` and lists `Ua` that pass `allChecks`, a `SystemCBGraph` of `N` under the
setting `Open N`, and from it (`SystemCBGraph.eventuallyStable`) the property `ReachOrigin`.

* Invariant: the router keeps the destination's block in `Uof Ua v` (`KeepsBlock`).
* Predicates (`Q`): 0 = the router's BGP neighbours' addresses resolve; 1 = its main RIB has its
  connected route for the destination; 2 = it selects a route for the destination that it keeps
  for export.
* Roots: (v, 0) for every router; (edge0_0, 1); (edge0_0, 2) given (edge0_0, 1).
* Edges: (u, 2) → (v, 2), given (v, 0), over each link that passes `edgeB`.
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph LeanBatfish.Reasoning

/-- The invariant. -/
def Inv (N : Network) (Ua : Array (Array Route)) (v : Fin N.size) (s : RouterState) : Prop :=
  KeepsBlock blk (Uof Ua v.val) s

section

variable {N : Network} {Ua : Array (Array Route)}

theorem states_keeps {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N Ua w (Y w)) (k : Nat) :
    KeepsBlock blk (Uof Ua k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

theorem states_self {Y : Fin N.size → RouterState} {i : Fin N.size}
    (h : N.routers[i].index = i.val) : N.states Y N.routers[i].index = Y i := by
  unfold Network.states
  rw [h]
  simp [i.isLt]

theorem blk_dst : blk FatTree.dst = true := by simp [blk]

theorem fitsOpt_of {U : Array Route} {e : EvalM (Option Route)}
    (h : ∀ z, e = .ok (some z) → fitsB blk U z = true) : fitsOpt blk U e = true := by
  cases e with
  | error => rfl
  | ok o => cases o with
    | none => rfl
    | some z => exact h z rfl

/-- The imports from peers outside the network fit, whatever they announce. -/
theorem ext_fits {r : Router} (hext : extB r = true) {U : Array Route} :
    ∀ e ∈ r.externalPeers, ∀ y : Route, fitsOpt blk U (Bgp.importRoute r.config e.2 y) = true := by
  intro e he y
  unfold extB at hext
  have := Array.all_eq_true'.mp hext e he
  obtain ⟨ip, s⟩ := e
  simp only at this ⊢
  split at this
  · rename_i P hP
    apply fitsOpt_of
    intro z hz
    by_cases hy : blk y.network = true
    · have hyn : y.network = FatTree.dst := by simpa [blk] using hy
      exact absurd hz (importRoute_reject hP (hyn ▸ this) z)
    · simp only [fitsB, (importRoute_network hz).1, hy, Bool.not_false, Bool.true_or]
  · cases this

theorem blockRouterCheck_menu {U : Nat → Array Route} {menu : Nat → Ip → Array Route}
    {r : Router} (h : N.blockRouterCheck blk U menu0 r = true) (hext : extB r = true) :
    N.blockRouterCheck blk U menu r = true := by
  simp only [Network.blockRouterCheck, bgpBlockB, Bool.and_eq_true] at h ⊢
  obtain ⟨h1, ⟨⟨hA, hB⟩, _⟩, hD⟩ := h
  refine ⟨h1, ⟨⟨hA, hB⟩, ?_⟩, hD⟩
  refine Array.all_eq_true'.mpr fun e he => Array.all_eq_true'.mpr fun y _ => ext_fits hext e he y

theorem routerB_parts {i : Fin N.size} (h : routerB N Ua i = true) :
    N.routers[i].index = i.val ∧ N.blockRouterCheck blk (Uof Ua) menu0 N.routers[i] = true ∧
    extB N.routers[i] = true ∧ connB N.routers[i] = true ∧ bestB N.routers[i] (Uof Ua i.val) = true ∧
    ∀ x ∈ Uof Ua i.val, blk x.network = true → fromOriginB x = true := by
  simp only [routerB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun x hx hb => ?_⟩
  have := Array.all_eq_true'.mp h6 x hx
  simpa [hb] using this

theorem open_nextHop {x : Input} (hx : FatTree.Open N v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

/-- **The invariant is kept** by every update. -/
theorem inv_update (hstep : N.stepCheck = true) (hr : ∀ i, routerB N Ua i = true)
    (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : FatTree.Open N v x)
    (hY : ∀ w, Inv N Ua w (Y w)) : Inv N Ua v (N.system.update v Y x) := by
  obtain ⟨st, hst, hup⟩ := update_ok N hstep v Y x (open_nextHop hx)
  rw [hup]
  obtain ⟨hidx, hc, hext, -⟩ := routerB_parts (hr v)
  have := step_block (menu := fun _ _ => x.map (·.2)) hst (blockRouterCheck_menu hc hext)
    (states_keeps hY _) (fun a ha _ => Array.mem_map_of_mem ha)
    (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
  unfold Inv
  rw [hidx] at this
  exact this

theorem step_cands {r : Router} {X : Nat → RouterState} {x : Input} {st : RouterState}
    (hst : r.step N.routers X x = .ok st) {p : BgpProcess} (hp : r.bgp = some p) :
    ∃ cands, r.bgpCandidates N.routers p X (X r.index) (Rib.ofRoutes (X r.index).main) x = .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main)
        (X r.index).bgp cands := by
  obtain ⟨_, _, _, _, _, _, hbgp, -⟩ := step_parts hst
  exact Router.bgpStep_cands hp hbgp

/-- A router whose BGP candidates include a route for the destination reaches predicate 2. -/
theorem best_of_cand {v : Fin N.size} (hr : routerB N Ua v = true) {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N Ua w (Y w)) {x : Input} {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) x = .ok st) (hinv : Inv N Ua v st)
    {p : BgpProcess} (hp : N.routers[v].bgp = some p) {cands : Array Route}
    (hcands : N.routers[v].bgpCandidates N.routers p (N.states Y) (N.states Y N.routers[v].index)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main) x = .ok cands)
    (hsel : (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main) (N.states Y N.routers[v].index).bgp cands)
    (hc : ∃ c ∈ cands, c.network = FatTree.dst) : Q N v 2 st := by
  obtain ⟨hidx, hblock, -, -, hB, -⟩ := routerB_parts hr
  obtain ⟨c, hc, hcn⟩ := hc
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hc
  have hbest : st.bgpBest = _ := congrArg Prod.snd hsel
  rw [← hbest] at hb
  have hbc : b ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hb))
  unfold bestB at hB
  rw [hp] at hB
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Array.isEmpty_iff,
    decide_eq_true_eq] at hB
  obtain ⟨⟨⟨⟨⟨⟨hmp, hadm⟩, hann⟩, hagg⟩, hext⟩, hlink⟩, hU⟩ := hB
  have hadm' := bgpCandidates_admin hcands hadm hann hagg (m := 20) hext hlink b hbc
  have hbdst : b.network = FatTree.dst := hbn.trans hcn
  have hblkb : blk b.network = true := by rw [hbdst]; exact blk_dst
  have hcand : candLike b = true := by
    unfold candLike
    cases hnr : b.nonRouting
    · simpa using hadm' hnr
    · rfl
  have hbU : b ∈ Uof Ua v.val := hinv.1 b (by simp [hb]) hblkb
  have := hU b hbU
  simp only [hblkb, hcand, Bool.and_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at this
  refine ⟨b, hb, hbdst, hcand, ?_⟩
  rcases this with ⟨-, hkeep⟩ | ⟨⟨hnr, hbase⟩, hall⟩
  · exact Or.inl hkeep
  · right
    obtain ⟨others, hothers, hmain⟩ := step_main_block hst hblock (Array.all_eq_true'.mpr hbase) (states_keeps hY _)
      (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
    simp only [hp] at hmain
    have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
      unfold exposed; simp [hmp]
    rw [hexp] at hmain
    rw [hmain]
    apply isActive_mainRib
    refine mem_mainRib_of_best (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩))
      hnr ?_
    intro y hy hyn hynr
    rcases Array.mem_append.mp hy with hy | hy
    · exact absurd (show blk y.network = true by rw [hyn]; exact hblkb) (hothers y hy)
    · have hy := (Array.mem_filter.mp hy).1
      have hyb : blk y.network = true := by rw [hyn]; exact hblkb
      have hyU : y ∈ Uof Ua v.val := hinv.1 y (by simp [hy]) hyb
      have := hall y hyU
      simp only [hyb, hynr, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at this
      simpa using this

theorem mem_edgesOf {e : Edge N.size Nat} (he : e ∈ edgesOf N Ua) :
    ∃ v : Fin N.size, ∃ l ∈ N.routers[v].bgpLinks, ∃ h : l.sender < N.size, edgeB N Ua v.val l = true ∧
      e = { src := ⟨l.sender, h⟩, prem := 2, dst := v, own := [0], concl := 2 } := by
  simp only [edgesOf, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Array.mem_toList_iff] at he
  obtain ⟨v, l, hl, hs⟩ := he
  split at hs
  · rename_i h
    split at hs
    · rename_i hok
      cases hs
      exact ⟨v, l, hl, h, hok, rfl⟩
    · cases hs
  · cases hs

theorem bgp_of_routerB {v : Fin N.size} (hr : routerB N Ua v = true) :
    ∃ p, N.routers[v].bgp = some p := by
  obtain ⟨-, -, -, -, hB, -⟩ := routerB_parts hr
  unfold bestB at hB
  cases hp : N.routers[v].bgp with
  | none => rw [hp] at hB; cases hB
  | some p => exact ⟨p, rfl⟩

theorem states_lt {Y : Fin N.size → RouterState} {k : Nat} (h : k < N.size) :
    N.states Y k = Y ⟨k, h⟩ := by
  unfold Network.states; simp [h]

/-- **CB-edges.** -/
theorem edge_vc (hstep : N.stepCheck = true) (hr : ∀ i, routerB N Ua i = true)
    (e : Edge N.size Nat) (he : e ∈ edgesOf N Ua) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Open N e.dst x) (hY : ∀ w, Inv N Ua w (Y w)) (hprem : Q N e.src e.prem (Y e.src))
    (hown : ∀ j ∈ e.own, Q N e.dst j (Y e.dst)) : Q N e.dst e.concl (N.system.update e.dst Y x) := by
  obtain ⟨v, l, hl, hs, hok, rfl⟩ := mem_edgesOf he
  simp only [List.mem_singleton, forall_eq] at hown hprem ⊢
  have hinv := inv_update hstep hr v Y x hx hY
  obtain ⟨st, hst, hup⟩ := update_ok N hstep v Y x (open_nextHop hx)
  rw [hup] at hinv ⊢
  obtain ⟨p, hp⟩ := bgp_of_routerB (hr v)
  obtain ⟨hidx, -⟩ := routerB_parts (hr v)
  obtain ⟨cands, hcands, hsel⟩ := step_cands hst hp
  refine best_of_cand (hr v) hY hst hinv hp hcands hsel ?_
  -- What the sender selects is exported, imported, and resolves.
  have hk : N.routers[l.sender]? = some N.routers[(⟨l.sender, hs⟩ : Fin N.size)] :=
    Array.getElem?_eq_getElem hs
  have hv : N.routers[v.val]? = some N.routers[v] := Array.getElem?_eq_getElem v.isLt
  unfold edgeB at hok
  rw [hk, hv] at hok
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', Array.all_eq_true',
    Option.isSome_iff_exists] at hok
  obtain ⟨-, ⟨⟨pk, hpk⟩, hap⟩, hall⟩ := hok
  obtain ⟨r, hr', hrn, hrc, hkeep⟩ := hprem
  have hblkr : blk r.network = true := by rw [hrn]; exact blk_dst
  have hrU : r ∈ Uof Ua l.sender := (hY ⟨l.sender, hs⟩).1 r (by simp [hr']) hblkr
  have := hall r hrU
  simp only [hblkr, hrc, Bool.and_self, Bool.not_true, Bool.false_or] at this
  split at this
  · rename_i e' hexp
    split at this
    · rename_i z himp
      have hnh : z.nextHop = .ip l.session.remoteIp := by simpa using this
      obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
      rw [states_lt hs] at hxs
      have he' := exports_mem_keep hxs hpk hap hr' hkeep hexp
      rw [← states_lt (Y := Y) hs] at hxs
      have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
        unfold resolvedIn
        rw [hnh, states_self hidx]
        simp [hown l hl]
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e' he' z himp hres
      refine ⟨y, hy, ?_⟩
      have := congrArg Prod.fst hyk
      simp only [sourceKey] at this
      rw [this, (importRoute_network himp).1, (exportRoute_network hexp).1, hrn]
    · cases this
  · cases this

/-- A base route of distance and metric 0 is always in the main RIB. -/
theorem mem_main_of_zero {r : Router} {X : Nat → RouterState} {x : Input} {st : RouterState}
    (hst : r.step N.routers X x = .ok st) {b : Route} (hb : b ∈ r.base) (ha : b.admin = 0)
    (hm : b.metric = 0) (hnr : b.nonRouting = false) : b ∈ st.main := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  rw [hmain]
  refine mem_mainRib_of_best (by simp [hb]) hnr fun y _ _ _ => ?_
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- **CB-roots.** -/
theorem root_vc (hstep : N.stepCheck = true) (hr : ∀ i, routerB N Ua i = true) {e0 : Fin N.size}
    (horig : origB N.routers[e0] = true)
    (rt : Root N.size Nat) (hrt : rt ∈ rootsOf N e0) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Open N rt.router x) (hY : ∀ w, Inv N Ua w (Y w))
    (hown : ∀ j ∈ rt.own, Q N rt.router j (Y rt.router)) :
    Q N rt.router rt.concl (N.system.update rt.router Y x) := by
  have hinv := inv_update hstep hr rt.router Y x hx hY
  obtain ⟨st, hst, hup⟩ := update_ok N hstep rt.router Y x (open_nextHop hx)
  rw [hup] at hinv ⊢
  simp only [rootsOf, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false] at hrt
  rcases hrt with ⟨v, rfl⟩ | rfl | rfl
  · -- Next hops resolve: the connected subnets stay in the main RIB.
    obtain ⟨-, -, -, hconn, -⟩ := routerB_parts (hr v)
    intro l hl
    unfold connB at hconn
    have := Array.all_eq_true'.mp hconn l hl
    obtain ⟨b, hb, hbok⟩ := Array.any_eq_true'.mp this
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hbok
    obtain ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, hnet⟩ := hbok
    have hbm := mem_main_of_zero hst hb ha hm hnr
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
    rw [hmain] at hbm ⊢
    exact resolvable_mainRib hbm hnf b.network.len.isLt hnet
  · -- edge0_0's connected route for the destination.
    unfold origB at horig
    obtain ⟨p, hp⟩ := bgp_of_routerB (hr e0)
    rw [hp] at horig
    simp only [Bool.and_eq_true] at horig
    obtain ⟨c, hc, hcok⟩ := Array.any_eq_true'.mp horig.1
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcok
    obtain ⟨⟨⟨hcb, ha⟩, hm⟩, hnr⟩ := hcok
    exact ⟨c, mem_main_of_zero hst hc ha hm hnr, hc, by simpa [blk] using hcb⟩
  · -- edge0_0 originates the destination from it.
    simp only [List.mem_singleton, forall_eq] at hown
    obtain ⟨c, hcm, hcb, hcn⟩ := hown
    obtain ⟨p, hp⟩ := bgp_of_routerB (hr e0)
    obtain ⟨hidx, -⟩ := routerB_parts (hr e0)
    obtain ⟨cands, hcands, hsel⟩ := step_cands hst hp
    refine best_of_cand (hr e0) hY hst hinv hp hcands hsel ?_
    unfold origB at horig
    rw [hp] at horig
    simp only [Bool.and_eq_true] at horig
    have := Array.all_eq_true'.mp horig.2 c hcb
    have hblkc : blk c.network = true := by rw [hcn]; exact blk_dst
    simp only [hblkc, Bool.not_true, Bool.false_or, List.any_eq_true] at this
    obtain ⟨⟨name, mech⟩, hpm, hred⟩ := this
    split at hred
    · rename_i pol hpol
      split at hred
      · rename_i y hy
        rw [← states_self (Y := Y) hidx] at hcm
        obtain ⟨z, hz, hzn⟩ := bgpCandidates_originated hcands hpm hpol hcm hy
        exact ⟨z, hz, by rw [hzn]; simpa [blk] using hred⟩
      · cases hred
    · cases hred

theorem allChecks_parts {e0 : Fin N.size} {K : Nat} (h : allChecks N Ua e0 K = true) :
    N.stepCheck = true ∧ (∀ i, routerB N Ua i = true) ∧ origB N.routers[e0] = true ∧
      ∀ v : Fin N.size, (v, 2) ∈ closure (rootsOf N e0) (edgesOf N Ua) K := by
  simp only [allChecks, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

instance (N : Network) : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)

/-- **The CB-graph** of a network that passes the checks. -/
def cbGraph {e0 : Fin N.size} {K : Nat} (h : allChecks N Ua e0 K = true) :
    SystemCBGraph N.system (FatTree.Open N) Nat ({} : RouterState) where
  Inv := Inv N Ua
  Q := Q N
  roots := rootsOf N e0
  edges := edgesOf N Ua
  edge_ne e he := by
    obtain ⟨v, l, _, hs, hok, rfl⟩ := mem_edgesOf he
    unfold edgeB at hok
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
    intro heq
    exact hok.1 (congrArg Fin.val heq)
  inv_empty _ := keepsBlock_empty
  inv_update v Y x hx hY := inv_update (allChecks_parts h).1 (allChecks_parts h).2.1 v Y x hx hY
  root_update rt hrt Y x hx hY hown :=
    root_vc (allChecks_parts h).1 (allChecks_parts h).2.1 (allChecks_parts h).2.2.1 rt hrt Y x hx hY hown
  edge_update e he Y x hx hY hprem hown :=
    edge_vc (allChecks_parts h).1 (allChecks_parts h).2.1 e he Y x hx hY hprem hown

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

/-- **ReachOrigin** for a network that passes the checks, from its CB-graph. -/
theorem reach_of_checks {e0 : Fin N.size} {K : Nat} (h : allChecks N Ua e0 K = true) :
    N.system.EventuallyStable (FatTree.Open N) N.init (FatTree.ReachOrigin.Requirement N) := by
  refine (cbGraph h).eventuallyStable (X := N.init) (fun _ => keepsBlock_empty)
    ((List.finRange N.size).map fun v => (v, 2)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    exact connected_of_mem_closure ((allChecks_parts h).2.2.2 v)
  · intro Y hY hQ i
    have hQi : Q N i 2 (Y i) := hQ (i, 2) (by simp)
    obtain ⟨r, hr, hrn, -⟩ := hQi
    refine ⟨⟨r, hr, hrn⟩, fun r' ⟨hr', hrn'⟩ => ?_⟩
    have hblk : blk r'.network = true := by rw [hrn']; exact blk_dst
    have hU : r' ∈ Uof Ua i.val := (hY i).1 r' (by simp [hr']) hblk
    obtain ⟨-, -, -, -, -, hfo⟩ := routerB_parts ((allChecks_parts h).2.1 i)
    exact fromOrigin_of (hfo r' hU hblk)

end

end FatTreeTrial
