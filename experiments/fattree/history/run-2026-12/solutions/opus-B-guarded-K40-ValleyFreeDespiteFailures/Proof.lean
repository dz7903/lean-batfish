import experiments.fattree.runs.trial.Compute
import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph and its verification conditions

For any network `N` that passes the computed checks (`allChecks`), a CB-graph of `N.system`
(`cbGraph`) whose invariant keeps the routes for the destination among `U` (`KeepsBlock`) and
usable for forwarding (`AllFwd`), and whose predicates are:

* `conn`: the router's main RIB resolves the addresses of its BGP neighbours, and holds its
  base routes for the destination;
* `has`: the router selects a BGP route for the destination that it exports.
-/

namespace FatTree.Guarded.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph LeanBatfish.Reasoning

section
variable (N : Network)

def Inv (i : Fin N.size) (s : RouterState) : Prop := KeepsBlock blk (U i.val) s ∧ AllFwd s

def Q (i : Fin N.size) : Pred → RouterState → Prop
  | .conn, s => (∀ nh ∈ NH N i.val, Bgp.resolvable (Rib.ofRoutes s.main) nh = true) ∧
      ∀ x ∈ Dl N i.val, x ∈ s.main
  | .has, s => ∃ r ∈ s.bgpBest, r.network = FatTree.dst ∧ r.bgp.isSome = true ∧
      (((rtr N i).config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) = true ∨
        (Rib.ofRoutes s.main).isActive r = true)

end

theorem getElem?_fin (N : Network) (i : Fin N.size) : N.routers[i.val]? = some (rtr N i) := by
  simp [rtr]

theorem Dl_eq (N : Network) (i : Fin N.size) : Dl N i.val = (rtr N i).base.filter (blk ·.network) := by
  simp [Dl, rtr]

theorem NH_eq (N : Network) (i : Fin N.size) :
    NH N i.val = (rtr N i).bgpLinks.map (·.session.remoteIp) := by
  simp [NH, rtr]

section
variable {N : Network} {C : Fin N.size × Pred → List Chain} (hall : allChecks N C = true)
include hall

theorem stepCheck_of : N.stepCheck = true := by
  simp only [allChecks, Bool.and_eq_true] at hall; exact hall.1.1.1.1

theorem routerChecks_of (i : Fin N.size) : routerChecks N i = true := by
  simp only [allChecks, Bool.and_eq_true, List.all_eq_true] at hall
  exact hall.1.1.1.2 i (List.mem_finRange i)

theorem e00Checks_of (i : Fin N.size) (hi : i.val = e00) : e00Checks N i = true := by
  simp only [allChecks, Bool.and_eq_true, List.all_eq_true] at hall
  have := hall.1.1.2 i (List.mem_finRange i)
  simpa [hi] using this

theorem tier_of (a : Nat) (ha : a ∈ allAs N) : FatTree.tierOfAs N a = tm a := by
  simp only [allChecks, Bool.and_eq_true, List.all_eq_true] at hall
  simpa using hall.1.2 a ha

theorem chains_of : ∀ f ∈ targets N, chainsOk (rootsL N) (edgesL N) 19 f.1 f.2 (C f) = true := by
  simp only [allChecks, chainsAll, Bool.and_eq_true, List.all_eq_true] at hall
  exact hall.2

/-- The facts `routerChecks` gives about router `i`. -/
theorem rc (i : Fin N.size) :
    (rtr N i).index = i.val ∧
    N.blockRouterCheck blk U menu (rtr N i) = true ∧
    fwdRouterB (rtr N i) = true ∧
    (∀ l ∈ (rtr N i).bgpLinks, l.sender ≠ i.val ∧ l.session.reverse.additionalPaths = false ∧
      ∀ g ∈ l.session.reverse.localEnd.peer.generatedRoutes, outsideB blk g.network = true) ∧
    (∀ nh ∈ NH N i.val, coveredB (rtr N i) nh = true) ∧
    (∃ p, (rtr N i).bgp = some p ∧ (Bgp.ribSettings p).multipath = false) ∧
    ((Dl N i.val).isEmpty = true ∨ ((Dl N i.val).size = 1 ∧ (∀ x ∈ Dl N i.val, x.nonRouting = false) ∧
      ∀ w ∈ U i.val, blk w.network = true → w.nonRouting = false → w ∈ Dl N i.val)) ∧
    ((Dl N i.val).isEmpty = true → ∀ w ∈ U i.val, blk w.network = true →
      w.nonRouting = false ∧ w.bgp.isSome = true) ∧
    (∀ w ∈ U i.val, blk w.network = true → vfB N i w = true) := by
  have h := routerChecks_of hall i
  simp only [routerChecks, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', bne_iff_ne, ne_eq,
    Bool.not_eq_true', Bool.or_eq_true, Bool.not_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hidx, hblock⟩, hfwd⟩, hlinks⟩, hnh⟩, hmp⟩, hD⟩, hD2⟩, hvf⟩ := h
  refine ⟨hidx, hblock, hfwd, ?_, hnh, ?_, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨⟨h1, h2⟩, h3⟩ := hlinks l hl
    refine ⟨h1, h2, fun g hg => ?_⟩
    simpa [outsideB] using h3 g hg
  · revert hmp
    cases (rtr N i).bgp with
    | none => simp
    | some p => intro h; exact ⟨p, rfl, by simpa using h⟩
  · rcases hD with hD | ⟨⟨hs, hnr⟩, hw⟩
    · exact Or.inl hD
    · refine Or.inr ⟨hs, hnr, fun w hw' hb hnr' => ?_⟩
      rcases hw w hw' with (h | h) | h
      · simp [hb] at h
      · simp [hnr'] at h
      · simpa using h
  · intro hE w hw hb
    rcases hD2 with h | h
    · simp [hE] at h
    · rcases h w hw with h | h
      · simp [hb] at h
      · simpa using h
  · intro w hw hb
    rcases hvf w hw with h | h
    · simp [hb] at h
    · exact h

end

section
variable {N : Network}

theorem states_inv {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) ∧ AllFwd (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact ⟨keepsBlock_empty, by simp [AllFwd, Every, RouterState.routes]⟩

theorem states_self (Y : Fin N.size → RouterState) (i : Fin N.size) (hidx : (rtr N i).index = i.val) :
    N.states Y (rtr N i).index = Y i := by
  rw [hidx]; simp [Network.states]

theorem inv_empty (v : Fin N.size) : Inv N v {} :=
  ⟨keepsBlock_empty, by simp [AllFwd, Every, RouterState.routes]⟩

variable {C : Fin N.size × Pred → List Chain} (hall : allChecks N C = true)
include hall

theorem upd (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : Quiet N i x) :
    ∃ st, (rtr N i).step N.routers (N.states Y) x = .ok st ∧ N.system.update i Y x = st := by
  have hx' : x = #[] := hx
  subst hx'
  exact update_ok N (stepCheck_of hall) i Y #[] (by simp)

theorem inv_step (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : Quiet N i x)
    (hY : ∀ w, Inv N w (Y w)) {st : RouterState}
    (hst : (rtr N i).step N.routers (N.states Y) x = .ok st) : Inv N i st := by
  have hx' : x = #[] := hx
  subst hx'
  obtain ⟨hidx, hblock, hfwd, -⟩ := rc hall i
  have hk := step_block (menu := menu) hst hblock (states_inv hY _).1 (by simp)
    (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
  rw [hidx] at hk
  exact ⟨hk, step_fwd hst hfwd (fun k => (states_inv hY k).2) (by simp)⟩

theorem inv_update (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : Quiet N v x)
    (hY : ∀ w, Inv N w (Y w)) : Inv N v (N.system.update v Y x) := by
  obtain ⟨st, hst, h⟩ := upd hall v Y x hx
  rw [h]; exact inv_step hall v Y x hx hY hst

/-- The routes in the block offered to the main RIB. -/
theorem main_split (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : Quiet N i x)
    (hY : ∀ w, Inv N w (Y w)) {st : RouterState}
    (hst : (rtr N i).step N.routers (N.states Y) x = .ok st) :
    ∃ others, Every (fun y => ¬ InBlock blk y) others ∧
      st.main = mainRib ((rtr N i).base ++ others ++ (match (rtr N i).bgp with
        | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest
        | none => #[]).filter (!·.nonRouting)) := by
  obtain ⟨hidx, hblock, -⟩ := rc hall i
  exact step_main_split (menu := menu) hst hblock (states_inv hY _).1
    (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)

theorem root_conn (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : Quiet N i x)
    (hY : ∀ w, Inv N w (Y w)) : Q N i .conn (N.system.update i Y x) := by
  obtain ⟨st, hst, h⟩ := upd hall i Y x hx
  rw [h]
  have hinv := inv_step hall i Y x hx hY hst
  obtain ⟨others, hothers, hmain⟩ := main_split hall i Y x hx hY hst
  obtain ⟨-, -, -, -, hcov, -, hD, -⟩ := rc hall i
  refine ⟨fun nh hnh => ?_, fun d hd => ?_⟩
  · have hc := hcov nh hnh
    simp only [coveredB, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true',
      List.any_eq_true] at hc
    obtain ⟨c, hc, hcnr, len, -, hlen⟩ := hc
    split at hlen
    · rename_i hl
      simp only [beq_iff_eq] at hlen
      obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := c.network)
        (rs := (rtr N i).base ++ others ++ (match (rtr N i).bgp with
          | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest
          | none => #[]).filter (!·.nonRouting))
        ⟨c, by simp [hc], rfl, hcnr⟩
      have hf : y.nonForwarding = false := (AllFwd.tables hinv.2).1 y (hmain ▸ hy)
      rw [hmain]
      exact resolvable_mainRib hy hf hl (hyn.trans hlen)
    · cases hlen
  · rw [hmain]
    rw [Dl_eq] at hd hD
    obtain ⟨hdb, hdblk⟩ := Array.mem_filter.mp hd
    rcases hD with hE | ⟨hs, hnr, hw⟩
    · simp only [Array.isEmpty_iff] at hE
      rw [hE] at hd; simp at hd
    have hnrd : d.nonRouting = false := hnr d hd
    -- The only base route in the block.
    have honly : ∀ y ∈ (rtr N i).base.filter (blk ·.network), y = d := by
      intro y hy
      have h1 := Array.mem_iff_getElem.mp hy
      have h2 := Array.mem_iff_getElem.mp hd
      obtain ⟨j, hj, rfl⟩ := h1
      obtain ⟨k, hk, hk'⟩ := h2
      have : j = 0 := by omega
      have : k = 0 := by omega
      subst_vars; rfl
    apply mem_mainRib_of_only (by simp [hdb]) hnrd
    intro y hy hyn hynr
    have hyblk : blk y.network = true := by rw [hyn]; exact hdblk
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact honly y (Array.mem_filter.mpr ⟨hy, hyblk⟩)
    · exact absurd hyblk (hothers y hy)
    · have hy := (Array.mem_filter.mp hy).1
      split at hy
      · have hfit : y ∈ U i.val := by
          rcases mem_exposed hy with hy | hy
          · exact (Every.ofKeeps hinv.1).2.1 y hy hyblk
          · exact (Every.ofKeeps hinv.1).2.2.1 y hy hyblk
        exact honly y (hw y hfit hyblk hynr)
      · simp at hy

end

section
variable {N : Network} {C : Fin N.size × Pred → List Chain} (hall : allChecks N C = true)
include hall

theorem aggs_outside (i : Fin N.size) {p : BgpProcess} (hp : (rtr N i).bgp = some p) :
    ∀ a ∈ p.aggregates, ¬ blk a.network = true := by
  obtain ⟨-, hblock, -⟩ := rc hall i
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at hblock
  have h := hblock.2
  simp only [bgpBlockB, hp, Bool.and_eq_true, Array.all_eq_true'] at h
  intro a ha
  exact outside_of_outsideB (h.1.1.2.1 a ha)

/-- The facts `e00Checks` gives. -/
theorem ec (i : Fin N.size) (hi : i.val = e00) :
    (rtr N i).config.exportBgpFromBgpRib = true ∧ (rtr N i).announcements = #[] ∧
    (∀ p, (rtr N i).bgp = some p → ∀ d ∈ Dl N i.val, ∃ q ∈ bgpOrigination (rtr N i).config p,
      ∃ pol, q.1.bind (rtr N i).config.routingPolicies.find? = some pol ∧
        ∃ y, Bgp.redistribute (rtr N i).config p pol q.2 d = .ok (some y)) ∧
    (Dl N i.val).size = 1 ∧
    (∀ l ∈ (rtr N i).bgpLinks, ∃ k, N.routers[l.sender]? = some k ∧
      inU blk (U l.sender) (sendFitsB blk #[] k l.session.reverse (rtr N i).config l.session) = true) ∧
    (∀ w ∈ U i.val, blk w.network = true → w.nonRouting = true →
      w.bgp.isSome = true ∧ (w.bgp.map (·.receivedFrom)) = some .self) := by
  have h := e00Checks_of hall i hi
  simp only [e00Checks, Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hexp, hann⟩, hred⟩, hsize⟩, hlinks⟩, hU⟩ := h
  refine ⟨hexp, hann, ?_, hsize, ?_, ?_⟩
  · intro p hp d hd
    rw [hp] at hred
    simp only [Array.all_eq_true', List.any_eq_true] at hred
    obtain ⟨q, hq, hq'⟩ := hred d hd
    split at hq'
    · rename_i pol hpol
      split at hq'
      · rename_i y hy
        exact ⟨q, hq, pol, hpol, y, hy⟩
      · cases hq'
    · cases hq'
  · intro l hl
    simp only [Array.all_eq_true'] at hlinks
    have := hlinks l hl
    split at this
    · exact ⟨_, ‹_›, this⟩
    · cases this
  · intro w hw hb hnr
    simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
      beq_iff_eq] at hU
    rcases hU w hw with (h | h) | h
    · simp [hb] at h
    · simp [hnr] at h
    · exact h

/-- At edge0_0, every candidate for the destination is redistributed, hence non-routing. -/
theorem e00_cands (i : Fin N.size) (hi : i.val = e00) (Y : Fin N.size → RouterState)
    (hY : ∀ w, Inv N w (Y w)) {p : BgpProcess} (hp : (rtr N i).bgp = some p)
    {old : RouterState} {oldMain : Rib} {cands : Array Route}
    (hc : (rtr N i).bgpCandidates N.routers p (N.states Y) old oldMain #[] = .ok cands)
    {b : Route} (hb : b ∈ cands) (hbn : blk b.network = true) : b.nonRouting = true := by
  obtain ⟨-, hann, -, -, hlinks, -⟩ := ec hall i hi
  obtain ⟨-, -, -, hl, -⟩ := rc hall i
  rcases bgpCandidates_from hc hb with ⟨pol, mech, x, -, h⟩ | ⟨a, ha, -⟩ | ⟨l, hlm, k, hk, xs, hxs, x, hx, himp⟩ |
      ⟨a, ha, -⟩ | ⟨ys, hys, hy⟩
  · exact redistribute_nonRouting h
  · rw [hann] at ha; simp at ha
  · obtain ⟨k', hk', hU⟩ := hlinks l hlm
    rw [hk] at hk'; cases hk'
    obtain ⟨-, hadd, hgen⟩ := hl l hlm
    have := received_fits hxs (states_inv hY l.sender).1 hadd hgen hU hx himp hbn
    simp at this
  · simp at ha
  · obtain ⟨a, ha, hnet⟩ := aggregateRoutes_network hys b hy
    exact absurd (hnet ▸ hbn) (aggs_outside hall i hp a ha)

end

section
variable {N : Network} {C : Fin N.size × Pred → List Chain} (hall : allChecks N C = true)
include hall

/-- The BGP part of an update. -/
theorem bgp_part (i : Fin N.size) (Y : Fin N.size → RouterState) {x : Input} {st : RouterState}
    (hst : (rtr N i).step N.routers (N.states Y) x = .ok st) {p : BgpProcess}
    (hp : (rtr N i).bgp = some p) (hidx : (rtr N i).index = i.val) :
    ∃ cands, (rtr N i).bgpCandidates N.routers p (N.states Y) (Y i) (Rib.ofRoutes (Y i).main) x
        = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).2 := by
  obtain ⟨_, _, _, _, _, _, hbgp, -⟩ := step_parts hst
  rw [states_self Y i hidx] at hbgp
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨cands, hc, congrArg Prod.snd heq⟩

theorem root_has (i : Fin N.size) (hi : i.val = e00) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Quiet N i x) (hY : ∀ w, Inv N w (Y w)) (hown : Q N i .conn (Y i)) :
    Q N i .has (N.system.update i Y x) := by
  obtain ⟨st, hst, h⟩ := upd hall i Y x hx
  rw [h]
  have hinv := inv_step hall i Y x hx hY hst
  have hx' : x = #[] := hx
  subst hx'
  obtain ⟨hidx, -, -, -, -, ⟨p, hp, -⟩, -⟩ := rc hall i
  obtain ⟨hexp, -, hred, hsize, -, hU⟩ := ec hall i hi
  obtain ⟨cands, hc, hbest⟩ := bgp_part hall i Y hst hp hidx
  -- The base route for the destination, and its redistribution.
  have hd : (Dl N i.val)[0] ∈ Dl N i.val := Array.getElem_mem (by omega)
  generalize (Dl N i.val)[0] = d at hd
  have hdmain : d ∈ (Y i).main := hown.2 d hd
  have hdblk : blk d.network = true := by rw [Dl_eq] at hd; exact (Array.mem_filter.mp hd).2
  obtain ⟨⟨name, mech⟩, hq, pol, hpol, y, hy⟩ := hred p hp d hd
  -- A candidate for the destination.
  have hcand : ∃ c ∈ cands, c.network = FatTree.dst := by
    have hc' := hc
    unfold Router.bgpCandidates at hc'
    obtain ⟨originated, horig, hc'⟩ := bind_ok hc'
    obtain ⟨_, _, hc'⟩ := bind_ok hc'
    obtain ⟨_, _, hc'⟩ := bind_ok hc'
    obtain ⟨_, _, hc'⟩ := bind_ok hc'
    obtain ⟨_, _, hc'⟩ := bind_ok hc'
    simp only [pure, Except.pure, Except.ok.injEq] at hc'
    subst hc'
    have hyo : y ∈ originated := by
      have hq' : (name, mech) ∈ (if (rtr N i).config.exportBgpFromBgpRib then
          [(p.redistributionPolicy, OriginMechanism.redistribute),
            (p.independentNetworkPolicy, OriginMechanism.network)]
          else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hq
      obtain ⟨zs, hzs⟩ := collect_each horig hq'
      refine collect_mem horig hq' hzs ?_
      simp only [] at hzs
      simp only [hpol] at hzs
      exact collect_mem hzs (x := d) (zs := #[y]) (Array.mem_toList_iff.mpr hdmain)
        (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
    obtain ⟨c', hc', hcn⟩ := localBest_cover p hyo
    obtain ⟨c'', hc'', hkey⟩ := evictSameSource_source
      (Array.mem_append_left _ (Array.mem_append_left _ hc'))
    refine ⟨c'', hc'', ?_⟩
    have := congrArg Prod.fst hkey
    simp only [sourceKey] at this
    rw [this, hcn, redistribute_network hy]
    simpa [blk] using hdblk
  obtain ⟨c, hc1, hc2⟩ := hcand
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hc1
  rw [← hbest] at hb
  have hbblk : blk b.network = true := by rw [hbn, hc2]; simp [blk]
  have hbc : b ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hb))
  have hbnr := e00_cands hall i hi Y hY hp hc hbc hbblk
  have hbU : b ∈ U i.val := (Every.ofKeeps hinv.1).2.2.1 b hb hbblk
  obtain ⟨hbs, hrf⟩ := hU b hbU hbblk hbnr
  exact ⟨b, hb, hbn.trans hc2, hbs, Or.inl (by simp [hexp, hrf])⟩

end

theorem mem_edgesL {N : Network} {e : Edge N.size Pred} (he : e ∈ edgesL N) :
    ∃ l ∈ (rtr N e.dst).bgpLinks, l.sender = e.src.val ∧ linkOk N e.dst.val l = true ∧
      e.prem = .has ∧ e.concl = .has ∧ e.own = [.conn] := by
  simp only [edgesL, List.mem_flatMap, List.mem_filterMap, List.mem_filter] at he
  obtain ⟨j, -, l, ⟨hl, hok⟩, hmk⟩ := he
  unfold mkEdge at hmk
  split at hmk
  · simp only [Option.some.injEq] at hmk
    subst hmk
    exact ⟨l, Array.mem_toList_iff.mp hl, rfl, hok, rfl, rfl, rfl⟩
  · cases hmk

section
variable {N : Network} {C : Fin N.size × Pred → List Chain} (hall : allChecks N C = true)
include hall

theorem edge_has {e : Edge N.size Pred} (he : e ∈ edgesL N) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Quiet N e.dst x) (hY : ∀ w, Inv N w (Y w))
    (hprem : Q N e.src e.prem (Y e.src)) (hown : ∀ j ∈ e.own, Q N e.dst j (Y e.dst)) :
    Q N e.dst e.concl (N.system.update e.dst Y x) := by
  obtain ⟨l, hl, hls, hok, hprem', hconcl, hown'⟩ := mem_edgesL he
  rw [hprem'] at hprem
  rw [hconcl]
  have hconn : Q N e.dst .conn (Y e.dst) := hown .conn (by simp [hown'])
  generalize e.dst = i at hl hok hx hconn ⊢
  generalize e.src = src at hls hprem
  obtain ⟨st, hst, h⟩ := upd hall i Y x hx
  rw [h]
  have hinv := inv_step hall i Y x hx hY hst
  obtain ⟨others, hothers, hmain⟩ := main_split hall i Y x hx hY hst
  obtain ⟨hidx, -, -, hlinks, -, ⟨p, hp, hmp⟩, -, hD2, -⟩ := rc hall i
  obtain ⟨-, -, -, -, -, ⟨p', hp', -⟩, -⟩ := rc hall src
  -- What the link check says.
  have hks : N.routers[l.sender]? = some (rtr N src) := by rw [hls]; exact getElem?_fin N src
  simp only [linkOk, hks, getElem?_fin, Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true',
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hok
  obtain ⟨⟨hDl, -⟩, hsend⟩ := hok
  -- The source's route, and what it sends.
  obtain ⟨r0, hr0, hr0n, hr0s, hkeep⟩ := hprem
  have hr0blk : blk r0.network = true := by rw [hr0n]; simp [blk]
  have hr0U : r0 ∈ U src.val := (Every.ofKeeps (hY src).1).2.2.1 r0 hr0 hr0blk
  have hso : sendOk (rtr N src) l.session.reverse (rtr N i).config l.session (NH N i.val) r0 = true := by
    rcases hsend r0 (hls ▸ hr0U) with (h | h) | h
    · simp [hr0blk] at h
    · simp [hr0s] at h
    · exact h
  unfold sendOk at hso
  split at hso
  case h_2 => cases hso
  rename_i e' he'
  split at hso
  case h_2 => cases hso
  rename_i z hz
  split at hso
  case h_2 => cases hso
  rename_i nh hznh
  simp only [Array.contains_iff_mem] at hso
  obtain ⟨cands, hc, hbest⟩ := bgp_part hall i Y hst hp hidx
  obtain ⟨xs, hxs0⟩ := bgpCandidates_exports hc hl hks
  have hxs := hxs0
  have hsrc : N.states Y l.sender = Y src := by rw [hls]; simp [Network.states]
  rw [hsrc] at hxs
  have he'mem : e' ∈ xs := exports_mem' hxs hp' (hlinks l hl).2.1 hr0 hkeep he'
  have hres : resolvedIn (Rib.ofRoutes (Y i).main) z = true := by
    unfold resolvedIn; rw [hznh]; simp [hconn.1 nh hso]
  obtain ⟨y, hy, hykey⟩ := (bgpCandidates_mem hc).2 l hl (rtr N src) hks xs hxs0 e' he'mem z hz hres
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hykey
    simp only [sourceKey] at this
    rw [this, (importRoute_network hz).1, (exportRoute_network he').1, hr0n]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy
  rw [← hbest] at hb
  have hbblk : blk b.network = true := by rw [hbn, hyn]; simp [blk]
  have hbU : b ∈ U i.val := (Every.ofKeeps hinv.1).2.2.1 b hb hbblk
  have hDe : (Dl N i.val).isEmpty = true := by simp [hDl]
  obtain ⟨hbnr, -⟩ := hD2 hDe b hbU hbblk
  simp only [hp, exposed_noMP hmp] at hmain
  obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty (p := FatTree.dst)
    (rs := (rtr N i).base ++ others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, by simp [hb, hbnr], hbn.trans hyn, hbnr⟩
  have hy'blk : blk y'.network = true := by rw [hy'n]; simp [blk]
  have hy'rs := mem_mainRib hy'
  simp only [Array.mem_append] at hy'rs
  have hy'best : y' ∈ st.bgpBest := by
    rcases hy'rs with (h | h) | h
    · have : y' ∈ Dl N i.val := by rw [Dl_eq]; exact Array.mem_filter.mpr ⟨h, hy'blk⟩
      rw [hDl] at this; simp at this
    · exact absurd hy'blk (hothers y' h)
    · exact (Array.mem_filter.mp h).1
  have hy'U : y' ∈ U i.val := (Every.ofKeeps hinv.1).2.2.1 y' hy'best hy'blk
  obtain ⟨-, hy's⟩ := hD2 hDe y' hy'U hy'blk
  refine ⟨y', hy'best, hy'n, hy's, Or.inr ?_⟩
  rw [hmain]
  exact isActive_mainRib hy'

end

/-! ## Valley-freeness -/

theorem ptw_congr (N : Network) {t t' : Nat → Option Nat} (i : Fin N.size) (r : Route)
    (h : ∀ a ∈ pathAses r, t a = t' a) : pathTiersWith N t i r = pathTiersWith N t' i r := by
  unfold pathTiersWith
  have : ∀ L : List AsSet, (∀ s ∈ L, s ∈ r.asPath.toList) →
      L.mapM (asTier t) = L.mapM (asTier t') := by
    intro L hL
    induction L with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.mapM_cons]
      have hs : asTier t s = asTier t' s := by
        unfold asTier
        split
        · rename_i a ha _
          apply h
          simp only [pathAses, List.mem_flatMap]
          exact ⟨s, hL s (by simp), by simp [ha]⟩
        · rfl
      rw [hs, ih (fun s' hs' => hL s' (by simp [hs']))]
  rw [this _ (fun s hs => List.mem_reverse.mp hs)]

section
variable {N : Network} {C : Fin N.size × Pred → List Chain} (hall : allChecks N C = true)
include hall

theorem valleyFree_of (i : Fin N.size) {r : Route} (hr : r ∈ U i.val) (hb : blk r.network = true) :
    FatTree.ValleyFree N i r := by
  obtain ⟨-, -, -, -, -, -, -, -, hvf⟩ := rc hall i
  have h := hvf r hr hb
  have heq : pathTiersWith N tm i r = FatTree.pathTiers N i r := by
    show pathTiersWith N tm i r = pathTiersWith N (FatTree.tierOfAs N) i r
    apply ptw_congr
    intro a ha
    refine (tier_of hall a ?_).symm
    simp only [allAs, Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem]
    simp only [allAsRaw, List.mem_flatMap]
    exact ⟨i, List.mem_finRange i, r, Array.mem_toList_iff.mpr hr, ha⟩
  unfold vfB at h
  rw [heq] at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upThenDown_of h⟩
  · cases h

/-! ## The CB-graph -/

def cbGraph : SystemCBGraph N.system (Quiet N) Pred ({} : RouterState) where
  Inv := Inv N
  Q := Q N
  roots := rootsL N
  edges := edgesL N
  edge_ne e he := by
    obtain ⟨l, hl, hls, -⟩ := mem_edgesL he
    obtain ⟨-, -, -, hlinks, -⟩ := rc hall e.dst
    intro h
    exact (hlinks l hl).1 (by rw [hls, h])
  inv_empty := inv_empty
  inv_update v Y x hx hY := inv_update hall v Y x hx hY
  root_update r hr Y x hx hY hown := by
    simp only [rootsL, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq] at hr
    rcases hr with ⟨i, -, rfl⟩ | ⟨i, ⟨-, hi⟩, rfl⟩
    · exact root_conn hall i Y x hx hY
    · exact root_has hall i hi Y x hx hY (hown .conn (by simp))
  edge_update e he Y x hx hY hprem hown := edge_has hall he Y x hx hY hprem hown

theorem requirement (Y : Fin N.size → RouterState) (hY : ∀ v, Inv N v (Y v))
    (hQ : ∀ f ∈ targets N, Q N f.1 f.2 (Y f.1)) : ValleyFreeDespiteFailures.Requirement N Y := by
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · have hm : (i, Pred.has) ∈ targets N := by
      simp only [targets, List.mem_map, List.mem_filter, beq_iff_eq]
      exact ⟨i, ⟨List.mem_finRange i, hi⟩, rfl⟩
    obtain ⟨r, hr, hrn, -⟩ := hQ _ hm
    exact ⟨r, hr, hrn⟩
  · have hb : blk r.network = true := by rw [hr.2]; simp [blk]
    exact valleyFree_of hall i ((Every.ofKeeps (hY i).1).2.2.1 r hr.1 hb) hb

/-- **The property, for a network that passes the checks.** -/
theorem stable (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2)
    (hk : F.length ≤ 19) :
    N.system.EventuallyStableExcept (FatTree.bothWays N F) (Quiet N) N.init
      (ValleyFreeDespiteFailures.Requirement N) := by
  refine (cbGraph hall).eventuallyStable_chains (fun v => inv_empty v) (targets N) 19 C
    (chains_of hall) _ (requirement hall) (FatTree.bothWays N F) F hk ?_
  intro x hx
  simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
  obtain ⟨l, hl, hls⟩ := hF _ hij
  obtain ⟨-, -, -, hlinks, -⟩ := rc hall i
  have hne : i ≠ j := fun h => (hlinks l hl).1 (by rw [hls, h])
  rcases hx with rfl | rfl
  · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
  · exact ⟨Ne.symm hne, (i, j), hij, by simp [sameLink]⟩

end

end FatTree.Guarded.K40.Trial
