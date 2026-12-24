import experiments.fattree.runs.trial.Select

/-! One update that makes progress: next hops resolve, and a router whose parent selected a
shortest route learns one. -/

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning
attribute [local irreducible] FatTree.Plain.K20.network
set_option linter.unusedSimpArgs false

theorem mem_mainRib_zero {rs : Array Route} {r : Route} (hr : r ∈ rs) (hnr : r.nonRouting = false)
    (ha : r.admin = 0) (hm : r.metric = 0) : r ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hr, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true']
  intro y _
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

def MainOk (i : Nat) (x : RouterState) : Prop :=
  (∀ l ∈ (rt i).bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  (i = e0 → ∃ c ∈ x.main, c.network = FatTree.dst ∧ c.protocol = .connected ∧ c.isBgpRoute = false)

/-- After a successful update, the main RIB has the router's connected routes. -/
theorem step_mainOk {i : Nat} (hi : i < 500) {X : Nat → RouterState} {st : RouterState}
    (h : (rt i).step network.routers X #[] = .ok st) : MainOk i st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨b, hb, hnr, hnf, ha, hm, hnet⟩ := (linkFacts hi hl).base
    have hmem : b ∈ st.main := by
      rw [hmain]
      exact mem_mainRib_zero (by simp [hb]) hnr ha hm
    rw [hmain] at hmem ⊢
    exact resolvable_mainRib hmem hnf (by decide) hnet
  · intro he
    subst he
    obtain ⟨b, hb, hnr, ha, hm, hnet, hpr, hbgp⟩ := e0_base
    refine ⟨b, ?_, hnet, hpr, hbgp⟩
    rw [hmain]
    exact mem_mainRib_zero (by simp [hb]) hnr ha hm

theorem length_cons (a : Nat) (p : AsPath) :
    AsPath.length (#[AsSet.single a] ++ p) = AsPath.length p + 1 := by
  simp [AsPath.length, AsSet.single, Array.filter_append]
  omega

/-- A candidate of the shortest length, learned from a parent whose best routes are shortest. -/
theorem cand_short {i : Nat} (hi : i < 500) (hne : i ≠ e0) {p : BgpProcess} (hp : (rt i).bgp = some p)
    {X : Nat → RouterState} (hX : ∀ k, Inv k (X k)) {old : RouterState} {oldMain : Rib}
    {cands : Array Route}
    (h : (rt i).bgpCandidates network.routers p X old oldMain #[] = .ok cands)
    (hres : ∀ l ∈ (rt i).bgpLinks, Bgp.resolvable oldMain l.session.remoteIp = true)
    {l : BgpLink} (hl : l ∈ (rt i).bgpLinks) (hpar : D l.sender + 1 = D i)
    (hbest : BestArr l.sender (X l.sender).bgpBest) :
    ∃ s ∈ cands, s.network = FatTree.dst ∧ s.asPath.length = D i := by
  have lf := linkFacts hi hl
  obtain ⟨⟨x, hx, hxd⟩, hall⟩ := hbest
  obtain ⟨hxl, a, hxa, hxc⟩ := hall x hx hxd
  have hw := hX _ x hx hxd
  obtain ⟨y, z, hy, hz⟩ := learned_exists hi hl hxa hxc (not_contains hi hl hpar hw hxl)
  have hL := learned_of hi hl hy hz
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports h hl (routers_get? lf.sender)
  obtain ⟨pk, hpk⟩ : ∃ pk, (rt l.sender).bgp = some pk := Option.isSome_iff_exists.mp lf.kbgp
  have hyx := exports_mem' hxs hpk lf.addp hx lf.inact hy
  have hzres : resolvedIn oldMain z = true := by
    unfold resolvedIn; rw [hL.nextHop]; simp [hres l hl]
  obtain ⟨y', hy', hkey⟩ := (bgpCandidates_mem h).2 l hl _ (routers_get? lf.sender) xs hxs y hyx z hz hzres
  obtain ⟨bz, hbz, _, _, _, hrf, _, _, _, hpid⟩ := hL.bgp
  have hy'd : y'.network = FatTree.dst := by
    have := congrArg Prod.fst hkey; simp only [sourceKey] at this; rw [this, hL.network, hxd]
  obtain ⟨l', hl', x', hx', hx'd, hL'⟩ := cand_learned hi hne hp h hy' hy'd
  obtain ⟨b', hb', _, _, _, hrf', hpath', _⟩ := hL'.bgp
  have hsend : l'.sender = l.sender := by
    have := congrArg (fun k => k.2.1) hkey
    simp only [sourceKey, hb', hbz, Option.map_some, hrf, hrf', Option.some.injEq, ReceivedFrom.ip.injEq] at this
    exact (linkFacts hi hl).uniq l' hl' this
  rw [hsend] at hx' hpath'
  have hx'l := ((hall x' hx' hx'd).1)
  refine ⟨y', hy', hy'd, ?_⟩
  rw [asPath_of_bgp hb', hpath', length_cons, hx'l, hpar]

theorem localBest_step {p : BgpProcess} {acc : Array Route} {a : Route} {n : Prefix}
    (h : a.network = n ∨ ∃ z ∈ acc, z.network = n) :
    ∃ z ∈ (let mech := (a.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == a.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push a
      | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc), z.network = n := by
  simp only []
  split
  · rcases h with h | ⟨z, hz, hzn⟩
    · exact ⟨a, Array.mem_push_self, h⟩
    · exact ⟨z, Array.mem_push_of_mem _ hz, hzn⟩
  · rename_i i hfi
    obtain ⟨hi, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hfi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    have hget : acc[i]! = acc[i] := getElem!_pos acc i hi
    split
    · rcases h with h | ⟨z, hz, hzn⟩
      · exact ⟨a, by rw [Array.set!_eq_setIfInBounds]; exact Array.mem_setIfInBounds hi, h⟩
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
        refine ⟨(acc.setIfInBounds i a)[j]'(by simp [hj]), by rw [Array.set!_eq_setIfInBounds]; exact Array.getElem_mem _, ?_⟩
        rw [Array.getElem_setIfInBounds hj]
        split
        · rename_i hij; subst hij; rw [← hzn, ← hpi.1]
        · exact hzn
    · rcases h with h | ⟨z, hz, hzn⟩
      · exact ⟨acc[i], Array.getElem_mem hi, by rw [hpi.1, h]⟩
      · exact ⟨z, hz, hzn⟩

theorem localBest_net {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx
  suffices ∀ (acc : Array Route), (x ∈ l ∨ ∃ z ∈ acc, z.network = x.network) →
      ∃ z ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        z.network = x.network from this _ (Or.inl hx)
  clear hx
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (localBest_step (Or.inl rfl))
      · exact Or.inl h
    · exact Or.inr (localBest_step (Or.inr h))

/-- `e0` has a candidate for the destination once its main RIB has its connected route. -/
theorem cand_e0 {p : BgpProcess} (hp : (rt e0).bgp = some p) {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {cands : Array Route}
    (h : (rt e0).bgpCandidates network.routers p X old oldMain #[] = .ok cands)
    (hmain : ∃ c ∈ old.main, c.network = FatTree.dst ∧ c.protocol = .connected ∧ c.isBgpRoute = false) :
    ∃ s ∈ cands, s.network = FatTree.dst := by
  have rf := routerFacts e0_lt
  obtain ⟨p', hp', _, _, name, pol, l, hn, hf, hs, _, he0⟩ := rf.bgp
  rw [hp] at hp'; cases hp'
  obtain ⟨a, b, rfl, hbd, hbc⟩ := he0 rfl
  obtain ⟨c, hc, hcd, hcp, hcb⟩ := hmain
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if (rt e0).config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, .network)]
      else [(p.redistributionPolicy, .redistribute)]) := by
    split <;> simp
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hzs0 := hzs
  simp only [hn, Option.bind_some, hf] at hzs
  obtain ⟨ws, hws⟩ := collect_each hzs (Array.mem_toList_iff.mpr hc)
  obtain ⟨r, hr, hws'⟩ := bind_ok hws
  -- the redistribution accepts the connected route
  have hacc : ∃ y, r = some y := by
    unfold Bgp.redistribute at hr
    simp only [hcb, Bool.false_eq_true, ite_false] at hr
    obtain ⟨o, ho, hr⟩ := bind_ok hr
    rcases redistShape_of hs with ⟨w, a', og, hl, _⟩ | ⟨w, a', b', og1, og2, hl, hst⟩
    · simp at hl
    · simp only [List.cons.injEq, and_true] at hl
      obtain ⟨rfl, rfl⟩ := hl
      have := (redist2_process _ _ _ w a.1 b.1 a.2 b.2 og1 og2 hst o ho).2.1 ⟨hcd ▸ hbd, hcp ▸ hbc⟩
      simp only [this, ite_true, pure, Except.pure, Except.ok.injEq] at hr
      exact ⟨_, hr.symm⟩
  obtain ⟨y, rfl⟩ := hacc
  simp only [pure, Except.pure, Except.ok.injEq] at hws'
  have hyw : y ∈ ws := by rw [← hws']; simp
  have hyz : y ∈ zs := collect_mem hzs (Array.mem_toList_iff.mpr hc) hws hyw
  have hyo : y ∈ originated := collect_mem horig hmem hzs0 hyz
  have hyd : y.network = FatTree.dst := by
    obtain ⟨_, ctx, o, hctx, ho, _, rfl⟩ := redist_eq hr
    rw [process_network ho]; simpa [Bgp.fromMainRib, Route.asNonRouting] using hcd
  obtain ⟨y', hy', hy'n⟩ := localBest_net (p := p) hyo
  obtain ⟨w, hw, hkey⟩ := evictSameSource_source
    (rs := localBest p originated ++ (announced ++ received ++ external).filter _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hy'))
  refine ⟨w, hw, ?_⟩
  have := congrArg Prod.fst hkey
  simp only [sourceKey] at this
  rw [this, hy'n, hyd]

theorem states_fin {Y : Fin network.size → RouterState} {k : Nat} (hk : k < 500) :
    network.states Y k = Y ⟨k, size_eq ▸ hk⟩ := by
  unfold Network.states
  rw [dif_pos (size_eq ▸ hk)]

/-- **One update.** A router that reads states satisfying the invariant, its own main RIB with
its connected routes, and (away from `e0`) a parent that selects shortest routes, selects
shortest routes; its new main RIB has its connected routes. -/
theorem update_best (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ k : Fin network.size, Inv k.val (Y k)) (hmain : MainOk i.val (Y i))
    (hpar : i.val ≠ e0 → ∃ l ∈ (rt i.val).bgpLinks, D l.sender + 1 = D i.val ∧
      BestArr l.sender (network.states Y l.sender).bgpBest) :
    BestArr i.val (network.system.update i Y #[]).bgpBest ∧ MainOk i.val (network.system.update i Y #[]) := by
  have hi : i.val < 500 := size_eq ▸ i.isLt
  have rf := routerFacts hi
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_true i Y #[] (by simp)
  rw [hupd]
  have hst' : (rt i.val).step network.routers (network.states Y) #[] = .ok st := by
    rw [← rt_eq]; exact hst
  refine ⟨?_, step_mainOk hi hst'⟩
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst'
  obtain ⟨p, hp, _⟩ := rf.bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (network.states Y (rt i.val).index).main)
      (network.states Y (rt i.val).index).bgp cands).2 := by rw [← hsel]
  rw [hbest]
  have hold : network.states Y (rt i.val).index = Y i := by
    rw [rf.index, states_fin hi]
  rw [hold] at hc ⊢
  by_cases he : i.val = e0
  · have hp' := hp; rw [he] at hp'
    have hc' := hc; rw [he] at hc'
    have := sel_e0 hp' (states_inv hY) hc' (cand_e0 hp' hc' (hmain.2 he))
    rw [he]; exact this
  · obtain ⟨l, hl, hd, hb⟩ := hpar he
    exact sel_nonE0 hi he hp (states_inv hY) hc
      (cand_short hi he hp (states_inv hY) hc hmain.1 hl hd hb)

end FatTree.Plain.K20.Sol
