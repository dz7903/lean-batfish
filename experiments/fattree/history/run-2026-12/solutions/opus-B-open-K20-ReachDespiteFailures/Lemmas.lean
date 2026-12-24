import LeanBatfishLib
import experiments.fattree.runs.trial.Data

/-!
# Generic lemmas about one router's update

* `process_rejectFirst`: a policy whose first statement rejects the routes of a prefix list
  rejects every route of the list, whatever its other attributes.
* `step_filter`: input routes that the router's sessions with peers outside the network reject
  can be dropped from its input.
* `exports_mem_adv`: over a session that advertises inactive routes, a router sends the export
  of each of its best paths.
* `mainRib_of_zero`: the main RIB keeps a route of distance and metric 0.
* `localBest_network`: `localBest` keeps a route of each network.
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-! ## A policy that first rejects a prefix list -/

theorem rejectFirstB_spec {name : String} {P : RoutingPolicy} (h : rejectFirstB name P = true) :
    ∃ ts fs inner, P.statements.toList = [.ifThen (.matchPrefixSet (.named name)) ts fs] ∧
      ts.toList = [.traceable inner] ∧ inner.toList = [.static .returnFalse] := by
  unfold rejectFirstB at h
  split at h
  · rename_i n ts fs hP
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · rename_i inner hts
      split at h
      · rename_i hin
        exact ⟨ts, fs, inner, hP, hts, hin⟩
      · cases h
    · cases h
  · cases h

theorem process_rejectFirst {ctx : Policy.Context} {P : RoutingPolicy} {name : String}
    {L : RouteFilterList} (hP : rejectFirstB name P = true)
    (hL : ctx.config.routeFilterLists.find? name = some L)
    (hp : L.permits ctx.original.network = true) (out : Route) :
    Policy.process ctx P out = .ok { accepted := false, output := out } := by
  obtain ⟨ts, fs, inner, hP, hts, hin⟩ := rejectFirstB_spec hP
  unfold Policy.process
  rw [show policyFuel = 255 + 1 from rfl, callPolicy.eq_2, ← Array.forIn_toList, hP]
  simp only [List.forIn_cons, List.forIn_nil, exec.eq_3, eval.eq_10, ReaderT.run_bind,
    StateT.run_bind]
  simp only [read, MonadReader.read, readThe, MonadReaderOf.read, ReaderT.read, ReaderT.run,
    StateT.run, pure, StateT.pure]
  simp only [bind, Except.bind, Except.pure]
  simp only [hL, hp, ReaderT.pure, pure, StateT.pure, Except.pure, ite_true, Bool.false_eq_true,
    ite_false]
  simp only [ReaderT.bind, bind, StateT.bind, Except.bind]
  rw [show (254:Nat) = 253 + 1 from rfl, execAll.eq_2, ← Array.forIn_toList, hts]
  simp only [List.forIn_cons, List.forIn_nil]
  rw [show (253:Nat) = 252 + 1 from rfl, exec.eq_19]
  rw [show (252:Nat) = 251 + 1 from rfl, execAll.eq_2, ← Array.forIn_toList, hin]
  simp only [List.forIn_cons, List.forIn_nil]
  rw [show (251:Nat) = 250 + 1 from rfl, exec.eq_2]
  simp [staticStatement, bind, StateT.bind, Except.bind, Except.pure, pure, StateT.pure,
    ReaderT.bind, ReaderT.pure]

/-! ## Dropping rejected input -/

theorem collect_filter {α β : Type} (f : α → EvalM (Array β)) (p : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, p a = false → f a = .ok #[]) →
      Router.collect (l.filter p) f = Router.collect l f
  | [], _ => rfl
  | a :: l, h => by
    have ih := collect_filter f p l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    by_cases ha : p a = true
    · simp only [List.filter_cons, ha, ite_true, Router.collect, ih]
    · have hf := h a List.mem_cons_self (by simpa using ha)
      simp only [List.filter_cons, ha, Bool.false_eq_true, ite_false, Router.collect, ih, hf]
      simp only [bind, Except.bind, pure, Except.pure]
      cases Router.collect l f <;> simp

theorem ext_none {r : Router} {input : Input} {p : Ip × Route → Bool}
    (h : ∀ a ∈ input, p a = false → ∀ e ∈ r.externalPeers, e.1 = a.1 →
      Bgp.importRoute r.config e.2 a.2 = .ok none) :
    ∀ a ∈ input.toList, p a = false →
      Router.bgpStep.match_3 (fun _ => EvalM (Array Route))
        (Array.find? (fun x : Ip × Bgp.Session => x.fst == a.fst) r.externalPeers)
        (fun _ => (pure #[] : EvalM (Array Route)))
        (fun _ s => do
          let y ← Bgp.importRoute r.config s a.snd
          pure y.toArray) = .ok #[] := by
  intro a ha hpa
  have ha := Array.mem_toList_iff.mp ha
  split
  · rfl
  · rename_i ip' s hfind
    have hmem := Array.mem_of_find?_eq_some hfind
    have heq : ip' = a.1 := by simpa using Array.find?_some hfind
    rw [h _ ha hpa _ hmem heq]
    rfl

theorem bgpStep_filter {net : Array Router} {r : Router} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} (p : Ip × Route → Bool)
    (h : ∀ a ∈ input, p a = false → ∀ e ∈ r.externalPeers, e.1 = a.1 →
      Bgp.importRoute r.config e.2 a.2 = .ok none) :
    r.bgpStep net X old oldMain (input.filter p) = r.bgpStep net X old oldMain input := by
  unfold Router.bgpStep
  simp only [Array.toList_filter]
  simp (disch := exact ext_none h) only [collect_filter]

theorem step_filter {net : Array Router} {r : Router} {X : Nat → RouterState}
    {input : Input} (p : Ip × Route → Bool)
    (h : ∀ a ∈ input, p a = false → ∀ e ∈ r.externalPeers, e.1 = a.1 →
      Bgp.importRoute r.config e.2 a.2 = .ok none) :
    r.step net X (input.filter p) = r.step net X input := by
  unfold Router.step
  simp only [bgpStep_filter p h]

/-! ## Exports -/

/-- Over a session that advertises inactive routes and has no add-path, a router sends the
export of each of its best paths. -/
theorem exports_mem_adv {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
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
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-! ## The main RIB -/

theorem mainRib_of_zero {rs : Array Route} {s : Route} (hs : s ∈ rs) (hnr : s.nonRouting = false)
    (ha : s.admin = 0) (hm : s.metric = 0) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-! ## `localBest` -/

theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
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
  | nil =>
    intro acc h
    rcases h with h | h
    · cases h
    · exact h
  | cons a l ih =>
    intro acc h
    simp only [List.foldl_cons]
    -- What the step keeps: a route of each network it had, and one of `a`'s network.
    have hkeep : ∀ z ∈ acc ++ #[a], ∃ y ∈ (match acc.findIdx? fun o => o.network == a.network &&
          (o.bgp.map (fun b : BgpAttrs => b.originMechanism)).getD .learned ==
            (a.bgp.map (fun b : BgpAttrs => b.originMechanism)).getD .learned with
        | none => acc.push a
        | some i => if localBest.less p ((a.bgp.map (fun b : BgpAttrs => b.originMechanism)).getD .learned) a acc[i]!
            then acc.set! i a else acc), y.network = z.network := by
      intro z hz
      split
      · exact ⟨z, by simpa using hz, rfl⟩
      · rename_i i hi
        obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        have hai : acc[i]! = acc[i] := by simp [hlt]
        split
        · -- `a` replaces `acc[i]`, of the same network.
          rcases Array.mem_append.mp hz with hz | hz
          · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
            by_cases hji : j = i
            · subst hji
              refine ⟨a, ?_, hpi.1.symm⟩
              simp only [Array.set!_eq_setIfInBounds]
              exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, by simp⟩
            · refine ⟨acc[j], ?_, rfl⟩
              simp only [Array.set!_eq_setIfInBounds]
              exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj,
                by rw [Array.getElem_setIfInBounds_ne (by simpa using hj) (Ne.symm hji)]⟩
          · simp only [List.mem_toArray, List.mem_singleton] at hz
            subst hz
            refine ⟨z, ?_, rfl⟩
            simp only [Array.set!_eq_setIfInBounds]
            exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hlt, by simp⟩
        · rcases Array.mem_append.mp hz with hz | hz
          · exact ⟨z, hz, rfl⟩
          · simp only [List.mem_toArray, List.mem_singleton] at hz
            subst hz
            exact ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩
    apply ih
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hkeep x (Array.mem_append_right _ (by simp)))
      · exact Or.inl h
    · right
      obtain ⟨y', hy', hyy⟩ := hkeep y (Array.mem_append_left _ hy)
      exact ⟨y', hy', hyy.trans hyx⟩

end FatTree.Open.K20.Sol

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-! ## Candidates are not connected routes -/

theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {x y : Route}
    (h : Bgp.importRoute c s x = .ok (some y)) : y.protocol ≠ .connected := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals first
    | (subst h; simp; done)
    | (rename_i ho _; subst h; rw [process_protocol ho]; split <;> simp)

theorem redistribute_protocol {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x y : Route} (h : Bgp.redistribute c p pol mech x = .ok (some y)) :
    y.protocol ≠ .connected := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; rw [process_protocol ho]; simp [Bgp.fromMainRib]
    · cases h

theorem cand_protocol {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    (hann : r.announcements = #[]) (hagg : p.aggregates = #[]) {y : Route} (hy : y ∈ cands) :
    y.protocol ≠ .connected := by
  rcases bgpCandidates_from h hy with ⟨pol, mech, x, _, hx⟩ | ⟨a, ha, _⟩ |
      ⟨l, _, k, _, xs, _, x, _, hx⟩ | ⟨a, _, e, _, hx⟩ | ⟨ys, hys, hy'⟩
  · exact redistribute_protocol hx
  · rw [hann] at ha; simp at ha
  · exact importRoute_protocol hx
  · exact importRoute_protocol hx
  · obtain ⟨a, ha, _⟩ := Reasoning.aggregateRoutes_network hys y hy'
    rw [hagg] at ha; simp at ha

end FatTree.Open.K20.Sol
