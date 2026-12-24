import LeanBatfishLib

/-!
# Lemmas for the proof of `FatTree.Open.K12.reach`

Facts about one router's update that the library does not state in the form needed here:

* a policy whose first statement rejects the networks of a route-filter list rejects them
  (`process_reject_first`), and so does a BGP import through it (`importRoute_reject_first`);
* the protocol of imported and redistributed routes (`importRoute_protocol`,
  `redistribute_protocol`);
* `localBest` keeps a route of each network (`localBest_cover`);
* a router sends the export of each of its best paths when its session advertises inactive
  routes (`exports_mem_inactive`).
-/

namespace FatTree.Open.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-! ## A policy that first rejects a route-filter list -/

theorem execAll_single (n : Nat) (st : Statement) (ctx : Context) (s : State) (r : Result) (s' : State)
    (h : exec n st ctx s = .ok (r, s')) (hr : r.exit = true ∨ r.ret = true) :
    execAll (n+1) #[st] ctx s = .ok (some r, s') := by
  rw [execAll.eq_def]
  simp only []
  simp [forIn, ForIn.forIn, Array.forIn'.loop, bind, ReaderT.bind, StateT.bind, Except.bind, h, hr, pure, ReaderT.pure, StateT.pure, Except.pure]

theorem exec_returnFalse (n : Nat) (ctx : Context) (s : State) :
    exec (n+1) (.static .returnFalse) ctx s = .ok ({ ret := true, value := false }, s) := by
  rw [exec.eq_def]; rfl

theorem exec_traceable_rf (n : Nat) (ctx : Context) (s : State) :
    exec (n+2+1) (.traceable #[.static .returnFalse]) ctx s = .ok ({ ret := true, value := false }, s) := by
  rw [exec.eq_def]
  simp only []
  have := execAll_single (n+1) _ ctx s _ s (exec_returnFalse n ctx s) (by simp)
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind] at this ⊢
  rw [this]
  rfl

theorem exec_guard (n : Nat) (ctx : Context) (s : State) (fs : Array Statement) (name : String) (l : RouteFilterList)
    (hl : ctx.config.routeFilterLists.find? name = some l)
    (hp : l.permits ctx.original.network = true) :
    exec (n+4+1) (.ifThen (.matchPrefixSet (.named name)) #[.traceable #[.static .returnFalse]] fs) ctx s
      = .ok ({ ret := true, value := false }, s) := by
  rw [exec.eq_def]
  simp only []
  rw [eval.eq_def]
  simp only [bind, ReaderT.bind, StateT.bind, read, ReaderT.read, MonadReader.read, readThe, MonadReaderOf.read, pure, ReaderT.pure, StateT.pure, Except.pure, Except.bind, hl, hp]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  simp only [ReaderT.bind, StateT.bind, Except.bind]
  have := execAll_single (n+2+1) _ ctx s _ s (exec_traceable_rf n ctx s) (by simp)
  simp only [bind, ReaderT.bind, StateT.bind, Except.bind] at this ⊢
  rw [this]
  rfl

theorem process_reject_first {ctx : Context} {pol : RoutingPolicy} {out : Route} {name : String}
    {l : RouteFilterList} {fs : Array Statement}
    (hst : pol.statements = #[.ifThen (.matchPrefixSet (.named name))
      #[.traceable #[.static .returnFalse]] fs])
    (hl : ctx.config.routeFilterLists.find? name = some l)
    (hp : l.permits ctx.original.network = true) {o : Outcome}
    (h : process ctx pol out = .ok o) : o.accepted = false := by
  have he := exec_guard 250 ctx { output := out } fs name l hl hp
  unfold process at h
  rw [show policyFuel = 255 + 1 from rfl, callPolicy.eq_def] at h
  simp only [hst] at h
  simp [forIn, ForIn.forIn, Array.forIn'.loop, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, StateT.run, ReaderT.run, he] at h
  cases h
  rfl

theorem importRoute_reject_first {c : Configuration} {s : Bgp.Session} {y z : Route}
    {pol : RoutingPolicy} {name : String} {l : RouteFilterList} {fs : Array Statement}
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol)
    (hst : pol.statements = #[.ifThen (.matchPrefixSet (.named name))
      #[.traceable #[.static .returnFalse]] fs])
    (hl : c.routeFilterLists.find? name = some l) (hp : l.permits y.network = true)
    (h : Bgp.importRoute c s y = .ok (some z)) : False := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals (try (rw [hpol] at *; simp_all; done))
  all_goals
    rename_i pol' hpol' _ o ho hacc
    rw [hpol] at hpol'
    cases hpol'
    have := process_reject_first (ctx := Bgp.policyContext c s .in y) hst hl hp ho
    simp_all

/-! ## Protocols -/


theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) :
    y.protocol = .bgp ∨ y.protocol = .ibgp := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals
    subst h
    first
    | simp
    | (rw [process_protocol ‹process _ _ _ = _›]; split <;> simp)

theorem redistribute_protocol {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {r y : Route} (h : Bgp.redistribute c p pol mech r = .ok (some y)) :
    y.protocol = .bgp := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; rw [process_protocol ho]; rfl
    · cases h


/-! ## `localBest` keeps a route of each network -/

theorem set_cover {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size)
    (hn : acc[i].network = r.network) :
    (∃ y ∈ acc.set! i r, y.network = r.network) ∧
    ∀ y ∈ acc, ∃ y' ∈ acc.set! i r, y'.network = y.network := by
  simp only [Array.set!_eq_setIfInBounds]
  refine ⟨⟨r, Array.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩, rfl⟩, ?_⟩
  intro y hy
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  by_cases hji : i = j
  · subst hji
    exact ⟨r, Array.mem_iff_getElem.mpr ⟨i, by simpa using hj, by simp⟩, hn.symm⟩
  · refine ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, ?_⟩, rfl⟩
    rw [Array.getElem_setIfInBounds]; simp [hji]; exact hj

theorem foldl_cover (f : Array Route → Route → Array Route)
    (hf : ∀ acc r, (∃ y ∈ f acc r, y.network = r.network) ∧
      ∀ z ∈ acc, ∃ y ∈ f acc r, y.network = z.network) :
    ∀ (l : List Route) (acc : Array Route),
      (∀ z ∈ acc, ∃ y ∈ l.foldl f acc, y.network = z.network) ∧
      (∀ x ∈ l, ∃ y ∈ l.foldl f acc, y.network = x.network) := by
  intro l
  induction l with
  | nil => intro acc; exact ⟨fun z hz => ⟨z, hz, rfl⟩, by simp⟩
  | cons a as ih =>
    intro acc
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨ih1, ih2⟩ := ih (f acc a)
    refine ⟨fun z hz => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, hyn⟩ := (hf acc a).2 z hz
      obtain ⟨y', hy', hn⟩ := ih1 y hy
      exact ⟨y', hy', hn.trans hyn⟩
    · rcases hx with rfl | hx
      · obtain ⟨y, hy, hyn⟩ := (hf acc x).1
        obtain ⟨y', hy', hn⟩ := ih1 y hy
        exact ⟨y', hy', hn.trans hyn⟩
      · exact ih2 x hx

theorem localBest_cover {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine (foldl_cover _ ?_ rs.toList #[]).2 x (Array.mem_toList_iff.mpr hx)
  intro acc r
  simp only []
  split
  · rename_i h
    exact ⟨⟨r, Array.mem_push_self, rfl⟩, fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩⟩
  · rename_i i h
    have hi := Array.findIdx?_eq_some_iff_getElem.mp h
    obtain ⟨hlt, hpi, _⟩ := hi
    have hn : acc[i].network = r.network := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
    split
    · exact set_cover hlt hn
    · exact ⟨⟨acc[i], Array.getElem_mem hlt, hn⟩, fun z hz => ⟨z, hz, rfl⟩⟩

/-! ## What a router sends -/

/-- A router sends, over a session without add-path that advertises inactive routes, the export
of each of its best paths. -/
theorem exports_mem_inactive {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hai : s.advertiseInactive = true) {r : Route}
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
    · simp [hai, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end FatTree.Open.K12.Proof
