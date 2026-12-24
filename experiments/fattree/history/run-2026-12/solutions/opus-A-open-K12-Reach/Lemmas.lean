import LeanBatfishLib

/-!
# General lemmas for the proof (no network-specific content)
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

/-! ## Import policies that refuse a prefix list first -/

theorem eval_mps {ctx : Context} {s : State} {f : Nat} {n : String} {l : RouteFilterList}
    (hl : ctx.config.routeFilterLists.find? n = some l) :
    ((eval (f+1) (.matchPrefixSet (.named n))).run ctx |>.run s) =
      .ok ({ value := l.permits ctx.original.network }, s) := by
  unfold eval
  simp [hl, bind, StateT.bind, ReaderT.bind, pure, StateT.pure, ReaderT.pure, Except.pure,
    Except.bind, ReaderT.run, StateT.run, read, readThe, MonadReaderOf.read, ReaderT.read]

theorem execAll_ret {ctx : Context} {s : State} {f : Nat} :
    ((execAll (f+1+1+1+1) #[.traceable #[.static .returnFalse]]).run ctx |>.run s) =
      .ok (some { ret := true, value := false }, s) := by
  unfold execAll
  unfold exec
  simp only []
  unfold execAll
  unfold exec
  simp [staticStatement, forIn, ForIn.forIn, bind, StateT.bind, ReaderT.bind, pure, StateT.pure,
    ReaderT.pure, Except.pure, Except.bind, ReaderT.run, StateT.run]

set_option linter.unusedSimpArgs false in
theorem process_rejects {ctx : Context} {policy : RoutingPolicy} {out : Route}
    {n : String} {fs : Array Statement} {l : RouteFilterList}
    (hs : policy.statements = #[.ifThen (.matchPrefixSet (.named n))
      #[.traceable #[.static .returnFalse]] fs])
    (hl : ctx.config.routeFilterLists.find? n = some l)
    (hp : l.permits ctx.original.network = true) {o : Outcome}
    (h : process ctx policy out = .ok o) : o.accepted = false := by
  unfold process at h
  rw [show policyFuel = 254 + 1 + 1 from rfl] at h
  unfold callPolicy at h
  unfold exec at h
  simp only [hs] at h
  have e1 := eval_mps (f := 253) (s := {output := out}) hl
  have e2 := execAll_ret (ctx := ctx) (s := {output := out}) (f := 250)
  rw [hp] at e1
  simp [forIn, ForIn.forIn, bind, StateT.bind, ReaderT.bind, pure, StateT.pure, ReaderT.pure,
    Except.pure, Except.bind, ReaderT.run, StateT.run] at h e1 e2
  rw [e1] at h
  simp at h
  simp only [ReaderT.bind, bind, StateT.bind] at h
  rw [e2] at h
  simp [ReaderT.pure, pure, Except.pure, StateT.pure, get, getThe, MonadStateOf.get, StateT.get,
    Except.bind] at h
  rw [← h]

/-- The shape of an import policy that first refuses the networks of a prefix list. -/
def refusesFirst (c : Configuration) (pol : RoutingPolicy) (net : Prefix) : Bool :=
  match pol.statements.toList with
  | [.ifThen (.matchPrefixSet (.named n)) ts _] =>
    (match ts.toList with
      | [.traceable inner] => (match inner.toList with
        | [.static .returnFalse] => true
        | _ => false)
      | _ => false) &&
    (match c.routeFilterLists.find? n with
      | some l => l.permits net
      | none => false)
  | _ => false

theorem refusesFirst_spec {c : Configuration} {pol : RoutingPolicy} {net : Prefix}
    (h : refusesFirst c pol net = true) :
    ∃ n fs l, pol.statements = #[.ifThen (.matchPrefixSet (.named n))
      #[.traceable #[.static .returnFalse]] fs] ∧
      c.routeFilterLists.find? n = some l ∧ l.permits net = true := by
  unfold refusesFirst at h
  split at h
  · rename_i n ts fs heq
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    split at h1
    · rename_i inner hts
      split at h1
      · rename_i hin
        split at h2
        · rename_i l hl
          refine ⟨n, fs, l, ?_, hl, h2⟩
          have : pol.statements = ⟨pol.statements.toList⟩ := rfl
          rw [this, heq]
          have h3 : ts = ⟨ts.toList⟩ := rfl
          have h4 : inner = ⟨inner.toList⟩ := rfl
          rw [h3, hts, h4, hin]
        · cases h2
      · cases h1
    · cases h1
  · cases h

/-- An import over a session whose policy refuses the network first gives no route. -/
theorem importRoute_refuses {c : Configuration} {s : Bgp.Session} {x y : Route}
    {pol : RoutingPolicy} (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol)
    (hr : refusesFirst c pol x.network = true)
    (h : Bgp.importRoute c s x = .ok (some y)) : False := by
  obtain ⟨n, fs, l, hs, hl, hp⟩ := refusesFirst_spec hr
  unfold Bgp.importRoute at h
  simp only [hpol] at h
  cases hb : x.bgp with
  | none => simp [hb, pure, Except.pure] at h
  | some attrs =>
    simp only [hb] at h
    split at h
    · simp [pure, Except.pure] at h
    · cases hn : x.nextHopIp? with
      | none => simp [hn, throw, throwThe, MonadExceptOf.throw] at h
      | some nhip =>
        simp only [hn, bind, Except.bind] at h
        split at h
        · cases h
        · rename_i o ho
          simp only [pure, Except.pure, Except.ok.injEq] at h
          have := process_rejects (ctx := Bgp.policyContext c s .in x) hs hl hp ho
          rw [this] at h
          simp at h

/-! ## Exports -/

open Reasoning in
/-- A router sends, over a session without add-path, the export of each best path it keeps
for export (`Router.exportPairs`). -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s ||
      (Rib.ofRoutes ks.main).isActive r) = true) {e : Route}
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
    · simp [hkeep, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-! ## Locally originated routes -/

theorem mem_set_self (acc : Array Route) (i : Nat) (h : i < acc.size) (a : Route) :
    a ∈ acc.set i a h := Array.mem_iff_getElem.mpr ⟨i, by simpa using h, by simp⟩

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
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    -- after processing `a`, the networks of `acc` and of `a` are represented
    have key : ∀ z, (z ∈ acc ∨ z = a) → ∃ y ∈ (
        let mech := (a.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == a.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push a
        | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc),
        y.network = z.network := by
      intro z hz
      simp only []
      split
      · rcases hz with hz | rfl
        · exact ⟨z, Array.mem_push_of_mem _ hz, rfl⟩
        · exact ⟨z, by simp, rfl⟩
      · rename_i i hi
        have hi' := Array.findIdx?_eq_some_iff_getElem.mp hi
        obtain ⟨hlt, hpi, _⟩ := hi'
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        split
        · rcases hz with hz | rfl
          · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
            by_cases hji : j = i
            · subst hji
              refine ⟨a, ?_, hpi.1.symm⟩
              simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]; exact mem_set_self _ _ _ _
            · refine ⟨acc[j], ?_, rfl⟩
              simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
              exact Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, by
                simp [Array.getElem_set, Ne.symm hji]⟩
          · exact ⟨z, by simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]; exact mem_set_self _ _ _ _, rfl⟩
        · rcases hz with hz | rfl
          · exact ⟨z, hz, rfl⟩
          · exact ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩
    rcases h with h | ⟨y, hy, hyn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ih _ (Or.inr (key x (Or.inr rfl)))
      · exact ih _ (Or.inl h)
    · obtain ⟨y', hy', hyn'⟩ := key y (Or.inl hy)
      exact ih _ (Or.inr ⟨y', hy', hyn'.trans hyn⟩)

open Reasoning in
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy} {x y : Route}
    (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol)
    (hx : x ∈ old.main) (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ c ∈ cands, c.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, h1, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib = true then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
  obtain ⟨zs, hzs⟩ := collect_each h1 hnm'
  simp only [hpol] at hzs
  have hyz : y ∈ zs := collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
    (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  have hyo : y ∈ originated := collect_mem h1 hnm' (by simpa [hpol] using hzs) hyz
  obtain ⟨y', hy', hyn⟩ := localBest_network (p := p) hyo
  obtain ⟨c, hc, hck⟩ := evictSameSource_source
    (Array.mem_append_left aggs (Array.mem_append_left _ hy'))
  refine ⟨c, hc, ?_⟩
  have := congrArg (·.1) hck
  simp only [sourceKey] at this
  rw [this, hyn]

/-- A route of the best preference (distance and metric 0) is in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {b : Route} (hb : b ∈ rs) (hnr : b.nonRouting = false)
    (ha : b.admin = 0) (hm : b.metric = 0) : b ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-! ## Runs -/

section Runs

open LeanBatfish.Theory

variable {n : Nat} (S : System n)

theorem run_succ (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat) (i : Fin n) :
    S.run ψ env X (t + 1) i = if ψ.active (t + 1) i then
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else S.run ψ env X t i := by
  rw [System.run]

/-- A bound for finitely many eventual facts. -/
theorem fin_bound {P : Fin n → Nat → Prop} (h : ∀ k, ∃ T, ∀ t, T ≤ t → P k t) :
    ∃ T, ∀ k, ∀ t, T ≤ t → P k t := by
  have : ∀ l : List (Fin n), ∃ T, ∀ k ∈ l, ∀ t, T ≤ t → P k t := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a as ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨Ta, hTa⟩ := h a
      refine ⟨max T Ta, fun k hk t ht => ?_⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hTa t (by omega)
      · exact hT k hk t (by omega)
  obtain ⟨T, hT⟩ := this (List.finRange n)
  exact ⟨T, fun k => hT k (List.mem_finRange k)⟩

/-- If every update of router `i` from time `T` on gives a state with `Q`, and `i` updates
infinitely often, then `Q` holds of `i` from some time on. -/
theorem eventually_of_updates (ψ : Schedule n) (env : S.Env) (X : S.States) (i : Fin n)
    (Q : S.State → Prop) (T : Nat) (hlive : ∀ t, ∃ t', t < t' ∧ ψ.active t' i = true)
    (hup : ∀ s, T ≤ s → ψ.active (s + 1) i = true →
      Q (S.update i (fun k => S.run ψ env X (ψ.dataTime (s + 1) i k) k) (env (s + 1) i))) :
    ∃ T', ∀ t, T' ≤ t → Q (S.run ψ env X t i) := by
  obtain ⟨t1, ht1, hact⟩ := hlive T
  refine ⟨t1, fun t ht => ?_⟩
  induction t with
  | zero => omega
  | succ t ih =>
    rw [run_succ]
    split
    · exact hup t (by omega) ‹_›
    · rename_i hna
      rcases Nat.lt_or_ge t t1 with hlt | hge
      · have : t + 1 = t1 := by omega
        subst this; exact absurd hact hna
      · exact ih hge

/-- One stage of a liveness proof: if `Q` holds of every router from some time on, every
router updates infinitely often and reads fresh states, every state satisfies the invariant
`I`, and an update from states with `I` and `Q` gives `Q'`, then `Q'` holds of every router
from some time on. -/
theorem stage (ψ : Schedule n) (hψ : ψ.Fair) (env : S.Env) (Adm : Fin n → S.Input → Prop)
    (henv : ∀ t i, Adm i (env t i)) (X : S.States)
    (I Q Q' : Fin n → S.State → Prop)
    (hI : ∀ t i, I i (S.run ψ env X t i))
    (hQ : ∃ T, ∀ t, T ≤ t → ∀ i, Q i (S.run ψ env X t i))
    (hstep : ∀ i Y x, Adm i x → (∀ k, I k (Y k)) → (∀ k, Q k (Y k)) → Q' i (S.update i Y x)) :
    ∃ T, ∀ t, T ≤ t → ∀ i, Q' i (S.run ψ env X t i) := by
  obtain ⟨T, hT⟩ := hQ
  have : ∀ i, ∃ T', ∀ t, T' ≤ t → Q' i (S.run ψ env X t i) := by
    intro i
    obtain ⟨Tr, hTr⟩ := fin_bound (P := fun k s => T ≤ ψ.dataTime s i k)
      (fun k => hψ.2 i k T)
    exact eventually_of_updates S ψ env X i (Q' i) Tr (hψ.1 i) fun s hs _ =>
      hstep i _ _ (henv _ _) (fun k => hI _ k) (fun k => hT _ (hTr k (s + 1) (by omega)) k)
  obtain ⟨T', hT'⟩ := fin_bound this
  exact ⟨T', fun t ht i => hT' i t ht⟩

end Runs

end FatTree.Open.K12.Trial
