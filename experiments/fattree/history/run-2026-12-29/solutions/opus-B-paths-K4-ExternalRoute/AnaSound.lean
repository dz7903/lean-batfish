import experiments.fattree.runs.trial.Ana

namespace FatTree.Paths.K4.Ana
open LeanBatfish LeanBatfish.Policy Std.Do

set_option linter.deprecated.syntax false

/-- The route with the attributes the fragment writes erased. -/
def Erase (o : Route) : Route :=
  { o with metric := 0, bgp := o.bgp.map fun b => { b with localPreference := 0, communities := {} } }

/-- The communities of `o` are those of `o0`, and maybe some of `K`. -/
def CommOk (o0 : Route) (K : List Community) (o : Route) : Prop :=
  (∀ c, o0.communities.contains c = true → o.communities.contains c = true) ∧
  (∀ c, o.communities.contains c = true → o0.communities.contains c = true ∨ c ∈ K)

/-- What stays true while a policy of the fragment runs. -/
def Fr (ctx0 : Context) (o0 : Route) (K : List Community) (ctx : Context) (s : State) : Prop :=
  ctx = ctx0 ∧ s.defaultAction = false ∧ s.localDefaultAction = false ∧
  s.readFromIntermediate = false ∧ s.writeToIntermediate = false ∧ s.suppressed = none ∧
  Erase s.output = Erase o0 ∧ CommOk o0 K s.output

/-- What the oracle says is true. -/
def OracleOk (O : Oracle) (ctx0 : Context) : Prop :=
  (∀ n b, O.asPath n = some b → ∃ l, ctx0.config.asPathAccessLists.find? n = some l ∧
    l.permits ctx0.original.asPath = .ok b) ∧
  (∀ n b, O.comm n = some b → (CommunitySetMatchExpr.reference n).eval
    { config := ctx0.config, input := ctx0.original.communities } policyFuel ctx0.original.communities = .ok b) ∧
  (∀ n b, O.pfx n = some b → ∃ l, ctx0.config.routeFilterLists.find? n = some l ∧
    l.permits ctx0.original.network = b)

@[simp] theorem erase_lp (o : Route) (v : Nat) :
    Erase (o.modifyBgp fun b => { b with localPreference := v }) = Erase o := by
  rcases o with ⟨⟩; rename_i bgp _ _ _ _; cases bgp <;> simp [Erase, Route.modifyBgp]

@[simp] theorem erase_metric (o : Route) (v : Nat) : Erase { o with metric := v } = Erase o := by
  simp [Erase]

@[simp] theorem erase_comm (o : Route) (cs : CommunitySet) :
    Erase (o.modifyBgp fun b => { b with communities := cs }) = Erase o := by
  rcases o with ⟨⟩; rename_i bgp _ _ _ _; cases bgp <;> simp [Erase, Route.modifyBgp]


@[simp] theorem comm_lp (o : Route) (v : Nat) :
    (o.modifyBgp fun b => { b with localPreference := v }).communities = o.communities := by
  rcases o with ⟨⟩; rename_i bgp _ _ _ _; cases bgp <;> simp [Route.modifyBgp, Route.communities]

@[simp] theorem comm_metric (o : Route) (v : Nat) : ({ o with metric := v }).communities = o.communities := rfl

theorem commOk_congr {o0 o o' : Route} {K : List Community} (h : o'.communities = o.communities) :
    CommOk o0 K o' ↔ CommOk o0 K o := by
  simp only [CommOk, h]

@[simp] theorem commOk_lp {o0 o : Route} {K : List Community} (v : Nat) :
    CommOk o0 K (o.modifyBgp fun b => { b with localPreference := v }) ↔ CommOk o0 K o := commOk_congr (comm_lp o v)

@[simp] theorem commOk_metric {o0 o : Route} {K : List Community} (v : Nat) :
    CommOk o0 K { o with metric := v } ↔ CommOk o0 K o := Iff.rfl

theorem eval_okComm {K : List Community} {e : CommunitySetExpr} (he : okComm K e = true)
    (ctx : CommunityContext) {cs' : CommunitySet} (h : e.eval ctx policyFuel = .ok cs') :
    (∀ c, ctx.input.contains c = true → cs'.contains c = true) ∧
    (∀ c, cs'.contains c = true → ctx.input.contains c = true ∨ c ∈ K) := by
  cases e with
  | union es =>
    rcases es with ⟨l⟩
    simp only [okComm] at he
    split at he
    · rename_i _ lit
      have hf : policyFuel = 254 + 1 + 1 := rfl
      generalize 254 = k at hf
      rw [hf] at h
      simp only [CommunitySetExpr.eval, Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil] at h
      simp [pure, Except.pure, bind, Except.bind] at h
      simp only [Functor.map, Except.map, Except.ok.injEq] at h
      subst h
      have key : ∀ c, (CommunitySet.ofArray (Array.map CommunitySet.toArray [ctx.input, CommunitySet.ofArray lit].toArray).flatten).contains c = true ↔
          ctx.input.contains c = true ∨ c ∈ lit := by
        intro c
        rw [Comm.contains_ofArray]
        simp [CommunitySet.contains]
        have := Comm.contains_ofArray lit c
        simp only [CommunitySet.contains, Array.contains_iff_mem] at this
        rw [this]
      refine ⟨fun c hc => (key c).mpr (Or.inl hc), fun c hc => ?_⟩
      rcases (key c).mp hc with h | h
      · exact Or.inl h
      · right
        have := Array.all_eq_true'.mp he c h
        simpa using this
    · cases he
  | _ => simp [okComm] at he

theorem commOk_set {o0 o : Route} {K : List Community} {r : CommunitySet} (he : Erase o = Erase o0)
    (h1 : ∀ c, o0.communities.contains c = true → r.contains c = true)
    (h2 : ∀ c, r.contains c = true → o0.communities.contains c = true ∨ c ∈ K) :
    CommOk o0 K (o.modifyBgp fun x => { x with communities := r }) := by
  rcases o with ⟨⟩; rename_i bgp _ _ _ _
  rcases o0 with ⟨⟩; rename_i bgp0 _ _ _ _
  cases bgp <;> cases bgp0 <;> simp_all [Erase, CommOk, Route.modifyBgp, Route.communities, CommunitySet.contains]

theorem mapM_some {α β : Type} [Inhabited β] {f : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
    ys = xs.map (fun x => (f x).getD default) ∧ ∀ x ∈ xs, (f x).isSome
  | [], ys, h => by simp at h; subst h; simp
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys', rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_some hys'
    refine ⟨by simp [hy, h1], ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · simp [hy]
    · exact h2 z hz

theorem mapM_isSome {α β : Type} {f : α → Option β} : ∀ {xs : List α}, (∀ x ∈ xs, (f x).isSome) →
    (xs.mapM f).isSome
  | [], _ => by simp
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (by simp))
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp (mapM_isSome (f := f) (xs := xs) fun z hz => h z (by simp [hz]))
    simp [List.mapM_cons, hy, hys]


theorem aAll_spec {c : Configuration} {O : Oracle} {K : List Community} {fuel : Nat} {stmts : Array Statement}
    (h : (aAll c O K (fuel + 1) stmts).isSome = true) :
    (∀ x ∈ stmts.toList, (aExec c O K fuel x).isSome = true) ∧
    (∀ x ∈ stmts.toList, ∀ r ∈ (aExec c O K fuel x).getD [], (r.exit || r.ret) = true →
      some r ∈ (aAll c O K (fuel + 1) stmts).getD []) ∧
    ((∀ x ∈ stmts.toList, ((aExec c O K fuel x).getD []).any contRes = true) →
      none ∈ (aAll c O K (fuel + 1) stmts).getD []) := by
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp h
  simp only [aAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hL
  obtain ⟨Rs, hRs, rfl⟩ := hL
  obtain ⟨h1, h2⟩ := mapM_some hRs
  subst h1
  simp only [aAll, hRs, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some]
  refine ⟨h2, ?_, ?_⟩
  · intro x hx r hr he
    have : some r ∈ List.flatMap (fun R => List.map some (List.filter (fun r => r.exit || r.ret) R))
        (List.map (fun x => (aExec c O K fuel x).getD default) stmts.toList) :=
      List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hx, List.mem_map_of_mem (List.mem_filter.mpr ⟨hr, he⟩)⟩
    split <;> simp_all
  · intro hall
    have : (List.map (fun x => (aExec c O K fuel x).getD default) stmts.toList).all (·.any contRes) = true := by
      simp only [List.all_map, List.all_eq_true, Function.comp_apply]; exact hall
    simp [this]

theorem aCall_spec {c : Configuration} {O : Oracle} {K : List Community} {fuel : Nat} {p : RoutingPolicy}
    (h : (aCall c O K (fuel + 1) p).isSome = true) :
    (∀ x ∈ p.statements.toList, (aExec c O K fuel x).isSome = true) ∧
    (∀ x ∈ p.statements.toList, ∀ r ∈ (aExec c O K fuel x).getD [], r.exit = true →
      r ∈ (aCall c O K (fuel + 1) p).getD []) ∧
    (∀ x ∈ p.statements.toList, ∀ r ∈ (aExec c O K fuel x).getD [], r.exit = false → r.ret = true →
      { r with ret := false } ∈ (aCall c O K (fuel + 1) p).getD []) ∧
    ((∀ x ∈ p.statements.toList, ((aExec c O K fuel x).getD []).any contRes = true) →
      { fallThrough := true, value := false } ∈ (aCall c O K (fuel + 1) p).getD []) := by
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp h
  simp only [aCall, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hL
  obtain ⟨Rs, hRs, rfl⟩ := hL
  obtain ⟨h1, h2⟩ := mapM_some hRs
  subst h1
  simp only [aCall, hRs, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some]
  refine ⟨h2, ?_, ?_, ?_⟩
  · intro x hx r hr he
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hx, List.mem_filter.mpr ⟨hr, he⟩⟩
  · intro x hx r hr he hr2
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    exact List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hx, List.mem_map_of_mem (List.mem_filter.mpr ⟨hr, by simp [he, hr2]⟩)⟩
  · intro hall
    have : (List.map (fun x => (aExec c O K fuel x).getD default) p.statements.toList).all (·.any contRes) = true := by
      simp only [List.all_map, List.all_eq_true, Function.comp_apply]; exact hall
    simp [this]

theorem ifThen_spec {c : Configuration} {O : Oracle} {K : List Community} {fuel : Nat} {g : BooleanExpr}
    {ts fs : Array Statement} (h : (aExec c O K (fuel + 1) (.ifThen g ts fs)).isSome = true) :
    (aEval c O K fuel g).isSome = true ∧ (aAll c O K fuel ts).isSome = true ∧ (aAll c O K fuel fs).isSome = true ∧
    (∀ r ∈ (aEval c O K fuel g).getD [], r.exit = true → r ∈ (aExec c O K (fuel + 1) (.ifThen g ts fs)).getD []) ∧
    (∀ r ∈ (aEval c O K fuel g).getD [], r.exit = false →
      ∀ o ∈ (aAll c O K fuel (if r.value = true then ts else fs)).getD [],
        o.getD { fallThrough := true } ∈ (aExec c O K (fuel + 1) (.ifThen g ts fs)).getD []) := by
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp h
  simp only [aExec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hL
  obtain ⟨G, hG, T, hT, F, hF, rfl⟩ := hL
  simp only [aExec, hG, hT, hF, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some,
    Option.isSome_some, true_and]
  refine ⟨fun r hr he => ?_, fun r hr he o ho => ?_⟩
  all_goals try simp only [hT, hF, Option.getD_some] at ho
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hr, he⟩))
  · cases hv : r.value
    · simp only [hv, Bool.false_eq_true, ite_false, hF, Option.getD_some] at ho
      have : G.any (fun r => !r.exit && !r.value) = true := List.any_eq_true.mpr ⟨r, hr, by simp [he, hv]⟩
      refine List.mem_append_right _ ?_
      simp only [this, ite_true, branchRes]
      exact List.mem_map_of_mem ho
    · simp only [hv, ite_true, hT, Option.getD_some] at ho
      have : G.any (fun r => !r.exit && r.value) = true := List.any_eq_true.mpr ⟨r, hr, by simp [he, hv]⟩
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      simp only [this, ite_true, branchRes]
      exact List.mem_map_of_mem ho

theorem conj_spec {c : Configuration} {O : Oracle} {K : List Community} {fuel : Nat} {es : Array BooleanExpr}
    (h : (aEval c O K (fuel + 1) (.conjunction es)).isSome = true) :
    (∀ x ∈ es.toList, (aEval c O K fuel x).isSome = true) ∧
    (∀ x ∈ es.toList, ∀ r ∈ (aEval c O K fuel x).getD [], r.exit = true →
      r ∈ (aEval c O K (fuel + 1) (.conjunction es)).getD []) ∧
    (∀ x ∈ es.toList, ∀ r ∈ (aEval c O K fuel x).getD [], r.exit = false → r.value = false →
      { r with ret := false } ∈ (aEval c O K (fuel + 1) (.conjunction es)).getD []) ∧
    ((∀ x ∈ es.toList, ((aEval c O K fuel x).getD []).any (fun r => !r.exit && r.value) = true) →
      { value := true } ∈ (aEval c O K (fuel + 1) (.conjunction es)).getD []) := by
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp h
  simp only [aEval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hL
  obtain ⟨Rs, hRs, rfl⟩ := hL
  obtain ⟨h1, h2⟩ := mapM_some hRs
  subst h1
  simp only [aEval, hRs, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some]
  refine ⟨h2, ?_, ?_, ?_⟩
  · intro x hx r hr he
    have : r ∈ List.flatMap (fun R => List.filter (·.exit) R ++
        List.map ({ · with ret := false }) (List.filter (fun r => !r.exit && !r.value) R))
        (List.map (fun x => (aEval c O K fuel x).getD default) es.toList) :=
      List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hx, List.mem_append_left _ (List.mem_filter.mpr ⟨hr, he⟩)⟩
    split <;> simp_all
  · intro x hx r hr he hv
    have : { r with ret := false } ∈ List.flatMap (fun R => List.filter (·.exit) R ++
        List.map ({ · with ret := false }) (List.filter (fun r => !r.exit && !r.value) R))
        (List.map (fun x => (aEval c O K fuel x).getD default) es.toList) :=
      List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hx, List.mem_append_right _
        (List.mem_map_of_mem (List.mem_filter.mpr ⟨hr, by simp [he, hv]⟩))⟩
    split
    · exact List.mem_cons_of_mem _ this
    · exact this
  · intro hall
    have : (List.map (fun x => (aEval c O K fuel x).getD default) es.toList).all
        (·.any fun r => !r.exit && r.value) = true := by
      simp only [List.all_map, List.all_eq_true, Function.comp_apply]; exact hall
    simp [this]

theorem disj_spec {c : Configuration} {O : Oracle} {K : List Community} {fuel : Nat} {es : Array BooleanExpr}
    (h : (aEval c O K (fuel + 1) (.disjunction es)).isSome = true) :
    (∀ x ∈ es.toList, (aEval c O K fuel x).isSome = true) ∧
    (∀ x ∈ es.toList, ∀ r ∈ (aEval c O K fuel x).getD [], r.exit = true →
      r ∈ (aEval c O K (fuel + 1) (.disjunction es)).getD []) ∧
    (∀ x ∈ es.toList, ∀ r ∈ (aEval c O K fuel x).getD [], r.exit = false → r.value = true →
      { r with ret := false } ∈ (aEval c O K (fuel + 1) (.disjunction es)).getD []) ∧
    ((∀ x ∈ es.toList, ((aEval c O K fuel x).getD []).any (fun r => !r.exit && !r.value) = true) →
      { value := false } ∈ (aEval c O K (fuel + 1) (.disjunction es)).getD []) := by
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp h
  simp only [aEval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hL
  obtain ⟨Rs, hRs, rfl⟩ := hL
  obtain ⟨h1, h2⟩ := mapM_some hRs
  subst h1
  simp only [aEval, hRs, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some]
  refine ⟨h2, ?_, ?_, ?_⟩
  · intro x hx r hr he
    have : r ∈ List.flatMap (fun R => List.filter (·.exit) R ++
        List.map ({ · with ret := false }) (List.filter (fun r => !r.exit && r.value) R))
        (List.map (fun x => (aEval c O K fuel x).getD default) es.toList) :=
      List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hx, List.mem_append_left _ (List.mem_filter.mpr ⟨hr, he⟩)⟩
    split <;> simp_all
  · intro x hx r hr he hv
    have : { r with ret := false } ∈ List.flatMap (fun R => List.filter (·.exit) R ++
        List.map ({ · with ret := false }) (List.filter (fun r => !r.exit && r.value) R))
        (List.map (fun x => (aEval c O K fuel x).getD default) es.toList) :=
      List.mem_flatMap.mpr ⟨_, List.mem_map_of_mem hx, List.mem_append_right _
        (List.mem_map_of_mem (List.mem_filter.mpr ⟨hr, by simp [he, hv]⟩))⟩
    split
    · exact List.mem_cons_of_mem _ this
    · exact this
  · intro hall
    have : (List.map (fun x => (aEval c O K fuel x).getD default) es.toList).all
        (·.any fun r => !r.exit && !r.value) = true := by
      simp only [List.all_map, List.all_eq_true, Function.comp_apply]; exact hall
    simp [this]

set_option maxHeartbeats 4000000 in
theorem sound (ctx0 : Context) (o0 : Route) (K : List Community) (O : Oracle) (hO : OracleOk O ctx0)
    (hU : ctx0.useOutputAttributes = false) (hB : ctx0.outputKind = .bgp)
    (hC : ctx0.original.communities = o0.communities) : ∀ fuel,
    (∀ stmts, ⦃fun ctx s => ⌜Fr ctx0 o0 K ctx s ∧ (aAll ctx0.config O K fuel stmts).isSome⌝⦄
      execAll fuel stmts
      ⦃⇓? res ctx s => ⌜Fr ctx0 o0 K ctx s ∧ res ∈ (aAll ctx0.config O K fuel stmts).getD []⌝⦄) ∧
    (∀ p, ⦃fun ctx s => ⌜Fr ctx0 o0 K ctx s ∧ (aCall ctx0.config O K fuel p).isSome⌝⦄
      callPolicy fuel p
      ⦃⇓? r ctx s => ⌜Fr ctx0 o0 K ctx s ∧ r ∈ (aCall ctx0.config O K fuel p).getD []⌝⦄) ∧
    (∀ st, ⦃fun ctx s => ⌜Fr ctx0 o0 K ctx s ∧ (aExec ctx0.config O K fuel st).isSome⌝⦄
      exec fuel st
      ⦃⇓? r ctx s => ⌜Fr ctx0 o0 K ctx s ∧ r ∈ (aExec ctx0.config O K fuel st).getD []⌝⦄) ∧
    (∀ e, ⦃fun ctx s => ⌜Fr ctx0 o0 K ctx s ∧ (aEval ctx0.config O K fuel e).isSome⌝⦄
      eval fuel e
      ⦃⇓? r ctx s => ⌜Fr ctx0 o0 K ctx s ∧ r ∈ (aEval ctx0.config O K fuel e).getD []⌝⦄) := by
  have hLift : ∀ {α : Type} (x : EvalM α), ⦃fun ctx s => ⌜Fr ctx0 o0 K ctx s⌝⦄ liftEval x
      ⦃⇓? a ctx s => ⌜Fr ctx0 o0 K ctx s ∧ x = .ok a⌝⦄ := by
    intro α x
    mvcgen [liftEval]
    rename_i h
    cases x with
    | ok a =>
      show (wp⟦(pure a : Except String α)⟧ _).down
      simp [WP.pure]; exact h
    | error e =>
      show (wp⟦(throw e : Except String α)⟧ _).down
      simp; exact True.intro
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;>
      mvcgen [execAll, callPolicy, exec, eval] <;> simp_all [aAll, aCall, aExec, aEval]
  | succ fuel ih =>
    obtain ⟨hAll, hCall, hExec, hEval⟩ := ih
    refine ⟨fun stmts => ?_, fun p => ?_, fun st => ?_, fun e => ?_⟩
    · mvcgen [execAll, hExec]
      invariants
      · Invariant.withEarlyReturnNewDo
          (onContinue := fun cur _ ctx s => ⌜Fr ctx0 o0 K ctx s ∧ (aAll ctx0.config O K (fuel + 1) stmts).isSome = true ∧
            ∀ x ∈ cur.prefix, ((aExec ctx0.config O K fuel x).getD []).any contRes = true⌝)
          (onReturn := fun r _ ctx s => ⌜Fr ctx0 o0 K ctx s ∧ r ∈ (aAll ctx0.config O K (fuel + 1) stmts).getD []⌝)
          (onExcept := ExceptConds.true)
      all_goals clear hAll hCall hExec hEval hLift
      all_goals simp_all
      case vc1.step.pre =>
        rename_i _ _ hpre _ _ _ hcur _ _ _ _
        exact (aAll_spec hpre.2).1 _ (by rw [hcur]; simp)
      case vc2.step.post.success.isTrue =>
        rename_i _ _ hpre _ _ _ hcur _ _ _ r _ _ _ hr hmem
        exact (aAll_spec hpre.2).2.1 _ (by rw [hcur]; simp) r hmem.2 (by simpa using hr)
      case vc3.step.post.success.isFalse =>
        rename_i _ _ _ _ _ _ _ _ _ _ r _ _ hinv hr hmem
        intro x hx
        rcases hx with hx | rfl
        · exact hinv.2.2 x hx
        · exact ⟨r, hmem.2, by simp [contRes, hr.1, hr.2]⟩
      case vc7.succ.refine_1.post.success.h_2 =>
        rename_i _ _ hpre _ _ _ _ h
        exact (aAll_spec hpre.2).2.2 (fun x hx => List.any_eq_true.mpr (h.2 x (Array.mem_toList_iff.mp hx)))
    · mvcgen [callPolicy, hExec]
      invariants
      · Invariant.withEarlyReturnNewDo
          (onContinue := fun cur _ ctx s => ⌜Fr ctx0 o0 K ctx s ∧ (aCall ctx0.config O K (fuel + 1) p).isSome = true ∧
            ∀ x ∈ cur.prefix, ((aExec ctx0.config O K fuel x).getD []).any contRes = true⌝)
          (onReturn := fun r _ ctx s => ⌜Fr ctx0 o0 K ctx s ∧ r ∈ (aCall ctx0.config O K (fuel + 1) p).getD []⌝)
          (onExcept := ExceptConds.true)
      all_goals clear hAll hCall hExec hEval hLift
      all_goals simp_all
      case vc1.step.pre =>
        rename_i _ _ hpre _ _ _ hcur _ _ _ _
        exact (aCall_spec hpre.2).1 _ (by rw [hcur]; simp)
      case vc2.step.post.success.isTrue =>
        rename_i _ _ hpre _ _ _ hcur _ _ _ r _ _ _ hr hmem
        exact (aCall_spec hpre.2).2.1 _ (by rw [hcur]; simp) r hmem.2 hr
      case vc3.step.post.success.isFalse.isTrue =>
        rename_i _ _ hpre _ _ _ hcur _ _ _ r _ _ _ he hr hmem
        have := (aCall_spec hpre.2).2.2.1 _ (by rw [hcur]; simp) r hmem.2 he hr
        rcases r with ⟨⟩; simp_all
      case vc4.step.post.success.isFalse.isFalse =>
        rename_i _ _ _ _ _ _ _ _ _ _ r _ _ hinv he hr hmem
        intro x hx
        rcases hx with hx | rfl
        · exact hinv.2.2 x hx
        · exact ⟨r, hmem.2, by simp [contRes, he, hr]⟩
      case vc8.succ.refine_2.post.success.h_2 =>
        rename_i _ _ hpre _ _ _ _ h
        rw [h.1.2.1]
        exact (aCall_spec hpre.2).2.2.2 (fun x hx => List.any_eq_true.mpr (h.2 x (Array.mem_toList_iff.mp hx)))
    · cases st
      case static t =>
        clear hAll hCall hExec hEval hLift
        cases t <;> mvcgen [exec, staticStatement, startWritingIntermediate] <;> simp_all [aExec, staticRes, Fr]
      case ifThen g ts fs =>
        mvcgen [exec, hEval, hAll]
        all_goals clear hAll hCall hExec hEval hLift
        all_goals simp_all
        case vc1.pre => rename_i h; exact (ifThen_spec h.2).1
        case vc2.post.success.isTrue =>
          rename_i _ _ hpre r he _ _ hmem
          exact (ifThen_spec hpre.2).2.2.2.1 r hmem.2 he
        case vc3.post.success.isFalse.pre =>
          rename_i _ _ hpre r _ _ _ _
          have := ifThen_spec hpre.2
          split
          · exact this.2.1
          · exact this.2.2.1
        case vc4.post.success.isFalse.post.success.h_1 =>
          rename_i _ _ hpre r _ _ _ r2 _ _ he hmem0 _ hmem
          exact (ifThen_spec hpre.2).2.2.2.2 r hmem0.2 he _ hmem.2
        case vc5.post.success.isFalse.post.success.h_2 =>
          rename_i _ _ hpre r _ _ _ _ _ he hmem0 _ hmem
          exact (ifThen_spec hpre.2).2.2.2.2 r hmem0.2 he _ hmem.2
      case call name =>
        mvcgen [exec, hCall, lookupPolicy]
        all_goals clear hAll hCall hExec hEval hLift
        case vc2.h_2.pre =>
          rename_i _ _ hpre p hp _ _
          have h2 := hpre.2
          rw [hpre.1.1] at hp
          simp only [aExec, hp] at h2
          refine ⟨by simp_all +zetaDelta [Fr], ?_⟩
          cases hA : aCall ctx0.config O K fuel p <;> simp_all
        all_goals simp_all +zetaDelta [Fr, aExec]
        case vc3.h_2.post.success =>
          rename_i h p _ _ r _ _ _ hp hm
          cases hA : aCall ctx0.config O K fuel p <;> simp_all
          exact ⟨r, hm.2, by simp⟩
      case traceable inner =>
        mvcgen [exec, hAll]
        all_goals clear hAll hCall hExec hEval hLift
        all_goals simp_all +zetaDelta [Fr, aExec, branchRes]
        all_goals cases hA : aAll ctx0.config O K fuel inner <;> simp_all
        all_goals rename_i hm; exact ⟨_, hm.2, rfl⟩
      case setLocalPreference e =>
        clear hAll hCall hExec hEval hLift
        cases e <;> mvcgen [exec, write, writeBgp, evalLong] <;> simp_all +zetaDelta [Fr, aExec]
      case setMetric e =>
        clear hAll hCall hExec hEval hLift
        cases e <;> mvcgen [exec, write, writeBgp, evalLong] <;> simp_all +zetaDelta [Fr, aExec]
      case setCommunities e =>
        clear hAll hCall hExec hEval
        mvcgen [exec, write, writeBgp, hLift, communityContext, readCommunities, intermediate]
        all_goals simp_all +zetaDelta [Fr, aExec]
        have h := ‹_ ∧ CommunitySetExpr.eval _ policyFuel e = Except.ok _›
        have := eval_okComm (‹_ ∧ okComm K e = true›).2 _ h.2
        exact commOk_set h.1.2.2.2.2.2.2.1 this.1 this.2
      case comment =>
        clear hAll hCall hExec hEval hLift
        mvcgen [exec] <;> simp_all [aExec]
      all_goals
        intro ctx s h
        have h2 := h.2
        simp [aExec] at h2
    · cases e
      case static t =>
        clear hAll hCall hExec hEval hLift
        cases t <;> mvcgen [eval] <;> simp_all [aEval]
      case conjunction es =>
        mvcgen [eval, hEval]
        invariants
        · Invariant.withEarlyReturnNewDo
            (onContinue := fun cur _ ctx s => ⌜Fr ctx0 o0 K ctx s ∧ (aEval ctx0.config O K (fuel + 1) (.conjunction es)).isSome = true ∧
              ∀ x ∈ cur.prefix, ((aEval ctx0.config O K fuel x).getD []).any (fun r => !r.exit && r.value) = true⌝)
            (onReturn := fun r _ ctx s => ⌜Fr ctx0 o0 K ctx s ∧ r ∈ (aEval ctx0.config O K (fuel + 1) (.conjunction es)).getD []⌝)
            (onExcept := ExceptConds.true)
        all_goals clear hAll hCall hExec hEval hLift
        all_goals simp_all
        case vc1.step.pre =>
          rename_i _ _ hpre _ _ _ hcur _ _ _ _
          exact (conj_spec hpre.2).1 _ (by rw [hcur]; simp)
        case vc2.step.post.success.isTrue =>
          rename_i _ _ hpre _ _ _ hcur _ _ _ r _ _ _ hr hmem
          exact (conj_spec hpre.2).2.1 _ (by rw [hcur]; simp) r hmem.2 hr
        case vc3.step.post.success.isFalse.isTrue =>
          rename_i _ _ hpre _ _ _ hcur _ _ _ r _ _ _ he hv hmem
          have := (conj_spec hpre.2).2.2.1 _ (by rw [hcur]; simp) r hmem.2 he hv
          rcases r with ⟨⟩; simp_all
        case vc4.step.post.success.isFalse.isFalse =>
          rename_i _ _ _ _ _ _ _ _ _ _ r _ _ hinv he hv hmem
          intro x hx
          rcases hx with hx | rfl
          · exact hinv.2.2 x hx
          · exact ⟨r, hmem.2, he, hv⟩
        case vc8.post.success.h_2 =>
          rename_i _ _ hpre _ _ _ _ h
          refine (conj_spec hpre.2).2.2.2 (fun x hx => ?_)
          obtain ⟨y, hy, h1, h2⟩ := h.2 x (Array.mem_toList_iff.mp hx)
          exact List.any_eq_true.mpr ⟨y, hy, by simp [h1, h2]⟩
      case disjunction es =>
        mvcgen [eval, hEval]
        invariants
        · Invariant.withEarlyReturnNewDo
            (onContinue := fun cur _ ctx s => ⌜Fr ctx0 o0 K ctx s ∧ (aEval ctx0.config O K (fuel + 1) (.disjunction es)).isSome = true ∧
              ∀ x ∈ cur.prefix, ((aEval ctx0.config O K fuel x).getD []).any (fun r => !r.exit && !r.value) = true⌝)
            (onReturn := fun r _ ctx s => ⌜Fr ctx0 o0 K ctx s ∧ r ∈ (aEval ctx0.config O K (fuel + 1) (.disjunction es)).getD []⌝)
            (onExcept := ExceptConds.true)
        all_goals clear hAll hCall hExec hEval hLift
        all_goals simp_all
        case vc1.step.pre =>
          rename_i _ _ hpre _ _ _ hcur _ _ _ _
          exact (disj_spec hpre.2).1 _ (by rw [hcur]; simp)
        case vc2.step.post.success.isTrue =>
          rename_i _ _ hpre _ _ _ hcur _ _ _ r _ _ _ hr hmem
          exact (disj_spec hpre.2).2.1 _ (by rw [hcur]; simp) r hmem.2 hr
        case vc3.step.post.success.isFalse.isTrue =>
          rename_i _ _ hpre _ _ _ hcur _ _ _ r _ _ _ he hv hmem
          have := (disj_spec hpre.2).2.2.1 _ (by rw [hcur]; simp) r hmem.2 he hv
          rcases r with ⟨⟩; simp_all
        case vc4.step.post.success.isFalse.isFalse =>
          rename_i _ _ _ _ _ _ _ _ _ _ r _ _ hinv he hv hmem
          intro x hx
          rcases hx with hx | rfl
          · exact hinv.2.2 x hx
          · exact ⟨r, hmem.2, he, hv⟩
        case vc8.post.success.h_2 =>
          rename_i _ _ hpre _ _ _ _ h
          refine (disj_spec hpre.2).2.2.2 (fun x hx => ?_)
          obtain ⟨y, hy, h1, h2⟩ := h.2 x (Array.mem_toList_iff.mp hx)
          exact List.any_eq_true.mpr ⟨y, hy, by simp [h1, h2]⟩
      case call name =>
        mvcgen [eval, hCall, lookupPolicy]
        all_goals clear hAll hCall hExec hEval hLift
        case vc2.h_2.pre =>
          rename_i _ _ hpre p hp _
          have h2 := hpre.2
          rw [hpre.1.1] at hp
          simp only [aEval, hp] at h2
          refine ⟨by simp_all +zetaDelta [Fr], ?_⟩
          cases hA : aCall ctx0.config O K fuel p <;> simp_all
        all_goals simp_all +zetaDelta [Fr, aEval]
        case vc3.h_2.post.success =>
          rename_i _ _ p _ r _ _ _ hp hm
          cases hA : aCall ctx0.config O K fuel p <;> simp_all
          exact ⟨r, hm.2, by simp⟩
      case not e =>
        mvcgen [eval, hEval]
        all_goals clear hAll hCall hExec hEval hLift
        all_goals simp_all +zetaDelta [Fr, aEval]
        all_goals cases hA : aEval ctx0.config O K fuel e <;> simp_all
        rename_i hm; exact ⟨_, hm.2, rfl⟩
      case legacyMatchAsPath n =>
        mvcgen [eval, hLift]
        all_goals clear hAll hCall hExec hEval hLift
        all_goals simp_all +zetaDelta [Fr, aEval]
        all_goals cases hq : O.asPath n
        all_goals try simp [atomRes]
        all_goals rename_i b
        all_goals obtain ⟨l, hl, hpl⟩ := hO.1 n b hq
        all_goals simp_all
      case matchCommunities se me =>
        cases se <;> cases me <;> (try (intro ctx s h; have h2 := h.2; simp [aEval] at h2; done))
        mvcgen [eval, hLift, communityContext, readCommunities, intermediate]
        all_goals clear hAll hCall hExec hEval hLift
        all_goals simp_all +zetaDelta [Fr, aEval]
        rename_i n _ _ r1 _ _ r _ _ _ _ h1 h2
        have e1 : CommunitySetExpr.eval { config := ctx0.config, input := o0.communities } policyFuel
            CommunitySetExpr.input = .ok o0.communities := rfl
        rw [e1] at h1
        have hr1 : r1 = o0.communities := by
          have := h1.2; simp only [Except.ok.injEq] at this; exact this.symm
        subst hr1
        cases hq : O.comm n with
        | none => cases r <;> simp [atomRes]
        | some b =>
          have := hO.2.1 n b hq
          rw [hC, h2.2] at this
          simp only [Except.ok.injEq] at this
          simp [atomRes, this]
      case matchPrefixSet ps =>
        cases ps
        · intro ctx s h; have h2 := h.2; simp [aEval] at h2
        mvcgen [eval]
        all_goals clear hAll hCall hExec hEval hLift
        all_goals simp_all +zetaDelta [Fr, aEval]
        all_goals rename_i n _ _ _ _ _ hf
        all_goals cases hq : O.pfx n
        all_goals try (simp [atomRes]; done)
        all_goals try (rename_i b; obtain ⟨l, hl, hpl⟩ := hO.2.2 n b hq; simp_all [atomRes]; done)
      all_goals
        intro ctx s h
        have h2 := h.2
        simp [aEval] at h2

end FatTree.Paths.K4.Ana

namespace FatTree.Paths.K4.Ana
open LeanBatfish LeanBatfish.Policy

/-- **What the analysis says of a run of `process`.** -/
theorem process_res {ctx : Context} {pol : RoutingPolicy} {out : Route} {o : Outcome} {O : Oracle}
    {K : List Community} (hA : (aCall ctx.config O K policyFuel pol).isSome = true) (hO : OracleOk O ctx)
    (hU : ctx.useOutputAttributes = false) (hB : ctx.outputKind = .bgp)
    (hC : ctx.original.communities = out.communities) (h : process ctx pol out = .ok o) :
    ∃ r ∈ (aCall ctx.config O K policyFuel pol).getD [], o.accepted = r.value ∧
      Erase o.output = Erase out ∧ CommOk out K o.output := by
  simp only [process, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i res hres
    cases h
    have := triple_result ((sound ctx out K O hO hU hB hC policyFuel).2.1 pol)
      (P := fun ctx' s => Fr ctx out K ctx' s ∧ (aCall ctx.config O K policyFuel pol).isSome = true)
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun c h => h, fun c h => Or.inl h⟩, hA⟩ hres
    obtain ⟨⟨_, _, _, _, _, hsup, he, hc⟩, hmem⟩ := this
    exact ⟨_, hmem, by simp [hsup], he, hc⟩

end FatTree.Paths.K4.Ana
