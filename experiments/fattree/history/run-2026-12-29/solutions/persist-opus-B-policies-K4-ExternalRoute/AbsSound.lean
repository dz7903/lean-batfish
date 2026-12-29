import experiments.fattree.runs.trial.Absint

/-!
# The abstract evaluator is sound

The concrete evaluation of a statement or expression that `aexec`/`aeval` analyze succeeds, with
one of the outcomes they list, and changes nothing but the output's local preference, metric and
communities (`Rel`).
-/

namespace Trial

open LeanBatfish LeanBatfish.Policy

/-! ## Monadic steps -/

theorem bind_ok {α β : Type} (x : PolicyM α) (g : α → PolicyM β) (ctx : Context) (s s1 : State) (a : α)
    (h : x ctx s = .ok (a, s1)) : (x >>= g) ctx s = g a ctx s1 := by
  show (do let (a, s) ← x ctx s; g a ctx s) = _
  rw [h]; rfl

theorem pure_ok {α : Type} (a : α) (ctx : Context) (s : State) :
    (pure a : PolicyM α) ctx s = .ok (a, s) := rfl

/-! ## Loops -/

theorem execAll_cons (fuel : Nat) (st : Statement) (sts : List Statement) :
    execAll (fuel+1) ⟨st :: sts⟩ = (do
      let r ← exec fuel st
      if r.exit || r.ret then pure (some r) else execAll (fuel+1) ⟨sts⟩) := by
  simp only [execAll]
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  simp only [List.forIn_cons, bind_assoc]
  congr 1; funext r
  split <;> simp

theorem execAll_nil (fuel : Nat) : execAll (fuel+1) ⟨[]⟩ = pure none := by
  simp only [execAll]
  rw [← Array.forIn_toList]
  simp

theorem callPolicy_cons (fuel : Nat) (name : String) (st : Statement) (sts : List Statement) :
    callPolicy (fuel+1) ⟨name, ⟨st :: sts⟩⟩ = (do
      let r ← exec fuel st
      if r.exit then pure r else if r.ret then pure { r with ret := false }
      else callPolicy (fuel+1) ⟨name, ⟨sts⟩⟩) := by
  simp only [callPolicy]
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  simp only [List.forIn_cons, bind_assoc]
  congr 1; funext r
  split
  · simp
  · split <;> simp

theorem callPolicy_nil (fuel : Nat) (name : String) :
    callPolicy (fuel+1) ⟨name, ⟨[]⟩⟩ =
      (do return { fallThrough := true, value := (← get).defaultAction }) := by
  simp only [callPolicy]
  rw [← Array.forIn_toList]
  simp

theorem conj_cons (fuel : Nat) (e : BooleanExpr) (es : List BooleanExpr) :
    eval (fuel+1) (.conjunction ⟨e :: es⟩) = (do
      let r ← eval fuel e
      if r.exit then pure r else if !r.value then pure { r with ret := false }
      else eval (fuel+1) (.conjunction ⟨es⟩)) := by
  simp only [eval]
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  simp only [List.forIn_cons, bind_assoc]
  congr 1; funext r
  split
  · simp
  · split <;> simp

theorem conj_nil (fuel : Nat) : eval (fuel+1) (.conjunction ⟨[]⟩) = pure { value := true } := by
  simp only [eval]
  rw [← Array.forIn_toList]
  simp

theorem disj_cons (fuel : Nat) (e : BooleanExpr) (es : List BooleanExpr) :
    eval (fuel+1) (.disjunction ⟨e :: es⟩) = (do
      let r ← eval fuel e
      if r.exit then pure r else if r.value then pure { r with ret := false }
      else eval (fuel+1) (.disjunction ⟨es⟩)) := by
  simp only [eval]
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  simp only [List.forIn_cons, bind_assoc]
  congr 1; funext r
  split
  · simp
  · split <;> simp

theorem disj_nil (fuel : Nat) : eval (fuel+1) (.disjunction ⟨[]⟩) = pure { value := false } := by
  simp only [eval]
  rw [← Array.forIn_toList]
  simp

/-! ## What is preserved -/

/-- The output without the attributes the fragment writes. -/
def strip (r : Route) : Route :=
  { r with metric := 0, bgp := r.bgp.map fun b => { b with localPreference := 0, communities := {} } }

/-- The communities after `set community additive L`, on original route `o`. -/
def addC (o : Route) (L : Array Community) : CommunitySet :=
  CommunitySet.ofArray (#[] ++ o.communities.toArray ++ (CommunitySet.ofArray L).toArray)

def commsAfter (o : Route) (out : Route) : Added → CommunitySet
  | none => out.communities
  | some L => addC o L

/-- The state `s'` differs from `s` only in the output's local preference, metric and communities,
which are as `a` says. -/
def Rel (o : Route) (s s' : State) (a : Added) : Prop :=
  { s' with output := s.output } = s ∧ strip s'.output = strip s.output ∧
    commsAfter o s.output a = s'.output.communities

def Plain (s : State) : Prop :=
  s.readFromIntermediate = false ∧ s.writeToIntermediate = false ∧ s.defaultAction = false ∧
    s.localDefaultAction = false ∧ s.output.bgp.isSome = true

/-- The context matches what is known of the original route. -/
def Cons (V : Val) (c : Configuration) (ctx : Context) : Prop :=
  ctx.config = c ∧ ctx.useOutputAttributes = false ∧ ctx.outputKind = .bgp ∧
  (∀ n l b, c.routeFilterLists.find? n = some l → V.pl n = some b → l.permits ctx.original.network = b) ∧
  (∀ n l b, c.asPathAccessLists.find? n = some l → V.asp n = some b →
    l.permits ctx.original.asPath = .ok b) ∧
  (∀ cm b, V.comm cm = some b → ctx.original.communities.contains cm = b)

theorem rel_refl (o : Route) (s : State) : Rel o s s none := ⟨rfl, rfl, rfl⟩

theorem rel_trans {o : Route} {s s1 s2 : State} {a1 a2 : Added} (h1 : Rel o s s1 a1)
    (h2 : Rel o s1 s2 a2) : Rel o s s2 (a2.or a1) := by
  obtain ⟨f1, p1, c1⟩ := h1
  obtain ⟨f2, p2, c2⟩ := h2
  refine ⟨?_, p2.trans p1, ?_⟩
  · rw [← f1]; rw [← f2]
  · cases a2 with
    | none => simp only [Option.none_or]; rw [c1]; exact c2
    | some L => exact c2

theorem rel_out {o : Route} {s s' : State} {a : Added} (h : Rel o s s' a) :
    s' = { s with output := s'.output } := by
  obtain ⟨f, _, _⟩ := h
  rw [← f]

theorem plain_of_rel {o : Route} {s s' : State} {a : Added} (h : Rel o s s' a) (hp : Plain s) :
    Plain s' := by
  have e := rel_out h
  obtain ⟨_, hs, _⟩ := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := hp
  rw [e]
  refine ⟨h1, h2, h3, h4, ?_⟩
  have : (strip s'.output).bgp.isSome = (strip s.output).bgp.isSome := by rw [hs]
  simpa [strip] using this.trans (by simpa [strip] using h5)


end Trial

namespace Trial

open LeanBatfish LeanBatfish.Policy

def ExecOk (V : Val) (c : Configuration) (f : Nat) : Prop :=
  ∀ st outs, aexec V c f st = some outs → ∀ ctx s, Cons V c ctx → Plain s →
    ∃ r s' a, (r, a) ∈ outs ∧ exec f st ctx s = .ok (r, s') ∧ Rel ctx.original s s' a

def EvalOk (V : Val) (c : Configuration) (f : Nat) : Prop :=
  ∀ e outs, aeval V c f e = some outs → ∀ ctx s, Cons V c ctx → Plain s →
    ∃ r s' a, (r, a) ∈ outs ∧ eval f e ctx s = .ok (r, s') ∧ Rel ctx.original s s' a

theorem seqAll_ok {V : Val} {c : Configuration} {f : Nat} (hf : ExecOk V c f) :
    ∀ (sts : List Statement) outs, seqAll (aexec V c f) sts = some outs → ∀ ctx s, Cons V c ctx → Plain s →
      ∃ r s' a, (r, a) ∈ outs ∧ execAll (f+1) ⟨sts⟩ ctx s = .ok (r, s') ∧ Rel ctx.original s s' a := by
  intro sts
  induction sts with
  | nil =>
    intro outs h ctx s _ _
    simp only [seqAll, Option.some.injEq] at h
    subst h
    exact ⟨none, s, none, by simp, by rw [execAll_nil]; rfl, rel_refl _ _⟩
  | cons st sts ih =>
    intro outs h ctx s hc hp
    simp only [seqAll, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨o1, h1, rest, h2, rfl⟩ := h
    obtain ⟨r1, s1, a1, hm1, he1, hr1⟩ := hf st o1 h1 ctx s hc hp
    rw [execAll_cons, bind_ok _ _ _ _ _ _ he1]
    by_cases hx : (r1.exit || r1.ret) = true
    · refine ⟨some r1, s1, a1, ?_, by simp [hx]; rfl, hr1⟩
      exact List.mem_flatMap.mpr ⟨(r1, a1), hm1, by simp [hx]⟩
    · obtain ⟨r2, s2, a2, hm2, he2, hr2⟩ := ih rest h2 ctx s1 hc (plain_of_rel hr1 hp)
      refine ⟨r2, s2, a2.or a1, ?_, by simp [hx, he2], rel_trans hr1 hr2⟩
      exact List.mem_flatMap.mpr ⟨(r1, a1), hm1, by simp [hx]; exact ⟨r2, a2, hm2, rfl, rfl⟩⟩

theorem seqCall_ok {V : Val} {c : Configuration} {f : Nat} (hf : ExecOk V c f) (name : String) :
    ∀ (sts : List Statement) outs, seqCall (aexec V c f) sts = some outs → ∀ ctx s, Cons V c ctx → Plain s →
      ∃ r s' a, (r, a) ∈ outs ∧ callPolicy (f+1) ⟨name, ⟨sts⟩⟩ ctx s = .ok (r, s') ∧
        Rel ctx.original s s' a := by
  intro sts
  induction sts with
  | nil =>
    intro outs h ctx s _ hp
    simp only [seqCall, Option.some.injEq] at h
    subst h
    refine ⟨{ fallThrough := true, value := false }, s, none, by simp, ?_, rel_refl _ _⟩
    rw [callPolicy_nil]
    show (Except.ok (({ fallThrough := true, value := s.defaultAction } : Result), s) : Except String (Result × State)) = _
    rw [hp.2.2.1]
  | cons st sts ih =>
    intro outs h ctx s hc hp
    simp only [seqCall, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨o1, h1, rest, h2, rfl⟩ := h
    obtain ⟨r1, s1, a1, hm1, he1, hr1⟩ := hf st o1 h1 ctx s hc hp
    rw [callPolicy_cons, bind_ok _ _ _ _ _ _ he1]
    by_cases hx : r1.exit = true
    · refine ⟨r1, s1, a1, ?_, by simp [hx]; rfl, hr1⟩
      exact List.mem_flatMap.mpr ⟨(r1, a1), hm1, by simp [hx]⟩
    by_cases hy : r1.ret = true
    · refine ⟨{ r1 with ret := false }, s1, a1, ?_, by simp [hx, hy]; rfl, hr1⟩
      exact List.mem_flatMap.mpr ⟨(r1, a1), hm1, by simp [hx, hy]⟩
    · obtain ⟨r2, s2, a2, hm2, he2, hr2⟩ := ih rest h2 ctx s1 hc (plain_of_rel hr1 hp)
      refine ⟨r2, s2, a2.or a1, ?_, by simp [hx, hy, he2], rel_trans hr1 hr2⟩
      exact List.mem_flatMap.mpr ⟨(r1, a1), hm1, by simp [hx, hy]; exact ⟨r2, a2, hm2, rfl, rfl⟩⟩

end Trial

namespace Trial

open LeanBatfish LeanBatfish.Policy

theorem seqConj_ok {V : Val} {c : Configuration} {f : Nat} (hf : EvalOk V c f) :
    ∀ (es : List BooleanExpr) outs, seqConj (aeval V c f) es = some outs → ∀ ctx s, Cons V c ctx → Plain s →
      ∃ r s' a, (r, a) ∈ outs ∧ eval (f+1) (.conjunction ⟨es⟩) ctx s = .ok (r, s') ∧
        Rel ctx.original s s' a := by
  intro es
  induction es with
  | nil =>
    intro outs h ctx s _ _
    simp only [seqConj, Option.some.injEq] at h
    subst h
    exact ⟨{ value := true }, s, none, by simp, by rw [conj_nil]; rfl, rel_refl _ _⟩
  | cons e es ih =>
    intro outs h ctx s hc hp
    simp only [seqConj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨o1, h1, rest, h2, rfl⟩ := h
    obtain ⟨r1, s1, a1, hm1, he1, hr1⟩ := hf e o1 h1 ctx s hc hp
    rw [conj_cons, bind_ok _ _ _ _ _ _ he1]
    by_cases hx : r1.exit = true
    · refine ⟨r1, s1, a1, ?_, by simp [hx]; rfl, hr1⟩
      exact List.mem_flatMap.mpr ⟨(r1, a1), hm1, by simp [hx]⟩
    by_cases hy : r1.value = false
    · refine ⟨{ r1 with ret := false }, s1, a1, ?_, by simp [hx, hy]; rfl, hr1⟩
      exact List.mem_flatMap.mpr ⟨(r1, a1), hm1, by simp [hx, hy]⟩
    · obtain ⟨r2, s2, a2, hm2, he2, hr2⟩ := ih rest h2 ctx s1 hc (plain_of_rel hr1 hp)
      refine ⟨r2, s2, a2.or a1, ?_, by simp [hx, hy, he2], rel_trans hr1 hr2⟩
      exact List.mem_flatMap.mpr ⟨(r1, a1), hm1, by simp [hx, hy]; exact ⟨r2, a2, hm2, rfl, rfl⟩⟩

theorem seqDisj_ok {V : Val} {c : Configuration} {f : Nat} (hf : EvalOk V c f) :
    ∀ (es : List BooleanExpr) outs, seqDisj (aeval V c f) es = some outs → ∀ ctx s, Cons V c ctx → Plain s →
      ∃ r s' a, (r, a) ∈ outs ∧ eval (f+1) (.disjunction ⟨es⟩) ctx s = .ok (r, s') ∧
        Rel ctx.original s s' a := by
  intro es
  induction es with
  | nil =>
    intro outs h ctx s _ _
    simp only [seqDisj, Option.some.injEq] at h
    subst h
    exact ⟨{ value := false }, s, none, by simp, by rw [disj_nil]; rfl, rel_refl _ _⟩
  | cons e es ih =>
    intro outs h ctx s hc hp
    simp only [seqDisj, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨o1, h1, rest, h2, rfl⟩ := h
    obtain ⟨r1, s1, a1, hm1, he1, hr1⟩ := hf e o1 h1 ctx s hc hp
    rw [disj_cons, bind_ok _ _ _ _ _ _ he1]
    by_cases hx : r1.exit = true
    · refine ⟨r1, s1, a1, ?_, by simp [hx]; rfl, hr1⟩
      exact List.mem_flatMap.mpr ⟨(r1, a1), hm1, by simp [hx]⟩
    by_cases hy : r1.value = true
    · refine ⟨{ r1 with ret := false }, s1, a1, ?_, by simp [hx, hy]; rfl, hr1⟩
      exact List.mem_flatMap.mpr ⟨(r1, a1), hm1, by simp [hx, hy]⟩
    · obtain ⟨r2, s2, a2, hm2, he2, hr2⟩ := ih rest h2 ctx s1 hc (plain_of_rel hr1 hp)
      refine ⟨r2, s2, a2.or a1, ?_, by simp [hx, hy, he2], rel_trans hr1 hr2⟩
      exact List.mem_flatMap.mpr ⟨(r1, a1), hm1, by simp [hx, hy]; exact ⟨r2, a2, hm2, rfl, rfl⟩⟩

end Trial

namespace Trial

open LeanBatfish LeanBatfish.Policy

@[simp] theorem read_bind {β : Type} (g : Context → PolicyM β) (ctx : Context) (s : State) :
    (read >>= g) ctx s = g ctx ctx s := rfl
@[simp] theorem modify_bind {β : Type} (f : State → State) (g : Unit → PolicyM β) (ctx : Context) (s : State) :
    (modify f >>= g) ctx s = g () ctx (f s) := rfl
@[simp] theorem get_bind {β : Type} (g : State → PolicyM β) (ctx : Context) (s : State) :
    (get >>= g) ctx s = g s ctx s := rfl
@[simp] theorem liftEval_bind {α β : Type} (a : α) (g : α → PolicyM β) (ctx : Context) (s : State) :
    (liftEval (.ok a) >>= g) ctx s = g a ctx s := rfl
@[simp] theorem pure_run {α : Type} (a : α) (ctx : Context) (s : State) :
    (pure a : PolicyM α) ctx s = .ok (a, s) := rfl
theorem input_eval (cc : CommunityContext) (fuel : Nat) : CommunitySetExpr.eval cc (fuel+1) .input = .ok cc.input := by
  rw [CommunitySetExpr.eval]; rfl
theorem ref_eval (cc : CommunityContext) (fuel : Nat) (n : String) (e : CommunitySetMatchExpr) (set : CommunitySet)
    (h : cc.config.communitySetMatchExprs.find? n = some e) :
    CommunitySetMatchExpr.eval cc (fuel+1) (.reference n) set = e.eval cc fuel set := by
  rw [CommunitySetMatchExpr.eval]; simp [h]
theorem eval_comm (f : Nat) (ctx : Context) (s : State) (n : String) (e : CommunitySetMatchExpr) (b : Bool)
    (hl : ctx.config.communitySetMatchExprs.find? n = some e)
    (he : e.eval { config := ctx.config, input := ctx.original.communities } 255 ctx.original.communities = .ok b)
    (hu : ctx.useOutputAttributes = false) (hr : s.readFromIntermediate = false) :
    eval (f+1) (.matchCommunities .input (.reference n)) ctx s = .ok ({ value := b }, s) := by
  simp only [eval, communityContext, readCommunities, read_bind, get_bind, hu, hr, Bool.false_eq_true, Bool.false_and, ite_false, bind_assoc, pure_bind]
  simp only [show policyFuel = 255 + 1 from rfl, input_eval, liftEval_bind]
  rw [ref_eval _ _ _ _ _ hl, he]
  rfl
theorem anyM_eq_pure (arr : Array Community) (cm : Community) :
    arr.anyM (m := EvalM) (fun c => pure (c == cm)) = .ok (arr.contains cm) := by
  rw [Array.anyM_pure]
  show Except.ok _ = Except.ok _
  congr 1
  rw [Bool.eq_iff_iff, Array.any_eq_true, Array.contains_iff_mem]
  simp [Array.mem_iff_getElem]
def aclC (set : CommunitySet) : List (LineAction × CommunitySetMatchExpr) → Bool
  | [] => false
  | (act, e) :: rest => match hasIs? e with
    | some c => if set.contains c then act == .permit else aclC set rest
    | none => false
theorem has_eval (cc : CommunityContext) (fuel : Nat) (cm : Community) (set : CommunitySet) :
    CommunitySetMatchExpr.eval cc (fuel + 2) (.hasCommunity (.is cm)) set = .ok (set.contains cm) := by
  rw [CommunitySetMatchExpr.eval]
  simp only [CommunityMatchExpr.eval]
  exact anyM_eq_pure _ _
theorem acl_eval (cc : CommunityContext) (fuel : Nat) (set : CommunitySet) (lines : List (LineAction × CommunitySetMatchExpr))
    (h : lines.all (fun l => (hasIs? l.2).isSome) = true) :
    CommunitySetMatchExpr.eval cc (fuel + 3) (.acl ⟨lines⟩) set = .ok (aclC set lines) := by
  rw [CommunitySetMatchExpr.eval]
  simp only
  rw [← Array.forIn_toList]
  induction lines with
  | nil => rfl
  | cons l rest ih =>
    obtain ⟨act, e⟩ := l
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases e <;> simp [hasIs?] at h1
    rename_i m
    cases m <;> simp [hasIs?] at h1
    rename_i cm
    simp only [List.forIn_cons, aclC, hasIs?]
    rw [has_eval]
    by_cases hc : set.contains cm = true
    · simp [hc]; rfl
    · simp only [hc, Bool.false_eq_true, ite_false]
      rw [← ih h2]
      rfl

end Trial

namespace Trial

open LeanBatfish LeanBatfish.Policy

theorem eval_mps (f : Nat) (ctx : Context) (s : State) (n : String) (l : RouteFilterList)
    (hl : ctx.config.routeFilterLists.find? n = some l) :
    eval (f+1) (.matchPrefixSet (.named n)) ctx s = .ok ({ value := l.permits ctx.original.network }, s) := by
  simp only [eval, read_bind, hl, pure_run]

theorem eval_asp (f : Nat) (ctx : Context) (s : State) (n : String) (l : AsPathAccessList)
    (hl : ctx.config.asPathAccessLists.find? n = some l) (hu : ctx.useOutputAttributes = false)
    (hr : s.readFromIntermediate = false) (b : Bool) (hb : l.permits ctx.original.asPath = .ok b) :
    eval (f+1) (.legacyMatchAsPath n) ctx s = .ok ({ value := b }, s) := by
  simp only [eval, read_bind, hl, get_bind, hu, hr, Bool.false_eq_true, ite_false, pure_bind, hb,
    liftEval_bind, pure_run]

theorem union_eval (cc : CommunityContext) (L : Array Community) (fuel : Nat) :
    (CommunitySetExpr.union ⟨[.input, .literal L]⟩).eval cc (fuel + 2) =
      .ok (CommunitySet.ofArray (#[] ++ cc.input.toArray ++ (CommunitySet.ofArray L).toArray)) := by
  rw [CommunitySetExpr.eval]
  simp only [List.mapM_toArray, List.mapM_cons, List.mapM_nil]
  rw [CommunitySetExpr.eval, CommunitySetExpr.eval]
  rfl

theorem exec_setComm (f : Nat) (ctx : Context) (s : State) (L : Array Community) (hk : ctx.outputKind = .bgp)
    (hw : s.writeToIntermediate = false) (hu : ctx.useOutputAttributes = false)
    (hr : s.readFromIntermediate = false) :
    exec (f+1) (.setCommunities (.union ⟨[.input, .literal L]⟩)) ctx s =
      .ok ({}, { s with output := s.output.modifyBgp ({ · with communities := addC ctx.original L }) }) := by
  cases ctx; cases s; simp only at hk hw hu hr; subst hk; subst hw; subst hu; subst hr
  simp only [exec, show policyFuel = 254 + 2 from rfl, union_eval]
  rfl

theorem exec_setLP (f : Nat) (ctx : Context) (s : State) (v : Int) (hk : ctx.outputKind = .bgp)
    (hw : s.writeToIntermediate = false) :
    exec (f+1) (.setLocalPreference (.literal v)) ctx s =
      .ok ({}, { s with output := s.output.modifyBgp ({ · with localPreference := toU32 v }) }) := by
  cases ctx; cases s; simp only at hk hw; subst hk; subst hw; rfl

theorem exec_setMetric (f : Nat) (ctx : Context) (s : State) (v : Int)
    (hw : s.writeToIntermediate = false) :
    exec (f+1) (.setMetric (.literal v)) ctx s =
      .ok ({}, { s with output := { s.output with metric := v.toNat } }) := by
  cases s; simp only at hw; subst hw; rfl

theorem rel_lp (o : Route) (s : State) (g : BgpAttrs → BgpAttrs) (hg : ∀ b, { g b with localPreference := 0 } = { b with localPreference := 0 })
    (hc : ∀ b, (g b).communities = b.communities) :
    Rel o s { s with output := s.output.modifyBgp g } none := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [strip, Route.modifyBgp]
    cases h : s.output.bgp with
    | none => simp [h]
    | some b =>
      simp only [h, Option.map_some, Option.some.injEq]
      have := hg b
      simp only [BgpAttrs.mk.injEq] at this ⊢
      cases e : g b
      simp_all
  · simp only [commsAfter, Route.communities, Route.modifyBgp]
    cases h : s.output.bgp with
    | none => simp [h]
    | some b => simp [h, hc]

theorem rel_comm (o : Route) (s : State) (L : Array Community) (hb : s.output.bgp.isSome = true) :
    Rel o s { s with output := s.output.modifyBgp ({ · with communities := addC o L }) } (some L) := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [strip, Route.modifyBgp]
    cases h : s.output.bgp with
    | none => simp [h]
    | some b => simp [h]
  · simp only [commsAfter, Route.communities, Route.modifyBgp]
    cases h : s.output.bgp with
    | none => simp [h] at hb
    | some b => simp

end Trial

namespace Trial

open LeanBatfish LeanBatfish.Policy

theorem unionLit_eq {e : CommunitySetExpr} {L : Array Community} (h : unionLit? e = some L) :
    e = .union ⟨[.input, .literal L]⟩ := by
  cases e with
  | union es =>
    obtain ⟨l⟩ := es
    simp only [unionLit?] at h
    match l, h with
    | [.input, .literal L'], h => simp at h; subst h; rfl
  | _ => simp [unionLit?] at h

theorem fin1_mem {o : List (Option Result × Added)} {outs : List Out} (h : fin1 (some o) = some outs)
    {r : Option Result} {a : Added} (hm : (r, a) ∈ o) : (r.getD { fallThrough := true }, a) ∈ outs := by
  simp only [fin1, Option.map_some, Option.some.injEq] at h
  subst h
  exact List.mem_map.mpr ⟨(r, a), hm, rfl⟩

theorem exec_ok_step (V : Val) (c : Configuration) (n : Nat)
    (ih : ∀ f, f ≤ n → ExecOk V c f ∧ EvalOk V c f) : ExecOk V c (n+1) := by
  intro st outs h ctx s hc hp
  have hc' := hc
  obtain ⟨hcfg, hu, hk, hpl, hasp, hcm⟩ := hc'
  have hp' := hp
  obtain ⟨hr, hw, hd, hld, hb⟩ := hp'
  cases st with
  | static t =>
    cases t <;> simp only [aexec, reduceCtorEq] at h <;> (try cases h) <;>
      refine ⟨_, s, none, List.mem_singleton_self _, ?_, rel_refl _ _⟩ <;>
      simp only [exec, staticStatement] <;> (try simp only [get_bind, pure_run, hld]) <;> rfl
  | comment =>
    simp only [aexec, Option.some.injEq] at h; subst h
    exact ⟨_, s, none, List.mem_singleton_self _, rfl, rel_refl _ _⟩
  | setLocalPreference e =>
    cases e <;> simp only [aexec, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact ⟨_, _, none, List.mem_singleton_self _, exec_setLP _ _ _ _ hk hw,
      rel_lp _ _ _ (fun b => rfl) (fun b => rfl)⟩
  | setMetric e =>
    cases e <;> simp only [aexec, reduceCtorEq, Option.some.injEq] at h
    subst h
    refine ⟨_, _, none, List.mem_singleton_self _, exec_setMetric _ _ _ _ hw, rfl, ?_, rfl⟩
    simp [strip]
  | setCommunities e =>
    simp only [aexec] at h
    split at h
    · rename_i L hL
      simp only [Option.some.injEq] at h; subst h
      rw [unionLit_eq hL]
      exact ⟨_, _, some L, List.mem_singleton_self _, exec_setComm _ _ _ _ hk hw hu hr, rel_comm _ _ _ hb⟩
    · cases h
  | traceable inner =>
    cases n with
    | zero => simp [aexec] at h
    | succ f' =>
      simp only [aexec] at h
      obtain ⟨o, ho⟩ : ∃ o, seqAll (aexec V c f') inner.toList = some o := by
        cases e : seqAll (aexec V c f') inner.toList with
        | none => rw [e] at h; simp [fin1] at h
        | some o => exact ⟨o, rfl⟩
      rw [ho] at h
      obtain ⟨r, s', a, hm, he, hrel⟩ := seqAll_ok (ih f' (by omega)).1 inner.toList o ho ctx s hc hp
      refine ⟨r.getD { fallThrough := true }, s', a, fin1_mem h hm, ?_, hrel⟩
      obtain ⟨l⟩ := inner
      simp only [exec]
      rw [bind_ok _ _ _ _ _ _ he]
      cases r <;> rfl
  | ifThen g ts fs =>
    cases n with
    | zero => simp [aexec] at h
    | succ f' =>
      simp only [aexec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨gs, hg, tO, ht, fO, hf, rfl⟩ := h
      obtain ⟨to, hto⟩ : ∃ o, seqAll (aexec V c f') ts.toList = some o := by
        cases e : seqAll (aexec V c f') ts.toList with
        | none => rw [e] at ht; simp [fin1] at ht
        | some o => exact ⟨o, rfl⟩
      obtain ⟨fo, hfo⟩ : ∃ o, seqAll (aexec V c f') fs.toList = some o := by
        cases e : seqAll (aexec V c f') fs.toList with
        | none => rw [e] at hf; simp [fin1] at hf
        | some o => exact ⟨o, rfl⟩
      rw [hto] at ht; rw [hfo] at hf
      obtain ⟨gr, s1, a1, hgm, hge, hgrel⟩ := (ih (f'+1) (Nat.le_refl _)).2 g gs hg ctx s hc hp
      simp only [exec]
      rw [bind_ok _ _ _ _ _ _ hge]
      by_cases hx : gr.exit = true
      · refine ⟨gr, s1, a1, List.mem_flatMap.mpr ⟨(gr, a1), hgm, by simp [hx]⟩, by simp [hx] <;> rfl, hgrel⟩
      · have hp1 := plain_of_rel hgrel hp
        by_cases hv : gr.value = true
        · obtain ⟨r, s', a, hm, he, hrel⟩ := seqAll_ok (ih f' (by omega)).1 ts.toList to hto ctx s1 hc hp1
          refine ⟨r.getD { fallThrough := true }, s', a.or a1,
            List.mem_flatMap.mpr ⟨(gr, a1), hgm, ?_⟩, ?_, rel_trans hgrel hrel⟩
          · simp only [hx, hv, Bool.false_eq_true, ite_false, ite_true]
            exact List.mem_map.mpr ⟨_, fin1_mem ht hm, rfl⟩
          · simp only [hx, hv, Bool.false_eq_true, ite_false, ite_true, pure_bind]
            obtain ⟨l⟩ := ts
            rw [bind_ok _ _ _ _ _ _ he]
            cases r <;> rfl
        · obtain ⟨r, s', a, hm, he, hrel⟩ := seqAll_ok (ih f' (by omega)).1 fs.toList fo hfo ctx s1 hc hp1
          refine ⟨r.getD { fallThrough := true }, s', a.or a1,
            List.mem_flatMap.mpr ⟨(gr, a1), hgm, ?_⟩, ?_, rel_trans hgrel hrel⟩
          · simp only [hx, hv, Bool.false_eq_true, ite_false]
            exact List.mem_map.mpr ⟨_, fin1_mem hf hm, rfl⟩
          · simp only [hx, hv, Bool.false_eq_true, ite_false, pure_bind]
            obtain ⟨l⟩ := fs
            rw [bind_ok _ _ _ _ _ _ he]
            cases r <;> rfl
  | _ => simp [aexec] at h

end Trial

namespace Trial

open LeanBatfish LeanBatfish.Policy

theorem eval_ok_step (V : Val) (c : Configuration) (n : Nat)
    (ih : ∀ f, f ≤ n → ExecOk V c f ∧ EvalOk V c f) : EvalOk V c (n+1) := by
  intro e outs h ctx s hc hp
  have hc' := hc
  obtain ⟨hcfg, hu, hk, hpl, hasp, hcm⟩ := hc'
  have hp' := hp
  obtain ⟨hr, hw, hd, hld, hb⟩ := hp'
  cases e with
  | static t =>
    cases t <;> simp only [aeval, reduceCtorEq] at h <;> (try cases h) <;>
      exact ⟨_, s, none, List.mem_singleton_self _, rfl, rel_refl _ _⟩
  | conjunction es =>
    simp only [aeval] at h
    obtain ⟨l⟩ := es
    exact seqConj_ok (ih n (Nat.le_refl _)).2 l outs h ctx s hc hp
  | disjunction es =>
    simp only [aeval] at h
    obtain ⟨l⟩ := es
    exact seqDisj_ok (ih n (Nat.le_refl _)).2 l outs h ctx s hc hp
  | not e =>
    simp only [aeval] at h
    obtain ⟨o, ho⟩ : ∃ o, aeval V c n e = some o := by
      cases h' : aeval V c n e with
      | none => rw [h'] at h; simp at h
      | some o => exact ⟨o, rfl⟩
    rw [ho] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨r, s', a, hm, he, hrel⟩ := (ih n (Nat.le_refl _)).2 e o ho ctx s hc hp
    refine ⟨_, s', a, List.mem_map.mpr ⟨(r, a), hm, rfl⟩, ?_, hrel⟩
    simp only [eval]
    rw [bind_ok _ _ _ _ _ _ he]
    rfl
  | call name =>
    rw [aeval] at h
    cases hp0 : c.routingPolicies.find? name with
    | none => rw [hp0] at h; cases h
    | some p =>
      rw [hp0] at h
      cases n with
      | zero => simp at h
      | succ f' =>
        simp only at h
        obtain ⟨o, ho⟩ : ∃ o, seqCall (aexec V c f') p.statements.toList = some o := by
          cases h' : seqCall (aexec V c f') p.statements.toList with
          | none => rw [h'] at h; simp at h
          | some o => exact ⟨o, rfl⟩
        rw [ho] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        let s1 : State := { s with callExprContext := true }
        have hp1 : Plain s1 := ⟨hr, hw, hd, hld, hb⟩
        obtain ⟨r, s2, a, hm, he, hrel⟩ :=
          seqCall_ok (ih f' (by omega)).1 p.name p.statements.toList o ho ctx s1 hc hp1
        have e2 := rel_out hrel
        refine ⟨{ r with ret := false }, { s with output := s2.output }, a,
          List.mem_map.mpr ⟨(r, a), hm, rfl⟩, ?_, ?_⟩
        · obtain ⟨pn, ⟨l⟩⟩ := p
          simp only [eval, lookupPolicy, bind_assoc, read_bind, pure_bind, hcfg, hp0, get_bind, modify_bind]
          simp only at he
          rw [bind_ok _ _ _ _ _ _ he]
          rw [e2]
          rfl
        · obtain ⟨_, x2, x3⟩ := hrel
          exact ⟨rfl, x2, x3⟩
  | matchPrefixSet ps =>
    cases ps with
    | explicit _ => simp [aeval] at h
    | named nm =>
      simp only [aeval] at h
      split at h
      · cases h
      · rename_i l hl
        simp only [Option.some.injEq] at h; subst h
        refine ⟨_, s, none, List.mem_map.mpr ⟨l.permits ctx.original.network, ?_, rfl⟩,
          eval_mps _ _ _ _ _ (hcfg ▸ hl), rel_refl _ _⟩
        exact mem_vals fun b hb => hpl nm l b hl hb
  | legacyMatchAsPath nm =>
    simp only [aeval] at h
    split at h
    · cases h
    · rename_i l hl
      split at h
      · rename_i hok
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨b, hbv⟩ := permits_ok hok ctx.original.asPath
        refine ⟨_, s, none, List.mem_map.mpr ⟨b, ?_, rfl⟩,
          eval_asp _ _ _ _ _ (hcfg ▸ hl) hu hr b hbv, rel_refl _ _⟩
        exact mem_vals fun b' hb' => by
          have := hasp nm l b' hl hb'
          rw [hbv] at this; cases this; rfl
      · cases h
  | matchCommunities se me =>
    cases se <;> cases me <;> simp only [aeval, reduceCtorEq] at h <;> try cases h
    rename_i nm
    split at h
    · rename_i cm hcm0
      simp only [Option.some.injEq] at h; subst h
      refine ⟨_, s, none, List.mem_map.mpr ⟨ctx.original.communities.contains cm, ?_, rfl⟩,
        eval_comm _ _ _ _ _ _ (hcfg ▸ hcm0) ?_ hu hr, rel_refl _ _⟩
      · exact mem_vals fun b hb => hcm cm b hb
      · exact has_eval _ _ _ _
    · rename_i lines hl0
      split at h
      · rename_i hall
        simp only [Option.some.injEq] at h; subst h
        refine ⟨_, s, none, List.mem_map.mpr ⟨aclC ctx.original.communities lines.toList, ?_, rfl⟩,
          eval_comm _ _ _ _ _ _ (hcfg ▸ hl0) ?_ hu hr, rel_refl _ _⟩
        · refine mem_vals fun b hb => ?_
          clear hl0 hall
          generalize lines.toList = ls at hb ⊢
          induction ls with
          | nil => simp [aclVal] at hb; simp [aclC, hb]
          | cons l rest ih' =>
            obtain ⟨act, e⟩ := l
            simp only [aclVal] at hb
            split at hb
            · cases hb
            · rename_i cm' hcm'
              simp only [aclC, hcm']
              cases hv : V.comm cm' with
              | none => rw [hv] at hb; cases hb
              | some bv =>
                rw [hv] at hb
                rw [hcm cm' bv hv]
                cases bv
                · simpa using ih' hb
                · simpa using hb
        · obtain ⟨l⟩ := lines
          exact acl_eval _ _ _ _ hall
      · cases h
    · cases h
  | _ => simp [aeval] at h

theorem sound_le (V : Val) (c : Configuration) : ∀ n f, f ≤ n → ExecOk V c f ∧ EvalOk V c f := by
  intro n
  induction n with
  | zero =>
    intro f hf
    have : f = 0 := by omega
    subst this
    exact ⟨fun st outs h => by simp [aexec] at h, fun e outs h => by simp [aeval] at h⟩
  | succ n ih =>
    intro f hf
    by_cases hfn : f ≤ n
    · exact ih f hfn
    · have : f = n + 1 := by omega
      subst this
      exact ⟨exec_ok_step V c n ih, eval_ok_step V c n ih⟩

end Trial
