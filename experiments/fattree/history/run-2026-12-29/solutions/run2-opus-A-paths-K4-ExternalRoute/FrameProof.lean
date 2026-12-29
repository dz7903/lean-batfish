import experiments.fattree.runs.trial.Frame
import experiments.fattree.runs.trial.Communities

/-!
# What the fabric's routing policies leave alone (proof)
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy FatTree Std.Do

set_option mvcgen.warning false
set_option linter.deprecated.syntax false

theorem stmtsFrameOk_iff {l : List Statement} :
    stmtsFrameOk l = true ↔ ∀ st ∈ l, stmtFrameOk st = true := by
  induction l with
  | nil => simp [stmtsFrameOk]
  | cons a l ih => simp [stmtsFrameOk, ih]

theorem exprsFrameOk_iff {l : List BooleanExpr} :
    exprsFrameOk l = true ↔ ∀ e ∈ l, exprFrameOk e = true := by
  induction l with
  | nil => simp [exprsFrameOk]
  | cons a l ih => simp [exprsFrameOk, ih]

theorem frameOk_ifThen {g : BooleanExpr} {ts fs : Array Statement} :
    stmtFrameOk (.ifThen g ts fs) = true ↔
      exprFrameOk g = true ∧ (∀ st ∈ ts, stmtFrameOk st = true) ∧ ∀ st ∈ fs, stmtFrameOk st = true := by
  cases ts; cases fs; simp [stmtFrameOk, stmtsFrameOk_iff, and_assoc]

theorem frameOk_traceable {ts : Array Statement} :
    stmtFrameOk (.traceable ts) = true ↔ ∀ st ∈ ts, stmtFrameOk st = true := by
  cases ts; simp [stmtFrameOk, stmtsFrameOk_iff]

theorem frameOk_conjunction {es : Array BooleanExpr} :
    exprFrameOk (.conjunction es) = true ↔ ∀ e ∈ es, exprFrameOk e = true := by
  cases es; simp [exprFrameOk, exprsFrameOk_iff]

theorem frameOk_disjunction {es : Array BooleanExpr} :
    exprFrameOk (.disjunction es) = true ↔ ∀ e ∈ es, exprFrameOk e = true := by
  cases es; simp [exprFrameOk, exprsFrameOk_iff]

theorem frameOk_conjunctionChain {es : Array BooleanExpr} :
    exprFrameOk (.conjunctionChain es) = true ↔ ∀ e ∈ es, exprFrameOk e = true := by
  cases es; simp [exprFrameOk, exprsFrameOk_iff]

theorem frameOk_firstMatchChain {es : Array BooleanExpr} :
    exprFrameOk (.firstMatchChain es) = true ↔ ∀ e ∈ es, exprFrameOk e = true := by
  cases es; simp [exprFrameOk, exprsFrameOk_iff]

theorem frameOk_not {e : BooleanExpr} : exprFrameOk (.not e) = exprFrameOk e := rfl

theorem frameOk_withEnvironment {e : BooleanExpr} {pre post postTrue : Array Statement} :
    exprFrameOk (.withEnvironment e pre post postTrue) = true ↔
      exprFrameOk e = true ∧ (∀ st ∈ pre, stmtFrameOk st = true) ∧
        (∀ st ∈ post, stmtFrameOk st = true) ∧ ∀ st ∈ postTrue, stmtFrameOk st = true := by
  cases pre; cases post; cases postTrue
  simp [exprFrameOk, stmtsFrameOk_iff, and_assoc]

theorem configFrameOk_find {c : Configuration} (h : configFrameOk c = true) {name : String}
    {p : RoutingPolicy} (hp : c.routingPolicies.find? name = some p) :
    ∀ st ∈ p.statements, stmtFrameOk st = true := by
  simp only [configFrameOk, Bool.and_eq_true] at h
  unfold NameMap.find? at hp
  obtain ⟨⟨n, q⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
  have hm := Array.mem_of_find?_eq_some hq
  exact Array.all_eq_true'.mp (Array.all_eq_true'.mp h.2 _ hm)

/-- The frame: the output keeps AS path `a`, `generated` mark `g` and its BGP attributes, and
the WAN's mark if the original route has it; intermediate attributes are not used. -/
def TagImp (o r : Route) : Prop := Tagged o → Tagged r

/-- The route has neither `NO_EXPORT` nor `NO_ADVERTISE`. -/
abbrev Clean (r : Route) : Prop :=
  (communitiesOf r).contains Bgp.noExport = false ∧ (communitiesOf r).contains Bgp.noAdvertise = false

def CleanImp (o r : Route) : Prop := Clean o → Clean r

abbrev kf (a : AsPath) (g : Bool) (o0 : Route) : Frame := fun ctx s =>
  s.output.asPath = a ∧ s.output.generated = g ∧ s.output.bgp.isSome = true ∧
  TagImp o0 s.output ∧ CleanImp o0 s.output ∧ ctx.original = o0 ∧ s.readFromIntermediate = false ∧
  s.writeToIntermediate = false ∧ configFrameOk ctx.config = true ∧ ctx.useOutputAttributes = false

theorem staticStatement_kf (a : AsPath) (g : Bool) (o0 : Route) (t : StaticStatementType) :
    ⦃fun ctx s => ⌜kf a g o0 ctx s ∧ stmtFrameOk (.static t) = true⌝⦄ staticStatement t
      ⦃⇓? _ ctx s => ⌜kf a g o0 ctx s⌝⦄ := by
  cases t <;> mvcgen [staticStatement, startWritingIntermediate] <;>
    simp_all +zetaDelta [kf, Route.modifyBgp, stmtFrameOk]

theorem liftEval_spec {α : Type} (P : Frame) (x : EvalM α) :
    ⦃fun ctx s => ⌜P ctx s⌝⦄ liftEval x ⦃⇓? v ctx s => ⌜P ctx s ∧ x = .ok v⌝⦄ := by
  mvcgen [liftEval]
  rename_i h
  cases x with
  | ok a =>
    show (wp⟦(pure a : Except String α)⟧ _).down
    simp [WP.pure]; exact h
  | error e =>
    show (wp⟦(throw e : Except String α)⟧ _).down
    simp; exact True.intro

theorem discard_kf {α : Type} (a : AsPath) (g : Bool) (o0 : Route) {x : PolicyM α}
    (h : ⦃fun ctx s => ⌜kf a g o0 ctx s⌝⦄ x ⦃⇓? _ ctx s => ⌜kf a g o0 ctx s⌝⦄) :
    ⦃fun ctx s => ⌜kf a g o0 ctx s⌝⦄ discard x ⦃⇓? _ ctx s => ⌜kf a g o0 ctx s⌝⦄ := by
  have : discard x = (do let _ ← x; pure ()) := by
    simp [discard, Functor.mapConst]; rfl
  rw [this]
  mvcgen [h]

theorem tagImp_of_comm {o r r' : Route} (h : TagImp o r) (hc : communitiesOf r' = communitiesOf r) :
    TagImp o r' := by
  unfold TagImp Tagged at *; rw [hc]; exact h

theorem mem_of_toList_eq' {α : Type} {xs : Array α} {pre suf : List α} {c : α}
    (h : xs.toList = pre ++ c :: suf) : c ∈ xs := by
  rw [← Array.mem_toList_iff, h]; simp

@[simp] theorem sfo_removePrivateAs : stmtFrameOk (.static .removePrivateAs) = false := rfl
@[simp] theorem sfo_setWrite : stmtFrameOk (.static .setWriteIntermediateBgpAttributes) = false := rfl
@[simp] theorem sfo_setRead : stmtFrameOk (.static .setReadIntermediateBgpAttributes) = false := rfl
@[simp] theorem sfo_prepend (e : AsPathListExpr) : stmtFrameOk (.prependAsPath e) = false := rfl
@[simp] theorem sfo_exclude (e : AsPathListExpr) : stmtFrameOk (.excludeAsPath e) = false := rfl

theorem setComm_ok {e : CommunitySetExpr} (h : stmtFrameOk (.setCommunities e) = true) :
    ∃ es, e = .union es ∧ (es.any fun e => match e with | .input => true | _ => false) = true ∧
      es.all (cleanElem Bgp.noExport) = true ∧ es.all (cleanElem Bgp.noAdvertise) = true := by
  cases e <;> simp only [stmtFrameOk, Bool.and_eq_true, reduceCtorEq, false_and, exists_false] at h ⊢
  rename_i es
  exact ⟨es, rfl, h.1.1, h.1.2, h.2⟩

@[simp] theorem modifyBgp_asPath_eq {r : Route} {f : BgpAttrs → BgpAttrs}
    (hf : ∀ x, (f x).asPath = x.asPath) : (r.modifyBgp f).asPath = r.asPath := by
  unfold Route.modifyBgp Route.asPath; cases r.bgp <;> simp [hf]

theorem tagImp_modify {o r : Route} {f : BgpAttrs → BgpAttrs} (h : TagImp o r)
    (hf : ∀ x, (f x).communities = x.communities) : TagImp o (r.modifyBgp f) := by
  refine tagImp_of_comm h ?_
  unfold Route.modifyBgp communitiesOf; cases r.bgp <;> simp [hf]

@[simp] theorem modifyBgp_generated {r : Route} {f : BgpAttrs → BgpAttrs} :
    (r.modifyBgp f).generated = r.generated := rfl
@[simp] theorem modifyBgp_isSome {r : Route} {f : BgpAttrs → BgpAttrs} :
    (r.modifyBgp f).bgp.isSome = r.bgp.isSome := by unfold Route.modifyBgp; cases r.bgp <;> rfl
@[simp] theorem tagImp_modify_iff {o r : Route} {f : BgpAttrs → BgpAttrs}
    (hf : ∀ x, (f x).communities = x.communities) : TagImp o (r.modifyBgp f) ↔ TagImp o r := by
  constructor
  · intro h; refine tagImp_of_comm h ?_
    unfold Route.modifyBgp communitiesOf; cases r.bgp <;> simp [hf]
  · intro h; exact tagImp_modify h hf
@[simp] theorem tagImp_ospfMetricType {o r : Route} {x : Option OspfMetricType} :
    TagImp o { r with ospfMetricType := x } ↔ TagImp o r := Iff.rfl

@[simp] theorem cleanImp_modify_iff {o r : Route} {f : BgpAttrs → BgpAttrs}
    (hf : ∀ x, (f x).communities = x.communities) : CleanImp o (r.modifyBgp f) ↔ CleanImp o r := by
  have : communitiesOf (r.modifyBgp f) = communitiesOf r := by
    unfold Route.modifyBgp communitiesOf; cases r.bgp <;> simp [hf]
  unfold CleanImp Clean; rw [this]
@[simp] theorem cleanImp_ospfMetricType {o r : Route} {x : Option OspfMetricType} :
    CleanImp o { r with ospfMetricType := x } ↔ CleanImp o r := Iff.rfl

theorem cleanImp_setComm {o r : Route} {cs : CommunitySet} (hb : r.bgp.isSome = true)
    (h : Clean o → cs.contains Bgp.noExport = false ∧ cs.contains Bgp.noAdvertise = false) :
    CleanImp o (r.modifyBgp fun x => { x with communities := cs }) := by
  intro ho
  unfold Clean communitiesOf Route.modifyBgp
  obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp hb
  simp [hb', (h ho).1, (h ho).2]

theorem tagImp_setComm {o r : Route} {cs : CommunitySet} (hb : r.bgp.isSome = true)
    (h : Tagged o → cs.contains externalTag = true) :
    TagImp o (r.modifyBgp fun x => { x with communities := cs }) := by
  intro ho
  unfold Tagged communitiesOf Route.modifyBgp
  obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp hb
  simp [hb', h ho]

set_option maxHeartbeats 8000000 in
theorem keeps_frame (a : AsPath) (g : Bool) (o0 : Route) : ∀ fuel,
    (∀ stmts, ⦃fun ctx s => ⌜kf a g o0 ctx s ∧ ∀ st ∈ stmts, stmtFrameOk st = true⌝⦄
      execAll fuel stmts ⦃⇓? _ ctx s => ⌜kf a g o0 ctx s⌝⦄) ∧
    (∀ p, ⦃fun ctx s => ⌜kf a g o0 ctx s ∧ ∀ st ∈ p.statements, stmtFrameOk st = true⌝⦄
      callPolicy fuel p ⦃⇓? _ ctx s => ⌜kf a g o0 ctx s⌝⦄) ∧
    (∀ st, ⦃fun ctx s => ⌜kf a g o0 ctx s ∧ stmtFrameOk st = true⌝⦄
      exec fuel st ⦃⇓? _ ctx s => ⌜kf a g o0 ctx s⌝⦄) ∧
    (∀ e, ⦃fun ctx s => ⌜kf a g o0 ctx s ∧ exprFrameOk e = true⌝⦄
      eval fuel e ⦃⇓? _ ctx s => ⌜kf a g o0 ctx s⌝⦄) ∧
    ⦃fun ctx s => ⌜kf a g o0 ctx s⌝⦄ callDefaultPolicy fuel ⦃⇓? _ ctx s => ⌜kf a g o0 ctx s⌝⦄ := by
  have hLong := evalLong_frame (kf a g o0)
  have hAdmin := evalAdmin_frame (kf a g o0)
  have hNextHop := evalNextHop_frame (kf a g o0)
  have hAsList := evalAsList_frame (kf a g o0)
  have hLift : ∀ {α : Type} (x : EvalM α),
      ⦃fun ctx s => ⌜kf a g o0 ctx s⌝⦄ liftEval x ⦃⇓? v ctx s => ⌜kf a g o0 ctx s ∧ x = .ok v⌝⦄ :=
    fun x => liftEval_spec (kf a g o0) x
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_⟩ <;>
      mvcgen [execAll, callPolicy, exec, eval, callDefaultPolicy]
  | succ fuel ih =>
    obtain ⟨hAll, hCall, hExec, hEval, hDef⟩ := ih
    refine ⟨fun stmts => ?_, fun p => ?_, fun st => ?_, fun e => ?_, ?_⟩
    · mvcgen [execAll, hExec]
      invariants
      · ⇓? _ ctx s => ⌜kf a g o0 ctx s ∧ ∀ st ∈ stmts, stmtFrameOk st = true⌝
      all_goals first
        | (simp_all +zetaDelta [kf]; done)
        | exact ⟨(‹kf _ _ _ _ _ ∧ ∀ st ∈ _, stmtFrameOk st = true›).1,
            (‹kf _ _ _ _ _ ∧ ∀ st ∈ _, stmtFrameOk st = true›).2 _ (mem_of_toList_eq' ‹_›)⟩
    · mvcgen [callPolicy, hExec]
      invariants
      · ⇓? _ ctx s => ⌜kf a g o0 ctx s ∧ ∀ st ∈ p.statements, stmtFrameOk st = true⌝
      all_goals first
        | (simp_all +zetaDelta [kf]; done)
        | exact ⟨(‹kf _ _ _ _ _ ∧ ∀ st ∈ _, stmtFrameOk st = true›).1,
            (‹kf _ _ _ _ _ ∧ ∀ st ∈ _, stmtFrameOk st = true›).2 _ (mem_of_toList_eq' ‹_›)⟩
    · cases st <;> mvcgen [exec, hAll, hCall, hEval, staticStatement_kf, write, writeBgp,
        lookupPolicy, hLong, hAdmin, hNextHop, hAsList, communityContext, hLift, readCommunities,
        intermediate]
      all_goals first | exact (⇓? _ ctx s => ⌜kf a g o0 ctx s⌝) | skip
      all_goals first
        | (obtain ⟨⟨_, _, _, _, hor, _⟩, hsf⟩ := ‹(_ ∧ _) ∧ stmtFrameOk (Statement.setCommunities _) = true›
           obtain ⟨⟨ha, hg, hb, ht, ho, hr, hw, hc, hu⟩, hev⟩ := ‹(_ ∧ _) ∧ CommunitySetExpr.eval _ _ _ = _›
           obtain ⟨es, rfl, hin⟩ := setComm_ok hsf
           exact ⟨by simp [ha], by simp [hg], by simp [hb],
             tagImp_setComm hb (fun h => union_input (fuel := 254) hev hin (by rw [hor]; exact h)),
             ho, hr, hw, hc, hu⟩)
        | skip
      all_goals (try split) <;> simp_all +zetaDelta [kf, frameOk_ifThen, frameOk_traceable]
      all_goals first
        | (apply configFrameOk_find (hp := by assumption); simp_all)
        | (obtain ⟨_, hsf⟩ := ‹_ ∧ stmtFrameOk (Statement.setCommunities _) = true›
           obtain ⟨⟨_, _, hb, _⟩, hev⟩ := ‹_ ∧ CommunitySetExpr.eval _ _ _ = _›
           obtain ⟨es, rfl, hin, hne, hna⟩ := setComm_ok hsf
           first
             | exact ⟨tagImp_setComm hb (fun h => union_input (fuel := 254) hev hin h),
                 cleanImp_setComm hb (fun h => ⟨union_clean (fuel := 254) hev hne h.1,
                   union_clean (fuel := 254) hev hna h.2⟩)⟩
             | exact tagImp_setComm hb (fun h => union_input (fuel := 254) hev hin h)
             | exact cleanImp_setComm hb (fun h => ⟨union_clean (fuel := 254) hev hne h.1,
                   union_clean (fuel := 254) hev hna h.2⟩))
        | (obtain ⟨⟨ha, _, _, ht, hcl, _⟩, _⟩ :=
             ‹(_ ∧ _) ∧ stmtFrameOk (Statement.setOspfMetricType _) = true›
           exact ⟨ha, ht, hcl⟩)
    · cases e <;> mvcgen [eval, hEval, hCall, hExec, hDef, lookupPolicy, hLong,
        communityContext, hLift, readTag, readMetric, readLocalPreference, readAsPath,
        readCommunities, intermediate, discard_eq]
      all_goals first | exact (⇓? _ ctx s => ⌜kf a g o0 ctx s⌝) | skip
      all_goals simp_all +zetaDelta [kf, frameOk_conjunction, frameOk_disjunction,
        frameOk_conjunctionChain, frameOk_firstMatchChain, frameOk_withEnvironment, frameOk_not]
      all_goals first
        | (apply configFrameOk_find (hp := by assumption); simp_all)
        | (have hm := mem_of_toList_eq' ‹Array.toList _ = _ ++ _ :: _›; simp_all)
    · mvcgen [callDefaultPolicy, hEval]
      all_goals simp_all +zetaDelta [exprFrameOk]

/-- **The frame of the fabric's policies.** -/
theorem process_frame {ctx : Context} {pol : RoutingPolicy} {out : Route} {o : Outcome}
    (h : process ctx pol out = .ok o) (hc : configFrameOk ctx.config = true)
    (hp : ∀ st ∈ pol.statements, stmtFrameOk st = true)
    (huo : ctx.useOutputAttributes = false) (hb : out.bgp.isSome = true)
    (ht : Tagged ctx.original → Tagged out) (hcl : Clean ctx.original → Clean out) :
    o.output.asPath = out.asPath ∧ o.output.generated = out.generated ∧
      o.output.bgp.isSome = true ∧ (Tagged ctx.original → Tagged o.output) ∧
      (Clean ctx.original → Clean o.output) := by
  simp only [process, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i res hres
    cases h
    have := triple_result ((keeps_frame out.asPath out.generated ctx.original policyFuel).2.1 pol)
      (P := fun ctx' s => kf out.asPath out.generated ctx.original ctx' s ∧
        ∀ st ∈ pol.statements, stmtFrameOk st = true)
      (s := { output := out }) ⟨⟨rfl, rfl, hb, ht, hcl, rfl, rfl, rfl, hc, huo⟩, hp⟩ hres
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1⟩

end FatTree.Paths.K4.Trial
