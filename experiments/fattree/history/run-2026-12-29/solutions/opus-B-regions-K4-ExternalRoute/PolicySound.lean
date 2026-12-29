import experiments.fattree.runs.trial.Policy

namespace Company.Regions.K4.Trial

open LeanBatfish LeanBatfish.Policy

section
variable (ctx : Context) (orig out0 : Route)

/-- Every successful run from the state `a` stands for ends in one of the outcomes. -/
def Sound {α : Type} (x : PolicyM α) (a : AS) (o : Outs α) : Prop :=
  ∀ outs, o = some outs → ∀ r s', x ctx (a.toState orig out0) = .ok (r, s') →
    ∃ a', (r, a') ∈ outs ∧ s' = a'.toState orig out0

theorem sound_ret {α : Type} (r : α) (a : AS) : Sound ctx orig out0 (pure r) a (ret r a) := by
  intro outs ho r' s' h
  simp only [ret, Option.some.injEq] at ho
  subst ho
  cases h
  exact ⟨a, by simp, rfl⟩

theorem mem_bindL {α β : Type} {g : α → AS → Outs β} :
    ∀ {xs : List (α × AS)} {ys : List (β × AS)}, bindL g xs = some ys →
      ∀ r a, (r, a) ∈ xs → ∃ zs, g r a = some zs ∧ ∀ z ∈ zs, z ∈ ys
  | [], _, _, _, _, h => by cases h
  | (r0, a0) :: xs, ys, h, r, a, hm => by
    simp only [bindL] at h
    split at h
    · rename_i y z hy hz
      cases h
      rcases List.mem_cons.mp hm with he | hm
      · cases he; exact ⟨y, hy, fun w hw => List.mem_append_left _ hw⟩
      · obtain ⟨zs, h1, h2⟩ := mem_bindL hz r a hm
        exact ⟨zs, h1, fun w hw => List.mem_append_right _ (h2 w hw)⟩
    · cases h

theorem sound_bind {α β : Type} {x : PolicyM α} {f : α → PolicyM β} {a : AS} {o : Outs α}
    {g : α → AS → Outs β} (hx : Sound ctx orig out0 x a o)
    (hf : ∀ r a', Sound ctx orig out0 (f r) a' (g r a')) :
    Sound ctx orig out0 (x >>= f) a (bindO o g) := by
  intro outs ho r s' h
  cases o with
  | none => cases ho
  | some xs =>
    simp only [bindO] at ho
    have h' : (x >>= f) ctx (a.toState orig out0) =
        (x ctx (a.toState orig out0) >>= fun p => f p.1 ctx p.2) := rfl
    rw [h'] at h
    cases hxr : x ctx (a.toState orig out0) with
    | error e => rw [hxr] at h; cases h
    | ok p =>
      rw [hxr] at h
      obtain ⟨r1, s1⟩ := p
      obtain ⟨a1, hm1, hs1⟩ := hx xs rfl r1 s1 hxr
      obtain ⟨zs, hz, hzs⟩ := mem_bindL ho r1 a1 hm1
      subst hs1
      obtain ⟨a2, hm2, hs2⟩ := hf r1 a1 zs hz r s' h
      exact ⟨a2, hzs _ hm2, hs2⟩

end


/-- The context the evaluator assumes: a Cisco-style policy on a BGP route of configuration `c`,
with an oracle that tells the truth. -/
structure Good (c : Configuration) (O : Oracle) (ctx : Context) (orig : Route) : Prop where
  config : ctx.config = c
  original : ctx.original = orig
  useOut : ctx.useOutputAttributes = false
  kind : ctx.outputKind = .bgp
  aspl : ∀ name l b, c.asPathAccessLists.find? name = some l → O.aspl name = some b →
    l.permits orig.asPath = .ok b
  comm : ∀ name b, O.comm name = some b →
    CommunitySetMatchExpr.eval ⟨c, orig.communities⟩ policyFuel (.reference name) orig.communities = .ok b
  pfx : ∀ name l b, c.routeFilterLists.find? name = some l → O.pfx name = some b →
    l.permits orig.network = b

section
variable {c : Configuration} {O : Oracle} {ctx : Context} {orig out0 : Route}

theorem sound_static (t : StaticStatementType) (a : AS) :
    Sound ctx orig out0 (staticStatement t) a (staticA t a) := by
  intro outs ho r s' h
  cases t <;> simp only [staticA, ret, reduceCtorEq, Option.some.injEq] at ho <;> subst ho <;>
    simp [staticStatement, AS.toState, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
      get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, Except.pure, bind, StateT.bind,
      Except.bind, ReaderT.bind, ReaderT.pure, liftM, monadLift, MonadLift.monadLift, ReaderT.read,
      read, readThe, MonadReaderOf.read] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> exact ⟨_, List.mem_singleton_self _, rfl⟩

end

section
variable {c : Configuration} {O : Oracle} {ctx : Context} {orig out0 : Route}

theorem choose_mem {o : Option Bool} {b : Bool} {a : AS} {outs : List (Result × AS)}
    (hb : ∀ b0, o = some b0 → b = b0) (h : choose o a = some outs) :
    (({ value := b } : Result), a) ∈ outs := by
  cases o with
  | none => simp only [choose, Option.some.injEq] at h; subst h; cases b <;> simp
  | some b0 => simp only [choose, ret, Option.some.injEq] at h; subst h; rw [hb b0 rfl]; simp

theorem sound_none {α : Type} (x : PolicyM α) (a : AS) : Sound ctx orig out0 x a none := by
  intro outs ho; cases ho

theorem applyWs_append (ws : List W) (w : W) (r : Route) :
    applyWs orig (ws ++ [w]) r = w.apply orig (applyWs orig ws r) := by
  simp [applyWs, List.foldl_append]

theorem unionLit_eval {e : CommunitySetExpr} {lit : Array Community} (he : unionLit e = some lit)
    (cc : CommunityContext) (n : Nat) : e.eval cc (n + 2) = .ok (unionComms cc.input lit) := by
  cases e with
  | union es =>
    simp only [unionLit] at he
    split at he
    · rename_i hes
      cases he
      obtain ⟨l⟩ := es
      simp only at hes
      subst hes
      simp [CommunitySetExpr.eval, unionComms, List.mapM, List.mapM.loop, pure, Except.pure,
        bind, Except.bind, Functor.map, Except.map]
    · cases he
  | _ => simp [unionLit] at he

end


section
variable {c : Configuration} {O : Oracle} {ctx : Context} {orig out0 : Route}

attribute [msimp_set] bind ReaderT.bind StateT.bind Except.bind pure ReaderT.pure
  StateT.pure Except.pure read readThe MonadReaderOf.read ReaderT.read get getThe MonadStateOf.get
  StateT.get liftEval monadLift MonadLift.monadLift StateT.lift AS.toState liftM modify modifyGet
  MonadStateOf.modifyGet StateT.modifyGet write writeBgp evalLong communityContext readCommunities
  Route.modifyBgp StateT.map Except.map Functor.mapConst

theorem sound_write (hG : Good c O ctx orig) (x : PolicyM Result) (a : AS) (w : W)
    (hx : x ctx (a.toState orig out0) = .ok ({}, ({ a with writes := a.writes ++ [w] } : AS).toState orig out0)) :
    Sound ctx orig out0 x a (ret {} { a with writes := a.writes ++ [w] }) := by
  intro outs ho r s' h
  simp only [ret, Option.some.injEq] at ho; subst ho
  rw [hx] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, List.mem_singleton_self _, rfl⟩

theorem sound_exec_leaf (hG : Good c O ctx orig) (f : Nat) (st : Statement) (a : AS)
    (hst : ∀ t, st ≠ .static t) (hif : ∀ g ts fs, st ≠ .ifThen g ts fs)
    (htr : ∀ inner, st ≠ .traceable inner) :
    Sound ctx orig out0 (exec (f+1) st) a (aexec c O (f+1) st a) := by
  cases st with
  | static t => exact absurd rfl (hst t)
  | ifThen g ts fs => exact absurd rfl (hif g ts fs)
  | traceable inner => exact absurd rfl (htr inner)
  | comment => simp only [aexec, exec]; exact sound_ret ctx orig out0 _ a
  | setLocalPreference e =>
    cases e with
    | literal v =>
      simp only [aexec]
      refine sound_write hG _ a (.lp v) ?_
      simp [exec, msimp_set, hG.kind, OutputKind.hasBgpAttributes, W.apply, Functor.map, applyWs_append]
    | _ => simp only [aexec]; exact sound_none _ a
  | setMetric e =>
    cases e with
    | literal v =>
      simp only [aexec]
      refine sound_write hG _ a (.metric v) ?_
      simp [exec, msimp_set, hG.kind, OutputKind.hasBgpAttributes, W.apply, Functor.map, applyWs_append]
    | _ => simp only [aexec]; exact sound_none _ a
  | setWeight w =>
    simp only [aexec]
    refine sound_write hG _ a (.weight w) ?_
    simp [exec, msimp_set, hG.kind, OutputKind.hasBgpAttributes, W.apply, Functor.map, applyWs_append]
  | setOrigin o =>
    simp only [aexec]
    refine sound_write hG _ a (.origin o) ?_
    simp [exec, msimp_set, hG.kind, OutputKind.hasBgpAttributes, W.apply, Functor.map, applyWs_append]
  | setCommunities e =>
    simp only [aexec]
    split
    · rename_i lit hlit
      refine sound_write hG _ a (.comms lit) ?_
      have := unionLit_eval hlit
      simp [exec, msimp_set, hG.kind, OutputKind.hasBgpAttributes, W.apply, Functor.map, applyWs_append,
        policyFuel, this, hG.useOut, hG.original, hG.config]
    · exact sound_none _ a
  | _ => simp only [aexec]; exact sound_none _ a


theorem sound_eval_leaf (hG : Good c O ctx orig) (f : Nat) (e : BooleanExpr) (a : AS)
    (hcall : ∀ n, e ≠ .call n) (hconj : ∀ es, e ≠ .conjunction es) (hnot : ∀ e', e ≠ .not e') :
    Sound ctx orig out0 (eval (f+1) e) a (aeval c O (f+1) e a) := by
  cases e with
  | call n => exact absurd rfl (hcall n)
  | conjunction es => exact absurd rfl (hconj es)
  | not e' => exact absurd rfl (hnot e')
  | static t =>
    cases t with
    | «true» =>
      intro outs ho r s' h
      simp only [aeval, ret, Option.some.injEq] at ho; subst ho
      simp [eval, msimp_set] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨a, List.mem_singleton_self _, rfl⟩
    | «false» =>
      intro outs ho r s' h
      simp only [aeval, ret, Option.some.injEq] at ho; subst ho
      simp [eval, msimp_set] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨a, List.mem_singleton_self _, rfl⟩
    | _ => simp only [aeval]; exact sound_none _ a
  | legacyMatchAsPath name =>
    intro outs ho r s' h
    simp only [aeval] at ho
    split at ho
    · rename_i l hl
      simp [eval, msimp_set, hG.config, hl, hG.useOut, hG.original] at h
      cases hp : l.permits orig.asPath with
      | error e => rw [hp] at h; cases h
      | ok b =>
        rw [hp] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨a, choose_mem (fun b0 hb0 => by
          have := hG.aspl name l b0 hl hb0; rw [hp] at this; cases this; rfl) ho, rfl⟩
    · cases ho
  | matchPrefixSet ps =>
    cases ps with
    | named name =>
      intro outs ho r s' h
      simp only [aeval] at ho
      split at ho
      · rename_i l hl
        simp [eval, msimp_set, hG.config, hl, hG.original] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨a, choose_mem (fun b0 hb0 => hG.pfx name l b0 hl hb0) ho, rfl⟩
      · cases ho
    | _ => simp only [aeval]; exact sound_none _ a
  | matchCommunities se me =>
    cases se with
    | input =>
      cases me with
      | reference name =>
        intro outs ho r s' h
        simp only [aeval] at ho
        simp [eval, msimp_set, hG.config, hG.original, hG.useOut, CommunitySetExpr.eval, policyFuel] at h
        cases hp : CommunitySetMatchExpr.eval ⟨c, orig.communities⟩ 256 (.reference name) orig.communities with
        | error e => rw [hp] at h; cases h
        | ok b =>
          rw [hp] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨a, choose_mem (fun b0 hb0 => by
            have := hG.comm name b0 hb0; simp only [policyFuel] at this; rw [hp] at this; cases this; rfl) ho, rfl⟩
      | _ => simp only [aeval]; exact sound_none _ a
    | _ => simp only [aeval]; exact sound_none _ a
  | _ => simp only [aeval]; exact sound_none _ a


/-- Soundness of the evaluator at one fuel. -/
def SoundAt (c : Configuration) (O : Oracle) (ctx : Context) (orig out0 : Route) (f : Nat) : Prop :=
  (∀ st a, Sound ctx orig out0 (exec f st) a (aexec c O f st a)) ∧
  (∀ e a, Sound ctx orig out0 (eval f e) a (aeval c O f e a))

theorem sound_execAllL {f : Nat} (h : SoundAt c O ctx orig out0 f) :
    ∀ sts a, Sound ctx orig out0 (execAllL f sts) a (aexecAll c O f sts a)
  | [], a => by simp only [execAllL, aexecAll]; exact sound_ret ctx orig out0 _ a
  | st :: sts, a => by
    simp only [execAllL, aexecAll]
    refine sound_bind ctx orig out0 (h.1 st a) fun r a' => ?_
    split
    · exact sound_ret ctx orig out0 _ a'
    · exact sound_execAllL h sts a'

theorem sound_callL {f : Nat} (h : SoundAt c O ctx orig out0 f) :
    ∀ sts a, Sound ctx orig out0 (callL f sts) a (acallList c O f sts a)
  | [], a => by
    simp only [callL, acallList]
    intro outs ho r s' hr
    simp only [ret, Option.some.injEq] at ho; subst ho
    simp [msimp_set] at hr; obtain ⟨rfl, rfl⟩ := hr
    exact ⟨a, List.mem_singleton_self _, rfl⟩
  | st :: sts, a => by
    simp only [callL, acallList]
    refine sound_bind ctx orig out0 (h.1 st a) fun r a' => ?_
    split
    · exact sound_ret ctx orig out0 _ a'
    · split
      · exact sound_ret ctx orig out0 _ a'
      · exact sound_callL h sts a'

theorem sound_conjL {f : Nat} (h : SoundAt c O ctx orig out0 f) :
    ∀ es a, Sound ctx orig out0 (conjL f es) a (aevalConj c O f es a)
  | [], a => by simp only [conjL, aevalConj]; exact sound_ret ctx orig out0 _ a
  | e :: es, a => by
    simp only [conjL, aevalConj]
    refine sound_bind ctx orig out0 (h.2 e a) fun r a' => ?_
    split
    · exact sound_ret ctx orig out0 _ a'
    · split
      · exact sound_ret ctx orig out0 _ a'
      · exact sound_conjL h es a'

theorem sound_zero : SoundAt c O ctx orig out0 0 :=
  ⟨fun st a => by simp only [aexec]; exact sound_none _ a,
   fun e a => by simp only [aeval]; exact sound_none _ a⟩

theorem sound_succ (hG : Good c O ctx orig) {f : Nat} (ih : ∀ g ≤ f, SoundAt c O ctx orig out0 g) :
    SoundAt c O ctx orig out0 (f + 1) := by
  constructor
  · intro st a
    cases st with
    | static t => simp only [exec, aexec]; exact sound_static t a
    | ifThen g ts fs =>
      simp only [exec, aexec]
      refine sound_bind ctx orig out0 ((ih f (Nat.le_refl _)).2 g a) fun r a' => ?_
      split
      · exact sound_ret ctx orig out0 _ a'
      · cases f with
        | zero => exact sound_none _ a'
        | succ f' =>
          simp only [execAll_eq]
          refine sound_bind ctx orig out0 (sound_execAllL (ih f' (Nat.le_succ _)) _ a') fun o a'' => ?_
          cases o with
          | some r => exact sound_ret ctx orig out0 _ a''
          | none => exact sound_ret ctx orig out0 _ a''
    | traceable inner =>
      cases f with
      | zero => unfold aexec; exact sound_none _ a
      | succ f' =>
        simp only [exec, aexec, execAll_eq]
        refine sound_bind ctx orig out0 (sound_execAllL (ih f' (Nat.le_succ _)) _ a) fun o a'' => ?_
        cases o with
        | some r => exact sound_ret ctx orig out0 _ a''
        | none => exact sound_ret ctx orig out0 _ a''
    | _ => refine sound_exec_leaf hG f _ a ?_ ?_ ?_ <;> intros <;> simp_all
  · intro e a
    cases e with
    | conjunction es =>
      simp only [conj_eq, aeval]
      exact sound_conjL (ih f (Nat.le_refl _)) _ a
    | not e' =>
      simp only [eval, aeval]
      refine sound_bind ctx orig out0 ((ih f (Nat.le_refl _)).2 e' a) fun r a' => ?_
      exact sound_ret ctx orig out0 _ a'
    | call name =>
      simp only [aeval]
      split
      · exact sound_none _ a
      · rename_i p hp
        cases f with
        | zero => exact sound_none _ a
        | succ f' =>
          intro outs ho r s' h
          simp only [eval, lookupPolicy, callPolicy_eq] at h
          simp [msimp_set, hG.config, hp] at h
          simp only at ho
          cases ho1 : acallList c O f' p.statements.toList { a with callExprContext := true } with
          | none => rw [ho1] at ho; cases ho
          | some outs1 =>
            rw [ho1] at ho
            cases hc : callL f' p.statements.toList ctx
                (({ a with callExprContext := true } : AS).toState orig out0) with
            | error e => simp only [AS.toState] at hc; rw [hc] at h; cases h
            | ok v =>
              obtain ⟨r1, s1⟩ := v
              have hc' := hc
              simp only [AS.toState] at hc; rw [hc] at h
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨a1, hm1, rfl⟩ := sound_callL (ih f' (Nat.le_succ _)) _ _ outs1 ho1 r1 s1 hc'
              obtain ⟨zs, hz, hzs⟩ := mem_bindL ho r1 a1 hm1
              simp only [ret, Option.some.injEq] at hz
              subst hz
              exact ⟨_, hzs _ (List.mem_singleton_self _), rfl⟩
    | _ => refine sound_eval_leaf hG f _ a ?_ ?_ ?_ <;> intros <;> simp_all

theorem sound_all (hG : Good c O ctx orig) : ∀ f, SoundAt c O ctx orig out0 f := by
  have : ∀ f, ∀ g ≤ f, SoundAt c O ctx orig out0 g := by
    intro f
    induction f with
    | zero => intro g hg; rw [Nat.le_zero.mp hg]; exact sound_zero
    | succ f ih =>
      intro g hg
      rcases Nat.lt_or_eq_of_le hg with hlt | heq
      · exact ih g (Nat.le_of_lt_succ hlt)
      · rw [heq]; exact sound_succ hG ih
  exact fun f => this f f (Nat.le_refl _)

end

end Company.Regions.K4.Trial
