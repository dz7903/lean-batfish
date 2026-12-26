import experiments.fattree.runs.trial.Sound2

/-!
# Soundness of the abstract interpreter: the induction on fuel
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Policy

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

section
variable (E : AEnv) (nh : NextHop) (ap : AsPath)

theorem stOk_lp {s : State} {a : Bits} (h : StOk nh ap s a) (v : Nat) :
    StOk nh ap { s with output := s.output.modifyBgp fun x => { x with localPreference := v } } a := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  refine ⟨?_, a2, a3, a4, a5, a6, ?_, ?_, a9⟩
  · intro c hc; rw [← a1 c hc]; simp only [Route.communities, Route.modifyBgp]
    cases s.output.bgp <;> rfl
  · rw [← a7]; simp only [Route.asPath, Route.modifyBgp]; cases s.output.bgp <;> rfl
  · rw [← a8]; simp only [Route.modifyBgp]; cases s.output.bgp <;> rfl

theorem exec_succ (f : Nat) (hE : ExecSound E nh ap f) (hV : EvalSound E nh ap f)
    (hA : AllSound E nh ap f) : ExecSound E nh ap (f + 1) := by
  intro st a res ctx s r s' hc hs ha hr
  obtain ⟨hcfg, hu, hk, hK, hext⟩ := hc
  cases st with
  | static t =>
    simp only [aExec, Option.map_eq_some_iff] at ha
    obtain ⟨r0, ht, rfl⟩ := ha
    simp only [exec] at hr
    exact exec_static nh ap t r0 ht ctx s a hs r s' hr
  | ifThen g ts fs =>
    simp only [aExec] at ha
    split at ha
    · rename_i gr a1 hg
      simp only [exec, bind, ReaderT.bind, StateT.bind, Except.bind] at hr
      cases hv : eval f g ctx s with
      | error e => simp [hv] at hr
      | ok v =>
        obtain ⟨rv, sv⟩ := v
        rw [hv] at hr; dsimp only at hr
        obtain ⟨h1, hs1⟩ := hV g a (gr, a1) ctx s rv sv ⟨hcfg, hu, hk, hK, hext⟩ hs hg hv
        simp only at h1; subst h1
        by_cases hx : rv.exit = true
        · rw [if_pos hx] at ha hr
          simp only [Option.some.injEq] at ha; subst ha
          simp [pure, ReaderT.pure, StateT.pure, Except.pure] at hr
          obtain ⟨rfl, rfl⟩ := hr
          exact ⟨rfl, hs1⟩
        · rw [if_neg hx] at ha hr
          simp only [bind, ReaderT.bind, StateT.bind, Except.bind] at hr
          cases hw : execAll f (if rv.value = true then ts else fs) ctx sv with
          | error e => simp [hw] at hr
          | ok w =>
            obtain ⟨rw', sw⟩ := w
            rw [hw] at hr; dsimp only at hr
            split at ha
            · rename_i r2 a2 hall
              simp only [Option.some.injEq] at ha; subst ha
              obtain ⟨h1, hs2⟩ := hA _ a1 (some r2, a2) ctx sv rw' sw ⟨hcfg, hu, hk, hK, hext⟩ hs1 hall hw
              simp only at h1; subst h1
              simp [pure, ReaderT.pure, StateT.pure, Except.pure] at hr
              obtain ⟨rfl, rfl⟩ := hr
              exact ⟨rfl, hs2⟩
            · rename_i a2 hall
              simp only [Option.some.injEq] at ha; subst ha
              obtain ⟨h1, hs2⟩ := hA _ a1 (none, a2) ctx sv rw' sw ⟨hcfg, hu, hk, hK, hext⟩ hs1 hall hw
              simp only at h1; subst h1
              simp [pure, ReaderT.pure, StateT.pure, Except.pure] at hr
              obtain ⟨rfl, rfl⟩ := hr
              exact ⟨rfl, hs2⟩
            · cases ha
    · cases ha
  | traceable inner =>
    simp only [aExec] at ha
    simp only [exec, bind, ReaderT.bind, StateT.bind, Except.bind] at hr
    cases hw : execAll f inner ctx s with
    | error e => simp [hw] at hr
    | ok w =>
      obtain ⟨rw', sw⟩ := w
      rw [hw] at hr; dsimp only at hr
      split at ha
      · rename_i r2 a2 hall
        simp only [Option.some.injEq] at ha; subst ha
        obtain ⟨h1, hs2⟩ := hA _ a (some r2, a2) ctx s rw' sw ⟨hcfg, hu, hk, hK, hext⟩ hs hall hw
        simp only at h1; subst h1
        simp [pure, ReaderT.pure, StateT.pure, Except.pure] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨rfl, hs2⟩
      · rename_i a2 hall
        simp only [Option.some.injEq] at ha; subst ha
        obtain ⟨h1, hs2⟩ := hA _ a (none, a2) ctx s rw' sw ⟨hcfg, hu, hk, hK, hext⟩ hs hall hw
        simp only at h1; subst h1
        simp [pure, ReaderT.pure, StateT.pure, Except.pure] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨rfl, hs2⟩
      · cases ha
  | setLocalPreference e =>
    cases e <;> simp only [aExec, reduceCtorEq] at ha
    simp only [Option.some.injEq] at ha; subst ha
    simp [exec, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe, MonadReaderOf.read,
      ReaderT.read, liftM, monadLift, MonadLift.monadLift, pure, ReaderT.pure, StateT.pure,
      Except.pure, get, getThe, MonadStateOf.get, StateT.get, writeBgp, write, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, hk, OutputKind.hasBgpAttributes, evalLong] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨rfl, ?_⟩
    exact stOk_modify nh ap (stOk_lp nh ap hs _) (fun s => s) rfl rfl rfl rfl rfl
  | setMetric e =>
    cases e <;> simp only [aExec, reduceCtorEq] at ha
    simp only [Option.some.injEq] at ha; subst ha
    simp [exec, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe, MonadReaderOf.read,
      ReaderT.read, liftM, monadLift, MonadLift.monadLift, pure, ReaderT.pure, StateT.pure,
      Except.pure, get, getThe, MonadStateOf.get, StateT.get, writeBgp, write, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, hk, OutputKind.hasBgpAttributes, evalLong] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨rfl, ?_⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hs
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
  | setCommunities e =>
    simp only [aExec] at ha
    split at ha
    · rename_i L hL
      have he := unionLit_eq hL; subst he
      simp only [Option.some.injEq] at ha; subst ha
      simp [exec, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe, MonadReaderOf.read,
        ReaderT.read, liftM, monadLift, MonadLift.monadLift, communityContext, readCommunities,
        liftEval, pure, ReaderT.pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get,
        StateT.get, writeBgp, write, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        hk, hu, hs.2.2.2.2.1, OutputKind.hasBgpAttributes, StateT.lift, csUnion] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨rfl, ?_⟩
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hs
      refine ⟨?_, by simpa using a2, by simpa using a3, by simpa using a4, by simpa using a5, ?_, ?_, ?_, a9⟩
      · intro c hct
        revert a8
        simp only [Route.communities, Route.modifyBgp]
        cases hb : s.output.bgp with
        | none => simp
        | some b =>
          intro _
          simp only [Option.map_some, Option.getD_some, contains_ofArray, Array.mem_append,
            Array.empty_append]
          rw [← hK c hct]
          simp only [CommunitySet.contains, ← contains_ofArray, Array.contains_iff_mem]
          simp [Route.communities]
      · exact a6
      · rw [← a7]; simp only [Route.asPath, Route.modifyBgp]; cases s.output.bgp <;> rfl
      · rw [← a8]; simp only [Route.modifyBgp]; cases s.output.bgp <;> rfl
    · cases ha
  | _ => simp [aExec] at ha


theorem eval_succ (f : Nat) (hV : EvalSound E nh ap f) (hC : CallSound E nh ap f) :
    EvalSound E nh ap (f + 1) := by
  intro e a res ctx s r s' hc hs ha hr
  obtain ⟨hcfg, hu, hk, hK, hext⟩ := hc
  cases e with
  | static t =>
    cases t <;> simp only [aEval, reduceCtorEq, Option.some.injEq] at ha <;> subst ha <;>
      simp [eval, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure,
        Except.pure, get, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
        MonadLift.monadLift] at hr <;> obtain ⟨rfl, rfl⟩ := hr <;> exact ⟨rfl, hs⟩
  | call name =>
    simp only [aEval] at ha
    split at ha
    · rename_i p hp
      simp only [Option.map_eq_some_iff] at ha
      obtain ⟨⟨r0, a0⟩, hcall, rfl⟩ := ha
      simp only [eval, lookupPolicy, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe,
        MonadReaderOf.read, ReaderT.read, liftM, monadLift, MonadLift.monadLift, pure,
        ReaderT.pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get, StateT.get, modify,
        modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, hcfg, hp] at hr
      cases hv : callPolicy f p ctx { s with callExprContext := true } with
      | error e => simp [hv] at hr
      | ok v =>
        obtain ⟨rv, sv⟩ := v
        rw [hv] at hr; dsimp only at hr
        simp only [Except.ok.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨h1, hs1⟩ := hC p a (r0, a0) ctx _ rv sv ⟨hcfg, hu, hk, hK, hext⟩
          (stOk_modify nh ap hs (fun s => { s with callExprContext := true }) rfl rfl rfl rfl rfl)
          hcall hv
        simp only at h1; subst h1
        refine ⟨rfl, ?_⟩
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hs1
        exact ⟨a1, a2, hs.2.2.1, a4, a5, a6, a7, a8, a9⟩
    · cases ha
  | conjunction es =>
    simp only [aEval] at ha
    have := conj_loop E nh ap f hV es.toList a res ctx s r s' ⟨hcfg, hu, hk, hK, hext⟩ hs ha
    simpa using this hr
  | matchCommunities se me =>
    cases se <;> simp only [aEval, reduceCtorEq] at ha
    simp only [Option.map_eq_some_iff] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    have hme := aCsm_sound E { config := ctx.config, input := ctx.original.communities }
      ctx.original.communities hcfg hK policyFuel me v hv
    simp [eval, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe, MonadReaderOf.read,
      ReaderT.read, liftM, monadLift, MonadLift.monadLift, communityContext, readCommunities,
      liftEval, pure, ReaderT.pure, StateT.pure, Except.pure, get, getThe, MonadStateOf.get,
      StateT.get, hk, hu, hs.2.2.2.2.1, OutputKind.hasBgpAttributes, StateT.lift, csInput, hme] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨rfl, hs⟩
  | matchPrefixSet ps =>
    cases ps <;> simp only [aEval, reduceCtorEq] at ha
    rename_i name
    split at ha
    · rename_i l hl
      split at ha
      · rename_i hf
        simp only [Option.some.injEq] at ha; subst ha
        simp [eval, bind, ReaderT.bind, StateT.bind, Except.bind, read, readThe,
          MonadReaderOf.read, ReaderT.read, pure, ReaderT.pure, StateT.pure, Except.pure, hcfg, hl,
          permits_false_of_fabricOnly hf hext] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact ⟨rfl, hs⟩
      · cases ha
    · cases ha
  | _ => simp [aEval] at ha


theorem all_succ (f : Nat) (hE : ExecSound E nh ap f) : AllSound E nh ap (f + 1) := by
  intro stmts a res ctx s r s' hc hs ha hr
  simp only [aAll] at ha
  have := execAll_loop E nh ap f hE stmts.toList a res ctx s r s' hc hs ha
  simpa using this hr

theorem call_succ (f : Nat) (hE : ExecSound E nh ap f) : CallSound E nh ap (f + 1) := by
  intro p a res ctx s r s' hc hs ha hr
  rw [aCall_eq] at ha
  simp only [Option.map_eq_some_iff] at ha
  obtain ⟨⟨o, a'⟩, hseq, rfl⟩ := ha
  exact callPolicy_loop E nh ap f hE _ p a o a' ctx s r s' rfl hc hs hseq hr

theorem a_sound : ∀ f, ExecSound E nh ap f ∧ EvalSound E nh ap f ∧ CallSound E nh ap f ∧
    AllSound E nh ap f := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ _ _ _ _ _ _ ha <;>
      simp [aExec, aEval, aCall, aAll] at ha
  | succ f ih =>
    obtain ⟨hE, hV, hC, hA⟩ := ih
    exact ⟨exec_succ E nh ap f hE hV hA, eval_succ E nh ap f hV hC,
      call_succ E nh ap f hE, all_succ E nh ap f hE⟩


end

/-- **Soundness of the abstraction for a whole policy run.** -/
theorem process_abs {E : AEnv} {ctx : Context} {policy : RoutingPolicy} {out : Route}
    {acc : Bool} {a : Bits} (hc : CtxOk E ctx)
    (hout : ∀ c ∈ tracked, out.communities.contains c = E.K c) (hbgp : out.bgp.isSome = true)
    (hgen : out.generated = false)
    (h : aProcess E policy = some (acc, a)) {o : Outcome}
    (hp : process ctx policy out = .ok o) :
    o.accepted = acc ∧ (∀ c ∈ tracked, o.output.communities.contains c = a c) ∧
      o.output.nextHop = out.nextHop ∧ o.output.asPath = out.asPath ∧ o.output.bgp.isSome = true ∧
      o.output.generated = false := by
  simp only [aProcess, Option.map_eq_some_iff] at h
  obtain ⟨⟨r0, a0⟩, hcall, he⟩ := h
  simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
  simp only [process, bind, Except.bind] at hp
  split at hp
  · cases hp
  · rename_i res hres
    simp only [pure, Except.pure, Except.ok.injEq] at hp; subst hp
    have hs0 : StOk out.nextHop out.asPath { output := out } E.K :=
      ⟨hout, rfl, rfl, rfl, rfl, rfl, rfl, hbgp, hgen⟩
    obtain ⟨h1, hs1⟩ := (a_sound E out.nextHop out.asPath policyFuel).2.2.1 policy E.K (r0, a0)
      ctx _ res.1 res.2 hc hs0 hcall (by simpa [ReaderT.run, StateT.run] using hres)
    simp only at h1; subst h1
    obtain ⟨a1, _, _, a4, _, a6, a7, a8, a9⟩ := hs1
    refine ⟨by simp [a4], a1, a6, a7, a8, a9⟩

end FatTree.Exits.K4.Trial
