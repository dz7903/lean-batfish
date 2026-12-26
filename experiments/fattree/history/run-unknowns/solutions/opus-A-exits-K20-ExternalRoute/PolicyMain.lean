import experiments.fattree.runs.trial.PolicySound

namespace FatTree.Proof

open LeanBatfish LeanBatfish.Policy

set_option maxHeartbeats 1000000

theorem union_eval (cctx : CommunityContext) (lit : Array Community) :
    CommunitySetExpr.eval cctx policyFuel (.union #[.input, .literal lit]) =
      .ok (unionLit cctx.input lit) := by
  have : policyFuel = 254 + 1 + 1 := rfl
  rw [this, CommunitySetExpr.eval]
  have h2 : (#[CommunitySetExpr.input, .literal lit].mapM (CommunitySetExpr.eval cctx (254+1)) :
      EvalM _) = .ok #[cctx.input, CommunitySet.ofArray lit] := by
    rw [Array.mapM_eq_mapM_toList]
    simp only [List.mapM_cons, List.mapM_nil]
    rw [CommunitySetExpr.eval, CommunitySetExpr.eval]
    rfl
  rw [h2]; rfl

theorem runs_readCommunities {c : Configuration} {k : AEnv} {ctx : Context} (hc : Ctx c k ctx)
    {o out0 : Route} {w : W} {s : State} (hG : G o out0 w s) :
    Runs readCommunities ctx s ctx.original.communities s := by
  unfold readCommunities
  refine runs_bind runs_read ?_
  rw [hc.uo]
  simp only [Bool.false_and, Bool.false_eq_true, if_false]
  refine runs_bind runs_get ?_
  rw [hG.rfi]
  exact runs_pure _

theorem runs_liftEval {α : Type} {x : EvalM α} {a : α} {ctx : Context} {s : State} (h : x = .ok a) :
    Runs (liftEval x) ctx s a s := by subst h; rfl

/-- A write that keeps what `G` tracks. -/
structure Keeps (g : Route → Route) : Prop where
  nh : ∀ r, (g r).nextHop = r.nextHop
  ap : ∀ r, (g r).asPath = r.asPath
  bs : ∀ r, (g r).bgp.isSome = r.bgp.isSome
  cm : ∀ r, (g r).communities = r.communities
  net : ∀ r, (g r).network = r.network
  proto : ∀ r, (g r).protocol = r.protocol
  nr : ∀ r, (g r).nonRouting = r.nonRouting
  gen : ∀ r, (g r).generated = r.generated

theorem keeps_modifyBgp (f : BgpAttrs → BgpAttrs) (h1 : ∀ b, (f b).asPath = b.asPath)
    (h2 : ∀ b, (f b).communities = b.communities) : Keeps (·.modifyBgp f) := by
  constructor <;> intro r <;> cases hb : r.bgp <;>
    simp [Route.modifyBgp, Route.asPath, Route.communities, hb, h1, h2]

theorem G_write {o out0 : Route} {w : W} {s : State} (hG : G o out0 w s) {g : Route → Route}
    (hg : Keeps g) :
    G o out0 w ({ s with
      output := g s.output
      intermediate := if s.writeToIntermediate = true then s.intermediate.map g else s.intermediate } : State) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hG
  exact ⟨by simp [h1, h2], h2, h3, h4, h5, h6, by rw [hg.nh, h7], by rw [hg.ap, h8],
    by rw [hg.bs, h9], by rw [hg.cm, h10], by rw [hg.net, h11], by rw [hg.proto, h12],
    by rw [hg.nr, h13], by rw [hg.gen, h14]⟩

theorem G_comm {o out0 : Route} {w : W} {s : State} (hG : G o out0 w s) (lit : Array Community) :
    G o out0 (some lit) ({ s with
      output := s.output.modifyBgp ({ · with communities := unionLit o.communities lit })
      intermediate := if s.writeToIntermediate = true then
        s.intermediate.map (·.modifyBgp ({ · with communities := unionLit o.communities lit }))
        else s.intermediate } : State) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hG
  refine ⟨by simp [h1, h2], h2, h3, h4, h5, h6, h7, ?_, ?_, ?_, h11, h12, h13, h14⟩
  · rw [← h8]; cases hb : s.output.bgp <;> simp [Route.modifyBgp, Route.asPath, hb]
  · rw [← h9]; cases hb : s.output.bgp <;> simp [Route.modifyBgp, hb]
  · cases hb : s.output.bgp with
    | none => simp [hb] at h9
    | some b => simp [Route.modifyBgp, Route.communities, hb, commsW]

theorem sound_all {c : Configuration} {k : AEnv} {ctx : Context} (hc : Ctx c k ctx)
    (out0 : Route) : ∀ fuel,
    (∀ stmts w s outs, G ctx.original out0 w s → aExecAll c k fuel stmts w = some outs →
      ∃ o s', Runs (execAll fuel stmts) ctx s o s' ∧ ∃ w', (w', o) ∈ outs ∧ G ctx.original out0 w' s') ∧
    (∀ p w s outs, G ctx.original out0 w s → aCallPolicy c k fuel p w = some outs →
      ∃ r s', Runs (callPolicy fuel p) ctx s r s' ∧ ∃ w', (w', r) ∈ outs ∧ G ctx.original out0 w' s') ∧
    (∀ st w s outs, G ctx.original out0 w s → aExec c k fuel st w = some outs →
      ∃ r s', Runs (exec fuel st) ctx s r s' ∧ ∃ w', (w', r) ∈ outs ∧ G ctx.original out0 w' s') ∧
    (∀ e w s outs, G ctx.original out0 w s → aEval c k fuel e w = some outs →
      ∃ r s', Runs (eval fuel e) ctx s r s' ∧ ∃ w', (w', r) ∈ outs ∧ G ctx.original out0 w' s')
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all [aExecAll, aCallPolicy, aExec, aEval]
  | fuel + 1 => by
    obtain ⟨hAll, hCall, hExec, hEval⟩ := sound_all hc out0 fuel
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro stmts w s outs hG h
      simp only [aExecAll] at h
      obtain ⟨o, s', hrun, w', hw', hG'⟩ := loop_sound' (G ctx.original out0) ctx (exec fuel)
        (fun st w => aExec c k fuel st w) stopAll some stmts.toList
        (fun x _ w s outs hG h => hExec x w s outs hG h) w s outs hG h
      refine ⟨o, s', ?_, w', hw', hG'⟩
      rw [execAll]
      refine runs_bind (a := (o.map some, ())) (s1 := s') ?_ ?_
      · rw [← Array.forIn_toList]
        apply hrun
        intro x acc
        simp only [body, stopAll]
        congr 1; funext r
        by_cases hr : (r.exit || r.ret) = true <;> simp [hr]
      · cases o <;> exact runs_pure _
    · intro p w s outs hG h
      simp only [aCallPolicy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨os, h, rfl⟩ := h
      obtain ⟨o, s', hrun, w', hw', hG'⟩ := loop_sound' (G ctx.original out0) ctx (exec fuel)
        (fun st w => aExec c k fuel st w) stopCall id p.statements.toList
        (fun x _ w s outs hG h => hExec x w s outs hG h) w s os hG h
      refine ⟨o.getD { value := false, fallThrough := true }, s', ?_, w', ?_, hG'⟩
      · rw [callPolicy]
        refine runs_bind (a := (o.map id, ())) (s1 := s') ?_ ?_
        · rw [← Array.forIn_toList]
          apply hrun
          intro x acc
          simp only [body, stopCall]
          congr 1; funext r
          by_cases h1 : r.exit = true <;> by_cases h2 : r.ret = true <;> simp [h1, h2]
        · cases o with
          | some r => exact runs_pure _
          | none =>
            refine runs_bind runs_get ?_
            simp only [hG'.da]
            exact runs_pure _
      · exact List.mem_map.2 ⟨(w', o), hw', rfl⟩
    · intro st w s outs hG h
      cases st with
      | static t =>
        simp only [aExec, Option.map_eq_some_iff] at h
        obtain ⟨r, hr, rfl⟩ := h
        refine ⟨r, s, ?_, w, by simp, hG⟩
        rw [exec]
        cases t <;> simp [staticA] at hr <;> subst hr <;> try exact runs_pure _
        refine runs_bind runs_get ?_
        rw [hG.lda]; exact runs_pure _
      | ifThen guard ts fs =>
        simp only [aExec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨gs, hgs, rs, hrs, rfl⟩ := h
        obtain ⟨g, s1, hg, w1, hw1, hG1⟩ := hEval guard w s gs hG hgs
        obtain ⟨ys, hys, hmem⟩ := mapM_some_mem hrs hw1
        simp only at hys
        rw [exec]
        by_cases hex : g.exit = true
        · rw [if_pos hex] at hys
          cases hys
          refine ⟨g, s1, runs_bind hg ?_, w1, List.mem_flatten.2 ⟨_, hmem, by simp⟩, hG1⟩
          simp only [hex, if_true]; exact runs_pure _
        · rw [if_neg hex, Option.map_eq_some_iff] at hys
          obtain ⟨os, hos, rfl⟩ := hys
          obtain ⟨o, s2, ho, w2, hw2, hG2⟩ := hAll _ w1 s1 os hG1 hos
          refine ⟨o.getD { fallThrough := true }, s2, runs_bind hg ?_, w2,
            List.mem_flatten.2 ⟨_, hmem, List.mem_map.2 ⟨(w2, o), hw2, rfl⟩⟩, hG2⟩
          simp only [hex]
          refine runs_bind ho ?_
          cases o <;> exact runs_pure _
      | comment =>
        simp only [aExec, Option.some.injEq] at h; subst h
        exact ⟨{}, s, by rw [exec]; exact runs_pure _, w, by simp, hG⟩
      | setLocalPreference e =>
        cases e <;> simp only [aExec, Option.some.injEq, reduceCtorEq] at h
        subst h
        rename_i v
        exact ⟨{}, _, by
          rw [exec]
          refine runs_bind (by exact rfl) (runs_bind (a := ()) (runs_bind runs_read ?_) (runs_pure _))
          simp only [hc.kind, OutputKind.hasBgpAttributes, if_true]
          exact runs_modify _, w, List.mem_singleton.2 rfl,
          G_write hG (keeps_modifyBgp (fun b => { b with localPreference := toU32 v })
            (fun _ => rfl) (fun _ => rfl))⟩
      | setMetric e =>
        cases e <;> simp only [aExec, Option.some.injEq, reduceCtorEq] at h
        subst h
        rename_i v
        exact ⟨{}, _, by
          rw [exec]
          exact runs_bind (by exact rfl) (runs_bind (runs_modify _) (runs_pure _)), w,
          List.mem_singleton.2 rfl, G_write hG (g := fun r => { r with metric := v.toNat })
            ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl,
            fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩
      | setWeight e =>
        simp only [aExec, Option.some.injEq] at h
        subst h
        exact ⟨{}, _, by
          rw [exec]
          refine runs_bind (a := ()) (runs_bind runs_read ?_) (runs_pure _)
          simp only [hc.kind, OutputKind.hasBgpAttributes, if_true]
          exact runs_modify _, w, List.mem_singleton.2 rfl,
          G_write hG (keeps_modifyBgp (fun b => { b with weight := toU32 e })
            (fun _ => rfl) (fun _ => rfl))⟩
      | setOrigin e =>
        simp only [aExec, Option.some.injEq] at h
        subst h
        exact ⟨{}, _, by
          rw [exec]
          refine runs_bind (a := ()) (runs_bind runs_read ?_) (runs_pure _)
          simp only [hc.kind, OutputKind.hasBgpAttributes, if_true]
          exact runs_modify _, w, List.mem_singleton.2 rfl,
          G_write hG (keeps_modifyBgp (fun b => { b with originType := e })
            (fun _ => rfl) (fun _ => rfl))⟩
      | setCommunities e =>
        simp only [aExec, Option.map_eq_some_iff] at h
        obtain ⟨lit, hlit, rfl⟩ := h
        have he := unionLitOf_eq hlit
        subst he
        refine ⟨{}, _, ?_, some lit, by simp, G_comm hG lit⟩
        rw [exec]
        refine runs_bind runs_read ?_
        simp only [hc.kind, OutputKind.hasBgpAttributes, if_true]
        refine runs_bind (a := { config := ctx.config, input := ctx.original.communities })
          (s1 := s) ?_ ?_
        · exact runs_bind runs_read (runs_bind (runs_readCommunities hc hG) (runs_pure _))
        · refine runs_bind (runs_liftEval (union_eval _ lit)) ?_
          refine runs_bind (a := ()) (runs_bind runs_read ?_) (runs_pure _)
          simp only [hc.kind, OutputKind.hasBgpAttributes, if_true]
          exact runs_modify _
      | traceable inner =>
        simp only [aExec, Option.map_eq_some_iff] at h
        obtain ⟨os, hos, rfl⟩ := h
        obtain ⟨o, s2, ho, w2, hw2, hG2⟩ := hAll inner w s os hG hos
        refine ⟨o.getD { fallThrough := true }, s2, ?_, w2, List.mem_map.2 ⟨(w2, o), hw2, rfl⟩, hG2⟩
        rw [exec]
        refine runs_bind ho ?_
        cases o <;> exact runs_pure _
      | _ => simp [aExec] at h
    · intro e w s outs hG h
      cases e with
      | static t =>
        cases t <;> simp only [aEval, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
          exact ⟨_, s, by rw [eval]; exact runs_bind runs_get (runs_pure _), w, List.mem_singleton.2 rfl, hG⟩
      | call name =>
        simp only [aEval] at h
        split at h
        · cases h
        · rename_i p hp
          rw [Option.map_eq_some_iff] at h
          obtain ⟨os, hos, rfl⟩ := h
          have hG1 : G ctx.original out0 w { s with callExprContext := true } :=
            ⟨hG.inter, hG.wti, hG.rfi, hG.lda, hG.da, hG.sup, hG.nh, hG.ap, hG.bs, hG.cm, hG.net,
              hG.proto, hG.nr, hG.gen⟩
          obtain ⟨r, s2, hr, w2, hw2, hG2⟩ := hCall p w _ os hG1 hos
          refine ⟨{ value := r.value, exit := r.exit, fallThrough := r.fallThrough },
            { s2 with callExprContext := s.callExprContext, localDefaultAction := s.localDefaultAction },
            ?_, w2, List.mem_map.2 ⟨(w2, r), hw2, rfl⟩, ?_⟩
          · rw [eval]
            refine runs_bind (a := some p) (s1 := s) ?_ ?_
            · show Runs (pure (ctx.config.routingPolicies.find? name)) ctx s _ s
              rw [hc.cfg, hp]; exact runs_pure _
            · refine runs_bind runs_get (runs_bind (runs_modify _) (runs_bind ?_
                (runs_bind (runs_modify _) (runs_pure _))))
              exact hr
          · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩ := hG2
            exact ⟨g1, g2, g3, hG.lda, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14⟩
      | conjunction es =>
        simp only [aEval, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at h
        obtain ⟨os, h, rfl⟩ := h
        obtain ⟨o, s', hrun, w', hw', hG'⟩ := loop_sound' (G ctx.original out0) ctx (eval fuel)
          (fun e w => aEval c k fuel e w) stopConj id es.toList
          (fun x _ w s outs hG h => hEval x w s outs hG h) w s os hG h
        refine ⟨o.getD { value := true }, s', ?_, w', List.mem_map.2 ⟨(w', o), hw', rfl⟩, hG'⟩
        rw [eval]
        refine runs_bind (a := (o.map id, ())) (s1 := s') ?_ ?_
        · rw [← Array.forIn_toList]
          apply hrun
          intro x acc
          simp only [body, stopConj]
          congr 1; funext r
          by_cases h1 : r.exit = true <;> by_cases h2 : (!r.value) = true <;> simp [h1, h2]
        · cases o <;> exact runs_pure _
      | matchCommunities se me =>
        cases se <;> simp only [aEval, reduceCtorEq] at h
        rw [Option.map_eq_some_iff] at h
        obtain ⟨v, hv, rfl⟩ := h
        have hv' : aCSM ({ config := ctx.config, input := ctx.original.communities } : CommunityContext).config
            k policyFuel me = some v := by simp only [hc.cfg]; exact hv
        obtain ⟨b, hb, hbv⟩ := csm_sound _ ctx.original.communities hc.comm policyFuel me v hv'
        refine ⟨{ value := b }, s, ?_, w, ?_, hG⟩
        · rw [eval]
          refine runs_bind (a := { config := ctx.config, input := ctx.original.communities })
            (s1 := s) (runs_bind runs_read (runs_bind (runs_readCommunities hc hG) (runs_pure _))) ?_
          refine runs_bind (runs_liftEval (by rfl)) ?_
          exact runs_bind (runs_liftEval hb) (runs_pure _)
        · cases v with
          | some b' => rw [hbv b' rfl]; exact List.mem_singleton.2 rfl
          | none => cases b <;> simp [branch]
      | matchPrefixSet ps =>
        cases ps <;> simp only [aEval, reduceCtorEq] at h
        rename_i name
        split at h
        · cases h
        · rename_i l hl
          simp only [Option.some.injEq] at h
          subst h
          refine ⟨{ value := l.permits ctx.original.network }, s, ?_, w, ?_, hG⟩
          · rw [eval]
            refine runs_bind runs_read ?_
            simp only [hc.cfg, hl]
            exact runs_pure _
          · cases hk : k.pfx name with
            | some b => rw [hc.pfx name b l hk hl]; simp [branch]
            | none => cases l.permits ctx.original.network <;> simp [branch]
      | _ => simp [aEval] at h

/-- What the output of a policy keeps. -/
structure OutOk (orig out0 : Route) (w : W) (o : Route) : Prop where
  nh : o.nextHop = out0.nextHop
  ap : o.asPath = out0.asPath
  bs : o.bgp.isSome = true
  cm : o.communities = commsW orig out0 w
  net : o.network = out0.network
  proto : o.protocol = out0.protocol
  nr : o.nonRouting = out0.nonRouting
  gen : o.generated = out0.generated

/-- **Soundness**: a policy the abstract interpreter evaluates gives one of its outcomes. -/
theorem process_abs {c : Configuration} {k : AEnv} {ctx : Context} (hc : Ctx c k ctx)
    (pol : RoutingPolicy) (out0 : Route) (hb : out0.bgp.isSome = true) {outs : Outs}
    (h : aCallPolicy c k policyFuel pol none = some outs) :
    ∃ w r o, (w, r) ∈ outs ∧ process ctx pol out0 = .ok { accepted := r.value, output := o } ∧
      OutOk ctx.original out0 w o := by
  have hG : G ctx.original out0 none ({ output := out0 } : State) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hb, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨r, s', hr, w', hw', hG'⟩ := (sound_all hc out0 policyFuel).2.1 pol none _ outs hG h
  refine ⟨w', r, s'.output, hw', ?_, ⟨hG'.nh, hG'.ap, hG'.bs, hG'.cm, hG'.net, hG'.proto, hG'.nr, hG'.gen⟩⟩
  unfold Runs at hr
  simp only [process, hr]
  simp [bind, Except.bind, pure, Except.pure, hG'.sup]

end FatTree.Proof
