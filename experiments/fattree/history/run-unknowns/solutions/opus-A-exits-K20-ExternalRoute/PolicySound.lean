import experiments.fattree.runs.trial.PolicyAbs

/-!
# Soundness of the abstract evaluation of routing policies
-/

namespace FatTree.Proof

open LeanBatfish LeanBatfish.Policy

/-- `x`, run in context `ctx` from state `s`, returns `a` in state `s'`. -/
def Runs {α : Type} (x : PolicyM α) (ctx : Context) (s : State) (a : α) (s' : State) : Prop :=
  (x.run ctx).run s = .ok (a, s')

theorem runs_bind {α β : Type} {x : PolicyM α} {f : α → PolicyM β} {ctx : Context}
    {s s1 s2 : State} {a : α} {b : β} (h1 : Runs x ctx s a s1) (h2 : Runs (f a) ctx s1 b s2) :
    Runs (x >>= f) ctx s b s2 := by
  unfold Runs at *
  simp only [ReaderT.run, StateT.run] at *
  show (x ctx s >>= fun (p : α × State) => f p.1 ctx p.2) = _
  rw [h1]; exact h2

theorem runs_pure {α : Type} {ctx : Context} {s : State} (a : α) :
    Runs (pure a : PolicyM α) ctx s a s := rfl

theorem runs_get {ctx : Context} {s : State} : Runs (get : PolicyM State) ctx s s s := rfl

theorem runs_read {ctx : Context} {s : State} : Runs (read : PolicyM Context) ctx s ctx s := rfl

theorem runs_modify {ctx : Context} {s : State} (f : State → State) :
    Runs (modify f : PolicyM Unit) ctx s () (f s) := rfl

/-- The communities a policy writes with `setCommunities (input ∪ lit)`. -/
def unionLit (o : CommunitySet) (lit : Array Community) : CommunitySet :=
  CommunitySet.ofArray (#[o, CommunitySet.ofArray lit].foldl (fun acc s => acc ++ s.toArray) #[])

def commsW (orig out0 : Route) : W → CommunitySet
  | none => out0.communities
  | some lit => unionLit orig.communities lit

/-- The relation between abstract and concrete states. -/
structure G (orig out0 : Route) (w : W) (s : State) : Prop where
  inter : s.intermediate = none
  wti : s.writeToIntermediate = false
  rfi : s.readFromIntermediate = false
  lda : s.localDefaultAction = false
  da : s.defaultAction = false
  sup : s.suppressed = none
  nh : s.output.nextHop = out0.nextHop
  ap : s.output.asPath = out0.asPath
  bs : s.output.bgp.isSome = true
  cm : s.output.communities = commsW orig out0 w
  net : s.output.network = out0.network
  proto : s.output.protocol = out0.protocol
  nr : s.output.nonRouting = out0.nonRouting
  gen : s.output.generated = out0.generated

theorem mapM_some_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = some ys → ∀ {x}, x ∈ l → ∃ y, f x = some y ∧ y ∈ ys
  | [], _, _, _, hx => by cases hx
  | a :: as, ys, h, x, hx => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, hb, by simp⟩
    · obtain ⟨y, hy, hm⟩ := mapM_some_mem hbs hx
      exact ⟨y, hy, by simp [hm]⟩

/-! ## Loops -/

/-- The body of a loop of the interpreter, in the form `loopA` abstracts. -/
def body {α β : Type} (f : α → PolicyM Result) (stop : Result → Option Result)
    (inj : Result → β) (x : α) (_ : Option β × Unit) : PolicyM (ForInStep (Option β × Unit)) := do
  let r ← f x
  pure (match stop r with
    | some r' => .done (some (inj r'), ())
    | none => .yield (none, ()))

theorem loop_sound0 {α β : Type} (P : W → State → Prop) (ctx : Context)
    (f : α → PolicyM Result) (step : α → W → Option Outs) (stop : Result → Option Result)
    (inj : Result → β) :
    ∀ (l : List α),
    (∀ x ∈ l, ∀ w s outs, P w s → step x w = some outs →
      ∃ r s', Runs (f x) ctx s r s' ∧ ∃ w', (w', r) ∈ outs ∧ P w' s') →
    ∀ w s outs, P w s → loopA step stop l w = some outs →
      ∃ o s', Runs (forIn l ((none : Option β), ()) (body f stop inj)) ctx s (o.map inj, ()) s' ∧
        ∃ w', (w', o) ∈ outs ∧ P w' s'
  | [], _, w, s, outs, hP, h => by
    simp only [loopA, Option.some.injEq] at h
    subst h
    exact ⟨none, s, rfl, w, by simp, hP⟩
  | x :: xs, hstep, w, s, outs, hP, h => by
    simp only [loopA, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨outs1, h1, rs, hrs, rfl⟩ := h
    obtain ⟨r, s1, hr, w1, hw1, hP1⟩ := hstep x (by simp) w s outs1 hP h1
    obtain ⟨ys, hys, hmem⟩ := mapM_some_mem hrs hw1
    rw [List.forIn_cons]
    cases hst : stop r with
    | some r' =>
      rw [hst] at hys
      simp only [Option.some.injEq] at hys
      subst hys
      refine ⟨some r', s1, ?_, w1, ?_, hP1⟩
      · refine runs_bind (runs_bind hr (runs_pure _)) ?_
        simp only [hst]
        exact runs_pure _
      · exact List.mem_flatten.2 ⟨_, hmem, by simp⟩
    | none =>
      rw [hst] at hys
      obtain ⟨o, s', hrun, w', hw', hP'⟩ :=
        loop_sound0 P ctx f step stop inj xs (fun y hy => hstep y (by simp [hy])) w1 s1 ys hP1 hys
      refine ⟨o, s', ?_, w', List.mem_flatten.2 ⟨_, hmem, hw'⟩, hP'⟩
      refine runs_bind (runs_bind hr (runs_pure _)) ?_
      simp only [hst]
      exact hrun

end FatTree.Proof

namespace FatTree.Proof

open LeanBatfish LeanBatfish.Policy

/-! ## Community matches -/

/-- The communities `cs` agree with what `k` knows. -/
def AgreeC (k : AEnv) (cs : CommunitySet) : Prop := ∀ x b, k.comm x = some b → cs.contains x = b

theorem hasCommunity_eval (ctx : CommunityContext) (fuel : Nat) (x : Community) (s : CommunitySet) :
    CommunitySetMatchExpr.eval ctx (fuel + 2) (.hasCommunity (.is x)) s = pure (s.contains x) := by
  rw [CommunitySetMatchExpr.eval]
  simp [CommunityMatchExpr.eval, CommunitySet.contains, Array.contains]
  congr 2
  funext y
  rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact eq_comm

theorem acl_sound (ctx : CommunityContext) (fuel : Nat) (s : CommunitySet) :
    ∀ (lines : List (LineAction × CommunitySetMatchExpr)) (v : Option Bool),
    (∀ l ∈ lines, ∀ v, aCSM ctx.config k fuel l.2 = some v →
      ∃ b, CommunitySetMatchExpr.eval ctx fuel l.2 s = .ok b ∧ ∀ b', v = some b' → b = b') →
    aclA (lines.map fun (a, e) => (a, aCSM ctx.config k fuel e)) = some v →
    ∃ o, (forIn (m := EvalM) lines ((none : Option Bool), ()) fun x _ =>
            match x with
            | (action, e) => do
              let d ← CommunitySetMatchExpr.eval ctx fuel e s
              if d = true then pure (ForInStep.done (some (action == LineAction.permit), ()))
                else pure (ForInStep.yield (none, ()))) = .ok (o, ()) ∧
      ∀ b', v = some b' → o.getD false = b'
  | [], v, _, h => by
    simp only [List.map_nil, aclA, Option.some.injEq] at h
    subst h
    exact ⟨none, rfl, by simp⟩
  | (a, e) :: rest, v, hall, h => by
    simp only [List.map_cons] at h
    rw [List.forIn_cons]
    cases he : aCSM ctx.config k fuel e with
    | none => rw [he] at h; simp [aclA] at h
    | some ve =>
      obtain ⟨b, hb, hbv⟩ := hall (a, e) (by simp) ve he
      have hrest := fun l hl => hall l (List.mem_cons_of_mem _ hl)
      simp only [hb]
      cases b with
      | true =>
        refine ⟨some (a == .permit), rfl, ?_⟩
        rw [he] at h
        cases ve with
        | some bv =>
          have := hbv bv rfl; subst this
          simp only [aclA, Option.some.injEq] at h; subst h; simp
        | none =>
          simp only [aclA, Option.map_eq_some_iff] at h
          obtain ⟨_, _, rfl⟩ := h; simp
      | false =>
        rw [he] at h
        cases ve with
        | some bv =>
          have := hbv bv rfl; subst this
          simp only [aclA] at h
          exact acl_sound ctx fuel s rest v hrest h
        | none =>
          simp only [aclA, Option.map_eq_some_iff] at h
          obtain ⟨v', hv', rfl⟩ := h
          obtain ⟨o, ho, _⟩ := acl_sound ctx fuel s rest v' hrest hv'
          exact ⟨o, ho, by simp⟩

theorem csm_sound (ctx : CommunityContext) (s : CommunitySet) (hs : AgreeC k s) :
    ∀ fuel e v, aCSM ctx.config k fuel e = some v →
      ∃ b, CommunitySetMatchExpr.eval ctx fuel e s = .ok b ∧ ∀ b', v = some b' → b = b'
  | 0, e, v, h => by cases e <;> simp [aCSM] at h
  | fuel + 1, e, v, h => by
    match fuel, e with
    | fuel + 1, .hasCommunity (.is x) =>
      simp only [aCSM, Option.some.injEq] at h
      subst h
      refine ⟨s.contains x, hasCommunity_eval ctx fuel x s, ?_⟩
      intro b' hb'; exact hs x b' hb'
    | fuel, .reference name =>
      simp only [aCSM] at h
      rw [CommunitySetMatchExpr.eval]
      split at h
      · rename_i e' he'
        simp only [he']
        exact csm_sound ctx s hs fuel e' v h
      · cases h
    | fuel, .acl lines =>
      simp only [aCSM] at h
      rw [CommunitySetMatchExpr.eval]
      rw [← Array.forIn_toList]
      obtain ⟨o, ho, hov⟩ := acl_sound (k := k) ctx fuel s lines.toList v
        (fun l _ v hv => csm_sound ctx s hs fuel l.2 v hv) h
      refine ⟨o.getD false, ?_, hov⟩
      rw [ho]
      cases o <;> rfl
    | fuel, .hasCommunity m =>
      cases fuel <;> cases m <;> simp [aCSM] at h
      exact ⟨_, hasCommunity_eval _ _ _ _, fun b' hb' => hs _ b' (h ▸ hb')⟩
    | fuel, .hasSize _ => simp [aCSM] at h
    | fuel, .matchAll _ => simp [aCSM] at h
    | fuel, .matchAny _ => simp [aCSM] at h
    | fuel, .not _ => simp [aCSM] at h
    | fuel, .regex _ _ => simp [aCSM] at h

end FatTree.Proof

namespace FatTree.Proof

open LeanBatfish LeanBatfish.Policy

theorem loop_sound {α β : Type} (P : W → State → Prop) (ctx : Context)
    (f : α → PolicyM Result) (step : α → W → Option Outs) (stop : Result → Option Result)
    (inj : Result → β) (l : List α)
    (hstep : ∀ x ∈ l, ∀ w s outs, P w s → step x w = some outs →
      ∃ r s', Runs (f x) ctx s r s' ∧ ∃ w', (w', r) ∈ outs ∧ P w' s')
    (w : W) (s : State) (outs : List (W × Option Result)) (hP : P w s)
    (h : loopA step stop l w = some outs)
    (body' : α → Option β × Unit → PolicyM (ForInStep (Option β × Unit)))
    (hb : ∀ x acc, body' x acc = body f stop inj x acc) :
    ∃ o s', Runs (forIn l ((none : Option β), ()) body') ctx s (o.map inj, ()) s' ∧
      ∃ w', (w', o) ∈ outs ∧ P w' s' := by
  have : body' = body f stop inj := funext fun x => funext fun acc => hb x acc
  subst this
  exact loop_sound0 P ctx f step stop inj l hstep w s outs hP h

/-- The context of a policy run that the abstract interpreter assumes. -/
structure Ctx (c : Configuration) (k : AEnv) (ctx : Context) : Prop where
  cfg : ctx.config = c
  uo : ctx.useOutputAttributes = false
  kind : ctx.outputKind = .bgp
  comm : AgreeC k ctx.original.communities
  pfx : ∀ n b l, k.pfx n = some b → c.routeFilterLists.find? n = some l →
    l.permits ctx.original.network = b

theorem runs_match_opt {β : Type} {ctx : Context} {s : State} (o : Option β) (d : β) :
    Runs (match o with | some r => pure r | none => pure d : PolicyM β) ctx s (o.getD d) s := by
  cases o <;> rfl

theorem mem_flatten_mapM {α γ : Type} {f : α → Option (List γ)} {l : List α} {rs : List (List γ)}
    (h : l.mapM f = some rs) {x : α} (hx : x ∈ l) {ys : List γ} (hf : f x = some ys) {y : γ}
    (hy : y ∈ ys) : y ∈ rs.flatten := by
  obtain ⟨ys', hys', hm⟩ := mapM_some_mem h hx
  rw [hf] at hys'; cases hys'
  exact List.mem_flatten.2 ⟨_, hm, hy⟩

end FatTree.Proof

namespace FatTree.Proof
open LeanBatfish LeanBatfish.Policy

theorem loop_sound' {α β : Type} (P : W → State → Prop) (ctx : Context)
    (f : α → PolicyM Result) (step : α → W → Option Outs) (stop : Result → Option Result)
    (inj : Result → β) (l : List α)
    (hstep : ∀ x ∈ l, ∀ w s outs, P w s → step x w = some outs →
      ∃ r s', Runs (f x) ctx s r s' ∧ ∃ w', (w', r) ∈ outs ∧ P w' s')
    (w : W) (s : State) (outs : List (W × Option Result)) (hP : P w s)
    (h : loopA step stop l w = some outs) :
    ∃ o s', (∀ body' : α → Option β × Unit → PolicyM (ForInStep (Option β × Unit)),
      (∀ x acc, body' x acc = body f stop inj x acc) →
      Runs (forIn l ((none : Option β), ()) body') ctx s (o.map inj, ()) s') ∧
      ∃ w', (w', o) ∈ outs ∧ P w' s' := by
  obtain ⟨o, s', hrun, w', hw', hP'⟩ := loop_sound0 P ctx f step stop inj l hstep w s outs hP h
  refine ⟨o, s', fun body' hb => ?_, w', hw', hP'⟩
  have : body' = body f stop inj := funext fun x => funext fun acc => hb x acc
  subst this
  exact hrun

end FatTree.Proof
