import LeanBatfishLib.Smt.Staged.Resolve
import LeanBatfishLib.Smt.Normalize

/-!
# The residual program runs as the interpreter does

`SimR ci R x y` relates a computation `x` of the policy interpreter to a computation `y` of
the resolver: from every state without intermediate attributes in use, with the flags the
resolver holds, `x` and the residual program of `y` give related results, the same output
route and flags, or the same error; nothing is said where the residual program is
`unsupported`. `sim` proves it of every function of the interpreter, by induction on the fuel.
-/

namespace LeanBatfish.Staged

open LeanBatfish LeanBatfish.Policy

variable {α β γ δ : Type} {ci : CtxInfo}

/-- The results of the interpreter and of a residual program agree. -/
def Rel (R : α → β → Prop) (inter : Option Route) :
    Except String (α × State) → Except (Option String) ((β × Flags) × Route) → Prop
  | _, .error none => True
  | .ok p, .ok q => R p.1 q.1.1 ∧ p.2 = q.1.2.state q.2 inter
  | .error e, .error (some e') => e = e'
  | _, _ => False

@[simp] theorem Rel_unsup {R : α → β → Prop} {inter : Option Route}
    {x : Except String (α × State)} : Rel R inter x (.error none) := by
  cases x <;> trivial

@[simp] theorem Rel_ok {R : α → β → Prop} {inter : Option Route} {p : α × State}
    {q : (β × Flags) × Route} :
    Rel R inter (.ok p) (.ok q) ↔ R p.1 q.1.1 ∧ p.2 = q.1.2.state q.2 inter := Iff.rfl

@[simp] theorem Rel_error {R : α → β → Prop} {inter : Option Route} {e e' : String} :
    Rel R inter (.error e : Except String (α × State)) (.error (some e')) ↔ e = e' := Iff.rfl

@[simp] theorem Rel_ok_error {R : α → β → Prop} {inter : Option Route} {p : α × State}
    {e : String} : Rel R inter (.ok p) (.error (some e)) ↔ False := Iff.rfl

@[simp] theorem Rel_error_ok {R : α → β → Prop} {inter : Option Route} {e : String}
    {q : (β × Flags) × Route} :
    Rel R inter (.error e : Except String (α × State)) (.ok q) ↔ False := Iff.rfl

/-- The interpreter's computation `x` and the resolver's `y` agree. -/
def SimR (ci : CtxInfo) (R : α → β → Prop) (x : PolicyM α) (y : RM β) : Prop :=
  ∀ (φ : Flags) (orig out : Route) (inter : Option Route), ci.netOk orig →
    Rel R inter ((x.run (ci.ctx orig)).run (φ.state out inter)) ((y.run φ).den orig out)

abbrev Sim (ci : CtxInfo) (x : PolicyM α) (y : RM α) : Prop := SimR ci Eq x y

theorem SimR.pure {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    SimR ci R (pure a) (pure b) := by
  intro φ orig out inter hn
  exact ⟨h, rfl⟩

theorem run_bind (x : PolicyM α) (f : α → PolicyM γ) (ctx : Context) (s : State) :
    ((x >>= f).run ctx).run s = ((x.run ctx).run s >>= fun p => ((f p.1).run ctx).run p.2) := by
  simp only [ReaderT.run_bind, StateT.run_bind]

theorem ok_bind {ε : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem rm_run_bind (y : RM β) (g : β → RM δ) (φ : Flags) :
    (y >>= g).run φ = (y.run φ).bind fun q => (g q.1).run q.2 := rfl

theorem SimR.bind {R : α → β → Prop} {Q : γ → δ → Prop} {x : PolicyM α} {y : RM β}
    {f : α → PolicyM γ} {g : β → RM δ}
    (hx : SimR ci R x y) (hf : ∀ a b, R a b → SimR ci Q (f a) (g b)) :
    SimR ci Q (x >>= f) (y >>= g) := by
  intro φ orig out inter hn
  have h := hx φ orig out inter hn
  rw [run_bind, rm_run_bind, Tree.den_bind]
  generalize (x.run (ci.ctx orig)).run (φ.state out inter) = cx at h ⊢
  generalize (y.run φ).den orig out = cy at h ⊢
  cases cy with
  | error e' =>
    cases e' with
    | none => exact Rel_unsup
    | some e' =>
      cases cx with
      | error e => exact h
      | ok p => exact h.elim
  | ok q =>
    cases cx with
    | error e => exact h.elim
    | ok p =>
      obtain ⟨hR, hs⟩ := h
      have := hf p.1 q.1.1 hR q.1.2 orig q.2 inter hn
      rw [← hs] at this
      exact this

theorem Sim.bind {Q : γ → δ → Prop} {x : PolicyM α} {y : RM α}
    {f : α → PolicyM γ} {g : α → RM δ}
    (hx : Sim ci x y) (hf : ∀ a, SimR ci Q (f a) (g a)) :
    SimR ci Q (x >>= f) (y >>= g) :=
  SimR.bind hx fun a _ h => h ▸ hf a

theorem SimR.unsup {R : α → β → Prop} {x : PolicyM α} {why : String} :
    SimR ci R x (unsup why) := fun _ _ _ _ _ => Rel_unsup

theorem SimR.throw {R : α → β → Prop} {msg : String} :
    SimR ci R (throw msg) (failR msg) := fun _ _ _ _ _ => rfl

/-- Loops: bodies that agree give loops that agree. -/
theorem Sim.forIn_list (f : γ → δ → PolicyM (ForInStep δ)) (g : γ → δ → RM (ForInStep δ))
    (h : ∀ a b, Sim ci (f a b) (g a b)) (l : List γ) (init : δ) :
    Sim ci (forIn l init f) (forIn l init g) := by
  induction l generalizing init with
  | nil => exact SimR.pure rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.forIn_cons]
    refine Sim.bind (h a init) fun r => ?_
    cases r with
    | done b => exact SimR.pure rfl
    | yield b => exact ih b

theorem Sim.forIn (f : γ → δ → PolicyM (ForInStep δ)) (g : γ → δ → RM (ForInStep δ))
    (h : ∀ a b, Sim ci (f a b) (g a b)) (xs : Array γ) (init : δ) :
    Sim ci (forIn xs init f) (forIn xs init g) := by
  rw [← Array.forIn_toList, ← Array.forIn_toList]
  exact Sim.forIn_list f g h _ _

theorem SimR.ite {R : α → β → Prop} (c : Prop) [Decidable c] {a b : PolicyM α} {a' b' : RM β}
    (ha : c → SimR ci R a a') (hb : ¬ c → SimR ci R b b') :
    SimR ci R (if c then a else b) (if c then a' else b') := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

/-- Reading the state: the resolver holds its flags. -/
theorem sim_get :
    SimR ci (fun s φ => ∃ out inter, s = φ.state out inter) (get : PolicyM State) (get : RM Flags) :=
  fun _ _ out inter _ => ⟨⟨out, inter, rfl⟩, rfl⟩

theorem sim_modify (f : State → State) (g : Flags → Flags)
    (h : ∀ φ out inter, f (φ.state out inter) = (g φ).state out inter) :
    Sim ci (modify f) (modify g) :=
  fun φ _ out inter _ => ⟨rfl, h φ out inter⟩

/-- Reading the context, which the resolver knows but for the route. -/
theorem SimR.read_bind {R : α → β → Prop} {f : Context → PolicyM α} {y : RM β}
    (h : ∀ orig, SimR ci R (f (ci.ctx orig)) y) : SimR ci R (read >>= f) y :=
  fun φ orig out inter hn => h orig φ orig out inter hn

theorem sim_lookup (name : String) : Sim ci (lookupPolicy name) (rLookup ci name) :=
  fun _ _ _ _ _ => ⟨rfl, rfl⟩

/-- A boolean expression that only tests the route. -/
theorem sim_test (c : Cond) (x : PolicyM Result)
    (hx : ∀ (φ : Flags) (orig out : Route) (inter : Option Route), ci.netOk orig →
      (x.run (ci.ctx orig)).run (φ.state out inter) =
        .ok ({ value := c.holds orig out }, φ.state out inter)) :
    Sim ci x (do let b ← branch c; pure { value := b }) := by
  intro φ orig out inter hn
  rw [hx φ orig out inter hn]
  show Rel Eq inter _ (if c.holds orig out = true then _ else _)
  cases c.holds orig out <;> exact ⟨rfl, rfl⟩

/-! ## Static values -/

theorem sim_session : Sim ci session (rSession ci) := by
  intro φ orig out inter hn
  rcases ci with ⟨cfg, dir, uoa, sess, kind⟩
  cases sess
  · rfl
  · exact ⟨rfl, rfl⟩

theorem sim_as (e : AsExpr) : Sim ci (evalAs e) (rAs ci e) := by
  cases e with
  | explicit asn => exact SimR.pure rfl
  | localAs => exact Sim.bind sim_session fun s => SimR.pure rfl
  | remoteAs => exact Sim.bind sim_session fun s => SimR.pure rfl
  | lastAs => exact SimR.unsup
  | autoAs =>
    intro φ orig out inter hn
    rcases ci with ⟨cfg, dir, uoa, sess, kind⟩
    cases dir
    · exact Rel_unsup
    · cases sess
      · rfl
      · exact ⟨rfl, rfl⟩

theorem sim_long (e : LongExpr) : Sim ci (evalLong e) (rLong ci e) := by
  cases e with
  | literal v => exact SimR.pure rfl
  | asnValue e => exact Sim.bind (sim_as e) fun s => SimR.pure rfl
  | uint32HighLow => exact SimR.throw
  | _ => exact SimR.unsup

/-- A value the resolver computes without the route is what the interpreter computes. -/
theorem evalLong_pure {e : LongExpr} {v : Int} (h : rLongPure ci e = some v) (orig : Route)
    (s : State) : ((evalLong e).run (ci.ctx orig)).run s = .ok (v, s) := by
  rcases ci with ⟨cfg, dir, uoa, sess, kind⟩
  cases e with
  | literal w => cases h; rfl
  | asnValue a =>
    cases a with
    | explicit asn => cases h; rfl
    | localAs => cases sess <;> cases h; rfl
    | remoteAs => cases sess <;> cases h; rfl
    | _ => cases h
  | _ => cases h

theorem sim_mapL (f : γ → PolicyM δ) (g : γ → RM δ) (h : ∀ a, Sim ci (f a) (g a)) (l : List γ) :
    Sim ci (l.mapM f) (mapL g l) := by
  induction l with
  | nil => exact SimR.pure rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    exact Sim.bind (h a) fun b => Sim.bind ih fun bs => SimR.pure rfl

theorem sim_asList (e : AsPathListExpr) : Sim ci (evalAsList e) (rAsList ci e) := by
  cases e with
  | literal es =>
    show Sim ci (es.mapM evalAs) _
    rw [Array.mapM_eq_mapM_toList, map_eq_pure_bind]
    exact Sim.bind (sim_mapL _ _ sim_as _) fun l => SimR.pure rfl
  | multiplied e n => exact Sim.bind (sim_as e) fun a => SimR.pure rfl

theorem sim_nextHop (e : NextHopExpr) : Sim ci (evalNextHop e) (rNextHop ci e) := by
  cases e with
  | discard => exact SimR.pure rfl
  | ip ips =>
    show Sim ci (if h : ips.size = 1 then _ else _) (if h : ips.size = 1 then _ else _)
    split
    · exact SimR.pure rfl
    · exact SimR.throw
  | self => exact fun _ _ _ _ _ => ⟨rfl, rfl⟩
  | unchanged => exact SimR.unsup
  | bgpPeerAddress => exact Sim.bind sim_session fun s => SimR.pure rfl

theorem sim_admin (e : AdminCostExpr) : Sim ci (evalAdmin e) (rAdmin e) := by
  cases e with
  | literal v => exact SimR.pure rfl
  | _ => exact SimR.unsup

/-! ## Communities and AS paths -/

theorem commMatch_sound {c : Configuration} : ∀ (fuel : Nat) (m : CommunityMatchExpr) (d : Community),
    rCommMatch c fuel m = some d → ∀ (input : CommunitySet) (x : Community),
      m.eval ⟨c, input⟩ fuel x = .ok (x == d)
  | 0, _, _, h => by cases h
  | fuel + 1, m, d, h => by
    intro input x
    cases m with
    | is c' => cases h; rfl
    | reference name =>
      simp only [rCommMatch] at h
      rw [CommunityMatchExpr.eval]
      cases hf : c.communityMatchExprs.find? name with
      | none => simp [hf] at h
      | some e => simp only [hf] at h ⊢; exact commMatch_sound fuel e d h input x
    | _ => cases h

/-- The loop over an access list's lines computes the test `rSetLines` leaves. -/
theorem setLines_sound {f : CommunitySetMatchExpr → EvalM Bool}
    {g : CommunitySetMatchExpr → Option CTest} {s : CommunitySet}
    (hfg : ∀ e t, g e = some t → f e = .ok (t.holds s)) :
    ∀ (lines : List (LineAction × CommunitySetMatchExpr)) (t : CTest),
      rSetLines g lines = some t →
      (do for (action, e) in lines do
            if ← f e then return action == .permit
          return false : EvalM Bool) = .ok (t.holds s)
  | [], t, h => by cases h; rfl
  | (action, e) :: rest, t, h => by
    simp only [rSetLines] at h
    cases he : g e with
    | none => simp [he] at h
    | some te =>
      cases hr : rSetLines g rest with
      | none => simp [he, hr] at h
      | some tr =>
        simp only [he, hr, Option.some.injEq] at h
        have ih := setLines_sound hfg rest tr hr
        subst h
        simp only [List.forIn_cons, hfg e te he, bind, Except.bind] at ih ⊢
        cases hb : te.holds s
        · simp only [Bool.false_eq_true, ite_false]
          refine ih.trans ?_
          cases action <;> simp [CTest.holds, hb]
        · cases action <;> simp [CTest.holds, hb] <;> rfl

theorem setMatch_sound {c : Configuration} : ∀ (fuel : Nat) (m : CommunitySetMatchExpr) (t : CTest),
    rSetMatch c fuel m = some t → ∀ (input s : CommunitySet),
      m.eval ⟨c, input⟩ fuel s = .ok (t.holds s)
  | 0, _, _, h => by cases h
  | fuel + 1, m, t, h => by
    intro input s
    cases m with
    | hasCommunity m =>
      simp only [rSetMatch, Option.map_eq_some_iff] at h
      obtain ⟨d, hd, rfl⟩ := h
      rw [CommunitySetMatchExpr.eval]
      have : (fun x => m.eval ⟨c, input⟩ fuel x) = fun x => pure (x == d) :=
        funext (commMatch_sound fuel m d hd input)
      rw [this, LeanBatfish.Smt.anyM_is]
      rfl
    | not e =>
      simp only [rSetMatch, Option.map_eq_some_iff] at h
      obtain ⟨t', ht', rfl⟩ := h
      rw [CommunitySetMatchExpr.eval, setMatch_sound fuel e t' ht' input s]
      rfl
    | reference name =>
      simp only [rSetMatch] at h
      rw [CommunitySetMatchExpr.eval]
      cases hf : c.communitySetMatchExprs.find? name with
      | none => simp [hf] at h
      | some e => simp only [hf] at h ⊢; exact setMatch_sound fuel e t h input s
    | acl lines =>
      simp only [rSetMatch] at h
      rw [CommunitySetMatchExpr.eval, ← Array.forIn_toList]
      exact setLines_sound (fun e t he => setMatch_sound fuel e t he input s) _ t h
    | _ => cases h

theorem regexFind_ok {re : String} {r : Regex} (h : Regex.parse re = .ok r) (s : String) :
    regexFind re s = .ok (r.find s) := by
  unfold regexFind
  rw [h]
  rfl

theorem parts_foldl (input : CommunitySet) : ∀ (parts : List CSet) (acc : Array Community),
    (parts.map (·.eval input)).foldl (fun acc s => acc ++ s.toArray) acc =
      acc ++ ((parts.foldr CSet.cons CSet.nil).eval input).toArray
  | [], acc => by simp [CSet.eval]
  | p :: rest, acc => by
    simp only [List.map_cons, List.foldl_cons, List.foldr_cons, CSet.eval]
    rw [parts_foldl input rest]
    simp [Array.append_assoc]

theorem setExpr_sound {c : Configuration} : ∀ (fuel : Nat) (e : CommunitySetExpr) (cs : CSet),
    rSetExpr c fuel e = some cs → ∀ (input : CommunitySet),
      e.eval ⟨c, input⟩ fuel = .ok (cs.eval input)
  | 0, _, _, h => by cases h
  | fuel + 1, e, cs, h => by
    intro input
    cases e with
    | input => cases h; rfl
    | literal xs => cases h; rfl
    | union es =>
      simp only [rSetExpr, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨parts, hparts, rfl⟩ := h
      have hl : ∀ (l : List CommunitySetExpr) (ps : List CSet), l.mapM (rSetExpr c fuel) = some ps →
          l.mapM (fun e => e.eval ⟨c, input⟩ fuel) = .ok (ps.map (·.eval input)) := by
        intro l
        induction l with
        | nil => intro ps h; simp at h; subst h; rfl
        | cons a l ih =>
          intro ps h
          simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨p, hp, ps', hps', rfl⟩ := h
          rw [List.mapM_cons, setExpr_sound fuel a p hp input, ih ps' hps']
          rfl
      rw [CommunitySetExpr.eval, Array.mapM_eq_mapM_toList, hl _ _ hparts]
      show Except.ok (CommunitySet.ofArray ((parts.map (·.eval input)).toArray.foldl _ #[])) = _
      rw [List.foldl_toArray, parts_foldl]
      simp [CSet.eval]
    | exprReference name =>
      simp only [rSetExpr] at h
      rw [CommunitySetExpr.eval]
      cases hf : c.communitySetExprs.find? name with
      | none => simp [hf] at h
      | some e => simp only [hf] at h ⊢; exact setExpr_sound fuel e cs h input
    | setReference name =>
      simp only [rSetExpr, Option.map_eq_some_iff] at h
      obtain ⟨xs, hxs, rfl⟩ := h
      rw [CommunitySetExpr.eval]
      simp only [hxs]
      rfl
    | _ => cases h

theorem permits_cons (n : String) (a : AsPathAccessListLine) (rest : List AsPathAccessListLine)
    (p : AsPath) :
    AsPathAccessList.permits ⟨n, (a :: rest).toArray⟩ p =
      (regexFind a.regex p.render >>= fun b =>
        if b then pure (a.action == .permit) else AsPathAccessList.permits ⟨n, rest.toArray⟩ p) := by
  simp only [AsPathAccessList.permits, List.forIn_toArray, List.forIn_cons, bind_assoc]
  congr 1
  funext b
  cases b <;> simp

theorem acl_sound (n : String) : ∀ (lines : List AsPathAccessListLine) (t : PTest),
    rAcl lines = some t → ∀ (p : AsPath),
      AsPathAccessList.permits ⟨n, lines.toArray⟩ p = .ok (t.holds p)
  | [], t, h, p => by cases h; rfl
  | a :: rest, t, h, p => by
    simp only [rAcl] at h
    cases hre : Regex.parse a.regex with
    | error e => simp [hre] at h
    | ok r =>
      simp only [hre, Option.map_eq_some_iff] at h
      obtain ⟨t', ht', rfl⟩ := h
      rw [permits_cons, regexFind_ok hre, acl_sound n rest t' ht' p]
      show (if r.find p.render = true then _ else _) = _
      simp only [PTest.holds]
      split <;> rfl

theorem communityContext_run (φ : Flags) (orig out : Route) (inter : Option Route) :
    (communityContext.run (ci.ctx orig)).run (φ.state out inter) =
      .ok (⟨ci.config, if ci.useOutputAttributes && ci.outputKind.hasBgpAttributes
        then out.communities else orig.communities⟩, φ.state out inter) := by
  rcases ci with ⟨cfg, dir, uoa, sess, kind⟩
  cases uoa <;> cases kind <;> rfl

theorem liftEval_run (x : EvalM α) (ctx : Context) (s : State) :
    ((liftEval x).run ctx).run s = (x >>= fun a => pure (a, s)) := rfl

/-! ## The interpreter -/

set_option maxHeartbeats 1000000 in
/-- The resolver's functions agree with the interpreter's, at every fuel. -/
theorem sim (ci : CtxInfo) : ∀ fuel : Nat,
    (∀ stmts, Sim ci (execAll fuel stmts) (rExecAll ci fuel stmts)) ∧
    (∀ p, Sim ci (callPolicy fuel p) (rCall ci fuel p)) ∧
    (∀ st, Sim ci (exec fuel st) (rExec ci fuel st)) ∧
    (∀ e, Sim ci (eval fuel e) (rEval ci fuel e)) ∧
    Sim ci (callDefaultPolicy fuel) (rDefault ci fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_⟩
    · rw [execAll, rExecAll]; exact SimR.throw
    · rw [callPolicy, rCall]; exact SimR.throw
    · rw [exec, rExec]; exact SimR.throw
    · rw [eval, rEval]; exact SimR.throw
    · rw [callDefaultPolicy, rDefault]; exact SimR.throw
  | succ fuel ih =>
    obtain ⟨hAll, hCall, hExec, hEval, hDef⟩ := ih
    refine ⟨fun stmts => ?_, fun p => ?_, fun st => ?_, fun e => ?_, ?_⟩
    · rw [execAll, rExecAll]
      refine Sim.bind (Sim.forIn _ _ (fun st b => ?_) _ _) fun r => ?_
      · exact Sim.bind (hExec st) fun r =>
          SimR.ite _ (fun _ => SimR.pure rfl) (fun _ => SimR.pure rfl)
      · rcases r with ⟨_ | r, _⟩ <;> exact SimR.pure rfl
    · rw [callPolicy, rCall]
      refine Sim.bind (Sim.forIn _ _ (fun st b => ?_) _ _) fun r => ?_
      · exact Sim.bind (hExec st) fun r =>
          SimR.ite _ (fun _ => SimR.pure rfl) fun _ =>
            SimR.ite _ (fun _ => SimR.pure rfl) (fun _ => SimR.pure rfl)
      · rcases r with ⟨_ | r, _⟩
        · refine SimR.bind sim_get fun s φ h => ?_
          obtain ⟨o, i, rfl⟩ := h
          exact SimR.pure rfl
        · exact SimR.pure rfl
    · -- statements
      cases st with
      | static t =>
        cases t <;> intro φ orig out inter hn <;> first | exact ⟨rfl, rfl⟩ | exact Rel_unsup
      | ifThen g ts fs =>
        rw [exec, rExec]
        refine Sim.bind (hEval g) fun g => SimR.ite _ (fun _ => SimR.pure rfl) fun _ => ?_
        refine Sim.bind (hAll _) fun r => ?_
        cases r <;> exact SimR.pure rfl
      | call name =>
        rw [exec, rExec]
        refine Sim.bind (sim_lookup name) fun o => ?_
        cases o with
        | none => exact Sim.bind (sim_modify _ _ fun _ _ _ => rfl) fun _ => SimR.pure rfl
        | some p =>
          refine SimR.bind sim_get fun s φ h => ?_
          obtain ⟨o, i, rfl⟩ := h
          exact Sim.bind (sim_modify _ _ fun _ _ _ => rfl) fun _ =>
            Sim.bind (hCall p) fun r =>
              Sim.bind (sim_modify _ _ fun _ _ _ => rfl) fun _ => SimR.pure rfl
      | comment => rw [exec, rExec]; exact SimR.pure rfl
      | setDefaultPolicy name =>
        rw [exec, rExec]
        exact Sim.bind (sim_modify _ _ fun _ _ _ => rfl) fun _ => SimR.pure rfl
      | setLocalPreference e =>
        rw [exec, rExec]
        refine Sim.bind (sim_long e) fun v => Sim.bind ?_ fun _ => SimR.pure rfl
        intro φ orig out inter hn
        rcases ci with ⟨cfg, dir, uoa, sess, kind⟩
        cases kind <;> exact ⟨rfl, rfl⟩
      | setMetric e =>
        rw [exec, rExec]
        exact Sim.bind (sim_long e) fun v =>
          Sim.bind (fun _ _ _ _ _ => ⟨rfl, rfl⟩) fun _ => SimR.pure rfl
      | setTag e =>
        rw [exec, rExec]
        exact Sim.bind (sim_long e) fun v =>
          Sim.bind (fun _ _ _ _ _ => ⟨rfl, rfl⟩) fun _ =>
            Sim.bind (sim_modify _ _ fun _ _ _ => rfl) fun _ => SimR.pure rfl
      | setDefaultTag e =>
        rw [exec, rExec]
        refine SimR.bind sim_get fun s φ h => ?_
        obtain ⟨o, i, rfl⟩ := h
        refine SimR.ite _ (fun _ => ?_) (fun _ => SimR.pure rfl)
        exact Sim.bind (sim_long e) fun v =>
          Sim.bind (fun _ _ _ _ _ => ⟨rfl, rfl⟩) fun _ => SimR.pure rfl
      | setWeight w =>
        rw [exec, rExec]
        refine Sim.bind ?_ fun _ => SimR.pure rfl
        intro φ orig out inter hn
        rcases ci with ⟨cfg, dir, uoa, sess, kind⟩
        cases kind <;> exact ⟨rfl, rfl⟩
      | setOrigin o =>
        rw [exec, rExec]
        refine Sim.bind ?_ fun _ => SimR.pure rfl
        intro φ orig out inter hn
        rcases ci with ⟨cfg, dir, uoa, sess, kind⟩
        cases kind <;> exact ⟨rfl, rfl⟩
      | setNextHop e =>
        rw [exec, rExec]
        refine SimR.read_bind fun orig => SimR.ite _ (fun _ => ?_) (fun _ => SimR.pure rfl)
        refine Sim.bind (sim_nextHop e) fun o => ?_
        cases o with
        | none => exact SimR.pure rfl
        | some nh => exact Sim.bind (fun _ _ _ _ _ => ⟨rfl, rfl⟩) fun _ => SimR.pure rfl
      | setAdministrativeCost e =>
        rw [exec, rExec]
        exact Sim.bind (sim_admin e) fun v =>
          Sim.bind (fun _ _ _ _ _ => ⟨rfl, rfl⟩) fun _ => SimR.pure rfl
      | setOspfMetricType t =>
        rw [exec, rExec]
        intro φ orig out inter hn
        rcases ci with ⟨cfg, dir, uoa, sess, kind⟩
        cases kind <;> exact ⟨rfl, rfl⟩
      | setCommunities e =>
        rw [exec, rExec]
        cases hcs : rSetExpr ci.config policyFuel e with
        | none =>
          intro φ orig out inter hn
          rcases ci with ⟨cfg, dir, uoa, sess, kind⟩
          cases kind <;> first | exact ⟨rfl, rfl⟩ | exact Rel_unsup
        | some cs =>
          intro φ orig out inter hn
          rcases ci with ⟨cfg, dir, uoa, sess, kind⟩
          have hs : ∀ input, e.eval ⟨cfg, input⟩ 256 = .ok (cs.eval input) :=
            setExpr_sound policyFuel e cs hcs
          simp only [CtxInfo.ctx, policy_unfold, hs]
          cases kind <;> cases uoa <;> exact ⟨rfl, rfl⟩
      | prependAsPath e =>
        rw [exec, rExec]
        refine SimR.read_bind fun orig => SimR.ite _ (fun hk => ?_) (fun _ => SimR.pure rfl)
        refine Sim.bind (sim_asList e) fun asns => ?_
        intro φ orig' out inter hn
        rcases ci with ⟨cfg, dir, uoa, sess, kind⟩
        cases kind <;> first | exact ⟨rfl, rfl⟩ | cases hk
      | excludeAsPath e => rw [rExec]; exact SimR.unsup
      | traceable inner =>
        rw [exec, rExec]
        refine Sim.bind (hAll _) fun r => ?_
        cases r <;> exact SimR.pure rfl
    · -- boolean expressions
      cases e with
      | static t =>
        rw [eval, rEval]
        intro φ orig out inter hn
        cases t <;> exact ⟨rfl, rfl⟩
      | call name =>
        rw [eval, rEval]
        refine Sim.bind (sim_lookup name) fun o => ?_
        cases o with
        | none => exact Sim.bind (sim_modify _ _ fun _ _ _ => rfl) fun _ => SimR.pure rfl
        | some p =>
          refine SimR.bind sim_get fun s φ h => ?_
          obtain ⟨o, i, rfl⟩ := h
          exact Sim.bind (sim_modify _ _ fun _ _ _ => rfl) fun _ =>
            Sim.bind (hCall p) fun r =>
              Sim.bind (sim_modify _ _ fun _ _ _ => rfl) fun _ => SimR.pure rfl
      | conjunction es =>
        rw [eval, rEval]
        refine Sim.bind (Sim.forIn _ _ (fun c b => ?_) _ _) fun r => ?_
        · exact Sim.bind (hEval c) fun r =>
            SimR.ite _ (fun _ => SimR.pure rfl) fun _ =>
              SimR.ite _ (fun _ => SimR.pure rfl) (fun _ => SimR.pure rfl)
        · rcases r with ⟨_ | r, _⟩ <;> exact SimR.pure rfl
      | disjunction es =>
        rw [eval, rEval]
        refine Sim.bind (Sim.forIn _ _ (fun c b => ?_) _ _) fun r => ?_
        · exact Sim.bind (hEval c) fun r =>
            SimR.ite _ (fun _ => SimR.pure rfl) fun _ =>
              SimR.ite _ (fun _ => SimR.pure rfl) (fun _ => SimR.pure rfl)
        · rcases r with ⟨_ | r, _⟩ <;> exact SimR.pure rfl
      | not e =>
        rw [eval, rEval]
        exact Sim.bind (hEval e) fun r => SimR.pure rfl
      | conjunctionChain subs =>
        rw [eval, rEval]
        refine Sim.bind (Sim.forIn _ _ (fun c b => ?_) _ _) fun r => ?_
        · exact Sim.bind (hEval c) fun r =>
            SimR.ite _ (fun _ => SimR.pure rfl) fun _ =>
              SimR.ite _ (fun _ => SimR.pure rfl) (fun _ => SimR.pure rfl)
        · rcases r with ⟨_ | r, last⟩
          · exact SimR.ite _ (fun _ => SimR.pure rfl) (fun _ => hDef)
          · exact SimR.pure rfl
      | firstMatchChain subs =>
        rw [eval, rEval]
        refine Sim.bind (Sim.forIn _ _ (fun c b => ?_) _ _) fun r => ?_
        · exact Sim.bind (hEval c) fun r =>
            SimR.ite _ (fun _ => SimR.pure rfl) fun _ =>
              SimR.ite _ (fun _ => SimR.pure rfl) (fun _ => SimR.pure rfl)
        · rcases r with ⟨_ | r, _⟩
          · exact hDef
          · exact SimR.pure rfl
      | withEnvironment e pre post postTrue => rw [rEval]; exact SimR.unsup
      | matchPrefixSet ps =>
        cases ps with
        | explicit space =>
          rw [rEval]
          cases hnet : ci.net with
          | none => exact sim_test _ _ fun _ _ _ _ _ => rfl
          | some p =>
            intro φ orig out inter hn
            have hp := hn p hnet
            subst hp
            exact ⟨rfl, rfl⟩
        | named name =>
          rw [rEval]
          cases h : ci.config.routeFilterLists.find? name with
          | some l =>
            cases hnet : ci.net with
            | none =>
              refine sim_test _ _ fun φ orig out inter hn => ?_
              simp only [eval, CtxInfo.ctx, policy_unfold, h]
              rfl
            | some p =>
              intro φ orig out inter hn
              have hp := hn p hnet
              subst hp
              simp only [eval, CtxInfo.ctx, policy_unfold, h]
              exact ⟨rfl, rfl⟩
          | none =>
            intro φ orig out inter hn
            simp only [eval, CtxInfo.ctx, policy_unfold, h]
            exact ⟨rfl, rfl⟩
      | matchProtocol ps => rw [rEval]; exact sim_test _ _ fun _ _ _ _ _ => rfl
      | matchSourceProtocol ps => rw [rEval]; exact sim_test _ _ fun _ _ _ _ _ => rfl
      | matchTag c e =>
        rw [rEval]
        cases hv : rLongPure ci e with
        | none => exact SimR.unsup
        | some v =>
          refine sim_test _ _ fun φ orig out inter hn => ?_
          have hl := evalLong_pure hv orig
          rcases ci with ⟨cfg, dir, uoa, sess, kind, net⟩
          cases uoa
          · rw [eval, run_bind]
            have hr : (readTag.run (CtxInfo.ctx ⟨cfg, dir, false, sess, kind, net⟩ orig)).run
                (φ.state out inter) = .ok (orig.tag, φ.state out inter) := rfl
            rw [hr, ok_bind, run_bind, hl]
            rfl
          · rw [eval, run_bind]
            have hr : (readTag.run (CtxInfo.ctx ⟨cfg, dir, true, sess, kind, net⟩ orig)).run
                (φ.state out inter) = .ok (out.tag, φ.state out inter) := rfl
            rw [hr, ok_bind, run_bind, hl]
            rfl
      | matchMetric c e => rw [rEval]; exact SimR.unsup
      | matchLocalPreference c e => rw [rEval]; exact SimR.unsup
      | matchBgpSessionType types =>
        rw [rEval]
        intro φ orig out inter hn
        rcases ci with ⟨cfg, dir, uoa, sess, kind⟩
        cases sess <;> exact ⟨rfl, rfl⟩
      | matchCommunities se me =>
        rw [rEval]
        cases hse : rSetExpr ci.config policyFuel se with
        | none => exact SimR.unsup
        | some cs =>
          cases hme : rSetMatch ci.config policyFuel me with
          | none => exact SimR.unsup
          | some t =>
            refine sim_test _ _ fun φ orig out inter hn => ?_
            rw [eval, run_bind, communityContext_run]
            simp only [bind, Except.bind, setExpr_sound _ _ _ hse, setMatch_sound _ _ _ hme]
            rfl
      | matchAsPath pe me => rw [rEval]; exact SimR.unsup
      | legacyMatchAsPath name =>
        rw [rEval]
        cases h : ci.config.asPathAccessLists.find? name with
        | none =>
          intro φ orig out inter hn
          simp only [eval, CtxInfo.ctx, policy_unfold, h]
          exact ⟨rfl, rfl⟩
        | some l =>
          dsimp only
          cases ht : rAcl l.lines.toList with
          | none => exact SimR.unsup
          | some t =>
            refine sim_test _ _ fun φ orig out inter hn => ?_
            have hp : ∀ p, l.permits p = .ok (t.holds p) := fun p => by
              have := acl_sound l.name l.lines.toList t ht p
              simpa using this
            simp only [eval, CtxInfo.ctx, policy_unfold, h, hp]
            rcases ci with ⟨cfg, dir, uoa, sess, kind⟩
            cases uoa <;> cases kind <;> rfl
      | matchInterface names => rw [rEval]; exact sim_test _ _ fun _ _ _ _ _ => rfl
      | matchPeerAddress peers =>
        rw [rEval]
        intro φ orig out inter hn
        rcases ci with ⟨cfg, dir, uoa, sess, kind⟩
        cases sess <;> exact ⟨rfl, rfl⟩
      | matchProcessAsn asn => rw [eval, rEval]; exact SimR.pure rfl
      | matchClusterListLength c n => rw [rEval]; exact sim_test _ _ fun _ _ _ _ _ => rfl
      | matchIpv4 => rw [eval, rEval]; exact SimR.pure rfl
      | routeIsClassful => rw [rEval]; exact sim_test _ _ fun _ _ _ _ _ => rfl
    · rw [callDefaultPolicy, rDefault]
      refine SimR.bind sim_get fun s φ h => ?_
      obtain ⟨o, i, rfl⟩ := h
      show SimR ci Eq (match φ.defaultPolicy with | none => _ | some name => _)
        (match φ.defaultPolicy with | none => _ | some name => _)
      cases φ.defaultPolicy with
      | none => exact SimR.throw
      | some name => exact Sim.bind (hEval _) fun r => SimR.pure rfl

end LeanBatfish.Staged
