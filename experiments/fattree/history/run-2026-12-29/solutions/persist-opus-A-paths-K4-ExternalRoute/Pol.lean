import LeanBatfish
import experiments.fattree.runs.trial.Comm

/-!
# Route maps

The routing policies of the fat tree are Cisco route maps: decision trees whose inner nodes test
an AS-path list, a community list or a prefix list of the original route, and whose leaves set
attributes (local preference, metric, communities added to the input ones) and accept or reject.
`exec_rm` says what a successful run of such a tree does.
-/

namespace FT

open LeanBatfish LeanBatfish.Policy

/-! ## The monad -/

theorem pbind {α β : Type} {x : PolicyM α} {g : α → PolicyM β} {ctx : Context} {s : State} {b : β}
    {s' : State} (h : (x >>= g) ctx s = .ok (b, s')) :
    ∃ a s1, x ctx s = .ok (a, s1) ∧ g a ctx s1 = .ok (b, s') := by
  have : (x >>= g) ctx s = (match x ctx s with | .ok (a, s1) => g a ctx s1 | .error e => .error e) := by
    show (do let (a, s1) ← x ctx s; g a ctx s1) = _
    cases x ctx s <;> rfl
  rw [this] at h
  split at h
  · rename_i a s1 hx; exact ⟨a, s1, hx, h⟩
  · cases h

theorem ppure {α : Type} {a : α} {ctx : Context} {s : State} {b : α} {s' : State}
    (h : (pure a : PolicyM α) ctx s = .ok (b, s')) : a = b ∧ s = s' := by
  have : (pure a : PolicyM α) ctx s = .ok (a, s) := rfl
  rw [this] at h; cases h; exact ⟨rfl, rfl⟩

theorem read_bind {β : Type} (k : Context → PolicyM β) (ctx : Context) (s : State) :
    (read >>= k) ctx s = k ctx ctx s := rfl

def wst (g : Route → Route) (s : State) : State :=
  { s with output := g s.output,
           intermediate := if s.writeToIntermediate then s.intermediate.map g else s.intermediate }

abbrev mkCtx (C : Configuration) (O : Route) (dir : Direction) (sess : Option Session) : Context :=
  ⟨C, O, dir, false, sess, .bgp⟩

/-! ## Shapes -/

def isSet : Statement → Bool
  | .setLocalPreference (.literal _) => true
  | .setMetric (.literal _) => true
  | .setCommunities (.union ⟨[.input, .literal _]⟩) => true
  | _ => false

def scLits : Statement → List Community
  | .setCommunities (.union ⟨[.input, .literal cs]⟩) => cs.toList
  | _ => []

def isSC : Statement → Bool
  | .setCommunities _ => true
  | _ => false

def retVal : Statement → Option Bool
  | .static .returnTrue => some true
  | .static .returnFalse => some false
  | _ => none

def leafOf : Statement → Option (Bool × List Statement)
  | .static .returnTrue => some (true, [])
  | .static .returnFalse => some (false, [])
  | .static .returnLocalDefaultAction => some (false, [])
  | .traceable ⟨inner⟩ =>
    match inner.getLast? with
    | some last =>
      match retVal last with
      | some b =>
        if inner.dropLast.all isSet && (inner.dropLast.filter isSC).length ≤ 1 then some (b, inner.dropLast)
        else none
      | none => none
    | none => none
  | _ => none

def isGuard (c : Configuration) : BooleanExpr → Bool
  | .legacyMatchAsPath name => (c.asPathAccessLists.find? name).isSome
  | .matchCommunities .input (.reference _) => true
  | .matchPrefixSet (.named name) => (c.routeFilterLists.find? name).isSome
  | _ => false

def rmOK (c : Configuration) : Nat → Statement → Bool
  | 0, _ => false
  | d + 1, st =>
    match leafOf st with
    | some _ => true
    | none =>
      match st with
      | .ifThen g ⟨[t]⟩ ⟨[]⟩ => isGuard c g && rmOK c d t
      | .ifThen g ⟨[t]⟩ ⟨[f]⟩ => isGuard c g && rmOK c d t && rmOK c d f
      | _ => false

def GuardV (C : Configuration) (O : Route) : BooleanExpr → Bool → Prop
  | .legacyMatchAsPath name, v =>
    ∃ l, C.asPathAccessLists.find? name = some l ∧ l.permits O.asPath = .ok v
  | .matchCommunities .input (.reference name), v =>
    CommunitySetMatchExpr.eval ⟨C, O.communities⟩ policyFuel (.reference name) O.communities = .ok v
  | .matchPrefixSet (.named name), v =>
    ∃ l, C.routeFilterLists.find? name = some l ∧ l.permits O.network = v
  | _, _ => False

/-- What running the leaf's statements does to the state. -/
def SetsEff (O : Route) (sets : List Statement) (s s' : State) : Prop :=
  s'.output.asPath = s.output.asPath ∧ s'.output.network = s.output.network ∧
  s'.output.generated = s.output.generated ∧ s'.output.bgp.isSome = s.output.bgp.isSome ∧
  s'.output.nextHop = s.output.nextHop ∧ s'.output.protocol = s.output.protocol ∧
  s'.suppressed = s.suppressed ∧ s'.defaultAction = s.defaultAction ∧
  s'.readFromIntermediate = s.readFromIntermediate ∧
  (sets.any isSC = true → ∀ c, c ∈ s'.output.communities.toArray ↔
      c ∈ O.communities.toArray ∨ c ∈ sets.flatMap scLits) ∧
  (sets.any isSC = false → s'.output.communities = s.output.communities)

/-! ## Statements that set attributes -/

theorem exec_lp (f : Nat) (v : Int) (C O dir sess) (s : State) :
    exec (f+1) (.setLocalPreference (.literal v)) (mkCtx C O dir sess) s =
      .ok ({}, wst (fun r => r.modifyBgp (fun b => { b with localPreference := toU32 v })) s) := rfl

theorem exec_met (f : Nat) (v : Int) (ctx) (s : State) :
    exec (f+1) (.setMetric (.literal v)) ctx s = .ok ({}, wst (fun r => { r with metric := v.toNat }) s) := rfl

def setComms (cs : CommunitySet) (b : BgpAttrs) : BgpAttrs := { b with communities := cs }

def scOut (O : Route) (cs : Array Community) : CommunitySet :=
  CommunitySet.ofArray (#[] ++ O.communities.toArray ++ (CommunitySet.ofArray cs).toArray)

theorem exec_sc (f : Nat) (cs) (C O dir sess) (s : State) (h : s.readFromIntermediate = false) :
    exec (f+1) (.setCommunities (.union ⟨[.input, .literal cs]⟩)) (mkCtx C O dir sess) s =
      .ok ({}, wst (fun r => r.modifyBgp (setComms (scOut O cs))) s) := by
  obtain ⟨o, i, d, l, dp, c1, c2, rfi, wti, te, sup, err⟩ := s
  simp only at h; subst h
  with_unfolding_all rfl

theorem set_exec {C O dir sess} {st : Statement} (hs : isSet st = true) {f : Nat}
    {s s' : State} {r : Result} (hri : s.readFromIntermediate = false) (hb : s.output.bgp.isSome = true)
    (h : exec f st (mkCtx C O dir sess) s = .ok (r, s')) :
    r.exit = false ∧ r.ret = false ∧ SetsEff O [st] s s' := by
  cases f with
  | zero => simp [exec] at h; cases h
  | succ f =>
  unfold isSet at hs
  split at hs
  · rw [exec_lp] at h; cases h
    refine ⟨rfl, rfl, ?_⟩
    simp only [SetsEff, wst, Route.modifyBgp, Route.asPath, Route.communities]
    cases hbo : s.output.bgp <;> simp_all [isSC]
  · rw [exec_met] at h; cases h
    refine ⟨rfl, rfl, ?_⟩
    simp [SetsEff, wst, isSC, Route.communities, Route.asPath]
  · rename_i cs
    rw [exec_sc _ _ _ _ _ _ _ hri] at h; cases h
    refine ⟨rfl, rfl, ?_⟩
    simp only [SetsEff, wst, Route.modifyBgp, Route.asPath, Route.communities]
    cases hbo : s.output.bgp with
    | none => simp [hbo] at hb
    | some b =>
      simp only [Option.map_some, Option.getD_some, Option.isSome_some, true_and, List.any_cons,
        isSC, List.any_nil, Bool.or_false, forall_const, Bool.true_eq_false, false_implies, and_true]
      refine ⟨rfl, fun c => ?_⟩
      simp [setComms, scOut, mem_ofArray, scLits, Route.communities]
  · simp at hs


/-! ## Control flow -/

theorem execAll_cons (f : Nat) (st : Statement) (rest : List Statement) :
    execAll (f+1) ⟨st :: rest⟩ = (exec f st >>= fun r =>
      if r.exit || r.ret then pure (some r) else execAll (f+1) ⟨rest⟩) := by
  simp [execAll]
  apply bind_congr; intro x
  by_cases h : x.exit = true ∨ x.ret = true <;> simp [h]

theorem execAll_nil (f : Nat) : execAll (f+1) ⟨[]⟩ = pure none := by
  simp [execAll]

theorem callPolicy_cons (f : Nat) (n : String) (st : Statement) (rest : List Statement) :
    callPolicy (f+1) ⟨n, ⟨st :: rest⟩⟩ = (exec f st >>= fun r =>
      if r.exit then pure r else if r.ret then pure { r with ret := false } else callPolicy (f+1) ⟨n, ⟨rest⟩⟩) := by
  simp [callPolicy]
  apply bind_congr; intro x
  by_cases h : x.exit = true <;> by_cases h' : x.ret = true <;> simp [h, h']

theorem callPolicy_nil_run (f : Nat) (n : String) (ctx : Context) (s : State) :
    callPolicy (f+1) ⟨n, ⟨[]⟩⟩ ctx s = .ok ({ fallThrough := true, value := s.defaultAction }, s) := by
  simp [callPolicy]; rfl

theorem scLits_nil {x : Statement} (h : isSC x = false) : scLits x = [] := by
  cases x <;> simp_all [isSC, scLits]

theorem sets_exec {C O dir sess} (last : Statement) : ∀ (sets : List Statement), sets.all isSet = true →
    (sets.filter isSC).length ≤ 1 → ∀ f (s s'' : State) res,
    s.readFromIntermediate = false → s.output.bgp.isSome = true →
    execAll (f+1) ⟨sets ++ [last]⟩ (mkCtx C O dir sess) s = .ok (res, s'') →
    ∃ s1, SetsEff O sets s s1 ∧ execAll (f+1) ⟨[last]⟩ (mkCtx C O dir sess) s1 = .ok (res, s'') := by
  intro sets
  induction sets with
  | nil => intro _ _ f s s'' res _ _ h; exact ⟨s, by simp [SetsEff], h⟩
  | cons st rest ih =>
    intro hall hsc f s s'' res hri hb h
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rw [List.cons_append, execAll_cons] at h
    obtain ⟨r1, s1, h1, h2⟩ := pbind h
    obtain ⟨he, hr, heff⟩ := set_exec hall.1 hri hb h1
    simp only [he, hr, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h2
    obtain ⟨_, _, _, hbo, _, _, _, _, hri1, hsc1, hnsc1⟩ := heff
    have hsc' : (rest.filter isSC).length ≤ 1 := by
      simp only [List.filter_cons] at hsc; split at hsc <;> (try simp only [List.length_cons] at hsc) <;> omega
    obtain ⟨s2, heff2, h3⟩ := ih hall.2 hsc' f s1 s'' res (by rw [hri1, hri]) (by rw [hbo, hb]) h2
    refine ⟨s2, ?_, h3⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := heff2
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, _, _⟩ := (⟨‹_›, ‹_›, ‹_›, hbo, ‹_›, ‹_›, ‹_›, ‹_›, hri1, hsc1, hnsc1⟩ :
      SetsEff O [st] s s1)
    refine ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6, a7.trans b7,
      a8.trans b8, a9.trans b9, ?_, ?_⟩
    · intro hany c
      by_cases hr : rest.any isSC = true
      · rw [a10 hr c]
        have : isSC st = false := by
          cases hst : isSC st
          · rfl
          · exfalso
            simp only [List.filter_cons, hst, ↓reduceIte, List.length_cons] at hsc
            have : (rest.filter isSC).length ≥ 1 := by
              obtain ⟨x, hx, hx'⟩ := List.any_eq_true.mp hr
              exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, hx'⟩)
            omega
        have hl : scLits st = [] := scLits_nil this
        simp [List.flatMap_cons, hl]
      · simp only [Bool.not_eq_true] at hr
        rw [a11 hr]
        have hst : isSC st = true := by simpa [List.any_cons, hr] using hany
        rw [hsc1 (by simp [hst]) c]
        have : rest.flatMap scLits = [] := by
          simp only [List.flatMap_eq_nil_iff]
          intro x hx
          exact scLits_nil (by simpa using List.any_eq_false.mp hr x hx)
        simp [this]
    · intro hany
      simp only [List.any_cons, Bool.or_eq_false_iff] at hany
      rw [a11 hany.2, hnsc1 (by simp [hany.1])]


theorem dropLast_getLast {α : Type} : ∀ (l : List α) (x : α), l.getLast? = some x → l = l.dropLast ++ [x]
  | [], x, h => by simp at h
  | [a], x, h => by simp at h; simp [h]
  | a :: b :: l, x, h => by
    have := dropLast_getLast (b :: l) x (by simpa [List.getLast?_cons_cons] using h)
    simp only [List.dropLast_cons_cons, List.cons_append]
    exact congrArg (a :: ·) this

theorem retVal_static {x : Statement} {b : Bool} (h : retVal x = some b) :
    ∃ t, x = .static t ∧ retVal (.static t) = some b := by
  cases x <;> simp [retVal] at h
  exact ⟨_, rfl, by simp [retVal, h]⟩

theorem static_exec {f : Nat} {t : StaticStatementType} {b : Bool} (ht : retVal (.static t) = some b)
    {ctx : Context} {s s' : State} {r : Result} (h : exec f (.static t) ctx s = .ok (r, s')) :
    r = { ret := true, value := b } ∧ s' = s := by
  cases f with
  | zero => simp [exec] at h; cases h
  | succ f =>
    simp only [exec] at h
    cases t <;> simp [retVal] at ht <;> subst ht <;> simp [staticStatement] at h <;>
      obtain ⟨h1, h2⟩ := ppure h <;> exact ⟨h1.symm, h2.symm⟩

theorem leaf_exec {C O dir sess} {st : Statement} {b : Bool} {sets : List Statement}
    (hl : leafOf st = some (b, sets)) {f : Nat} {s s' : State} {r : Result}
    (hri : s.readFromIntermediate = false) (hb : s.output.bgp.isSome = true)
    (hld : s.localDefaultAction = false)
    (h : exec f st (mkCtx C O dir sess) s = .ok (r, s')) :
    r.exit = false ∧ r.ret = true ∧ r.value = b ∧ SetsEff O sets s s' := by
  unfold leafOf at hl
  split at hl
  · simp at hl; obtain ⟨rfl, rfl⟩ := hl
    obtain ⟨rfl, rfl⟩ := static_exec (b := true) rfl h
    exact ⟨rfl, rfl, rfl, by simp [SetsEff]⟩
  · simp at hl; obtain ⟨rfl, rfl⟩ := hl
    obtain ⟨rfl, rfl⟩ := static_exec (b := false) rfl h
    exact ⟨rfl, rfl, rfl, by simp [SetsEff]⟩
  · simp at hl; obtain ⟨rfl, rfl⟩ := hl
    cases f with
    | zero => simp [exec] at h; cases h
    | succ f =>
      simp only [exec, staticStatement] at h
      obtain ⟨g, s2, hg, hp⟩ := pbind h
      have e : (get : PolicyM State) (mkCtx C O dir sess) s = .ok (s, s) := rfl
      rw [e] at hg
      simp only [Except.ok.injEq, Prod.mk.injEq] at hg
      obtain ⟨hg1, hg2⟩ := hg
      subst hg1 hg2
      obtain ⟨h1, h2⟩ := ppure hp
      subst h1 h2
      exact ⟨rfl, rfl, hld, by simp [SetsEff]⟩
  · rename_i inner
    split at hl
    · rename_i last hlast
      split at hl
      · rename_i b' hb'
        split at hl
        · rename_i hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hinner : inner = inner.dropLast ++ [last] := by
            exact dropLast_getLast _ _ hlast
          cases f with
          | zero => simp [exec] at h; cases h
          | succ f =>
            simp only [exec] at h
            obtain ⟨o, s1, h1, h2⟩ := pbind h
            cases f with
            | zero => simp [execAll] at h1; cases h1
            | succ f =>
              rw [hinner] at h1
              obtain ⟨s2, heff, h3⟩ := sets_exec last _ hcond.1 hcond.2 f s s1 o hri hb h1
              rw [execAll_cons] at h3
              obtain ⟨r3, s3, h4, h5⟩ := pbind h3
              obtain ⟨t, rfl, hrv⟩ := retVal_static hb'
              obtain ⟨rfl, rfl⟩ := static_exec hrv h4
              simp only [Bool.or_true, ↓reduceIte] at h5
              obtain ⟨rfl, rfl⟩ := ppure h5
              obtain ⟨rfl, rfl⟩ := ppure h2
              exact ⟨rfl, rfl, rfl, heff⟩
        · simp at hl
      · simp at hl
    · simp at hl
  · simp at hl


/-! ## Guards -/

theorem eval_asPath (f : Nat) (name : String) (l : AsPathAccessList) (C O dir sess) (s : State)
    (h : s.readFromIntermediate = false) (hl : C.asPathAccessLists.find? name = some l) :
    eval (f+1) (.legacyMatchAsPath name) (mkCtx C O dir sess) s =
      (match l.permits O.asPath with | .ok v => .ok ({ value := v }, s) | .error e => .error e) := by
  obtain ⟨o, i, d, ld, dp, c1, c2, rfi, wti, te, sup, err⟩ := s
  simp only at h; subst h
  simp only [eval, read_bind, hl]
  apply Eq.trans (b := (liftEval (l.permits O.asPath) >>= fun v => (pure { value := v } : PolicyM Result))
    (mkCtx C O dir sess) ⟨o, i, d, ld, dp, c1, c2, false, wti, te, sup, err⟩)
  · rfl
  · cases l.permits O.asPath <;> rfl

theorem eval_comm (f : Nat) (name : String) (C O dir sess) (s : State) (h : s.readFromIntermediate = false) :
    eval (f+1) (.matchCommunities .input (.reference name)) (mkCtx C O dir sess) s =
      (match (CommunitySetMatchExpr.reference name).eval ⟨C, O.communities⟩ policyFuel O.communities with
        | .ok v => .ok ({ value := v }, s) | .error e => .error e) := by
  obtain ⟨o, i, d, ld, dp, c1, c2, rfi, wti, te, sup, err⟩ := s
  simp only at h; subst h
  simp only [eval]
  apply Eq.trans (b := (liftEval ((CommunitySetMatchExpr.reference name).eval ⟨C, O.communities⟩ policyFuel
    O.communities) >>= fun v => (pure { value := v } : PolicyM Result)) (mkCtx C O dir sess)
    ⟨o, i, d, ld, dp, c1, c2, false, wti, te, sup, err⟩)
  · rfl
  cases (CommunitySetMatchExpr.reference name).eval ⟨C, O.communities⟩ policyFuel O.communities <;> rfl

theorem eval_prefix (f : Nat) (name : String) (l : RouteFilterList) (C O dir sess) (s : State)
    (hl : C.routeFilterLists.find? name = some l) :
    eval (f+1) (.matchPrefixSet (.named name)) (mkCtx C O dir sess) s =
      .ok ({ value := l.permits O.network }, s) := by
  simp only [eval, read_bind, hl]; rfl

theorem guard_exec {C O dir sess} {g : BooleanExpr} (hg : isGuard C g = true) {f : Nat} {s s1 : State}
    {gr : Result} (hri : s.readFromIntermediate = false) (h : eval f g (mkCtx C O dir sess) s = .ok (gr, s1)) :
    s1 = s ∧ gr.exit = false ∧ GuardV C O g gr.value := by
  cases f with
  | zero => simp [eval] at h; cases h
  | succ f =>
  unfold isGuard at hg
  split at hg
  · rename_i name
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hg
    rw [eval_asPath f name l C O dir sess s hri hl] at h
    split at h
    · rename_i v hv; cases h; exact ⟨rfl, rfl, l, hl, hv⟩
    · cases h
  · rename_i name
    rw [eval_comm f name C O dir sess s hri] at h
    split at h
    · rename_i v hv; cases h; exact ⟨rfl, rfl, hv⟩
    · cases h
  · rename_i name
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hg
    rw [eval_prefix f name l C O dir sess s hl] at h
    cases h; exact ⟨rfl, rfl, l, hl, rfl⟩
  · simp at hg

/-! ## Route maps -/

def RMRes (C : Configuration) (O : Route) : Nat → Statement → State → Result → State → Prop
  | 0, _, _, _, _ => False
  | d + 1, st, s, r, s' =>
    match leafOf st with
    | some (b, sets) => r.exit = false ∧ r.ret = true ∧ r.value = b ∧ SetsEff O sets s s'
    | none =>
      match st with
      | .ifThen g ⟨[t]⟩ ⟨fs⟩ => ∃ v, GuardV C O g v ∧
          (v = true → RMRes C O d t s r s') ∧
          (v = false → match fs with
            | [] => r = { fallThrough := true } ∧ s' = s
            | [f] => RMRes C O d f s r s'
            | _ => False)
      | _ => False

theorem rmRes_shape {C O} : ∀ d st s r s', RMRes C O d st s r s' →
    r.exit = false ∧ (r.ret = true ∨ r = { fallThrough := true }) := by
  intro d
  induction d with
  | zero => intro st s r s' h; simp [RMRes] at h
  | succ d ih =>
    intro st s r s' h
    unfold RMRes at h
    split at h
    · exact ⟨h.1, Or.inl h.2.1⟩
    · split at h
      · rename_i g t fs
        obtain ⟨v, _, h1, h2⟩ := h
        cases v
        · have h2 := h2 rfl
          split at h2
          · rw [h2.1]; exact ⟨rfl, Or.inr rfl⟩
          · exact ih _ _ _ _ h2
          · exact h2.elim
        · exact ih _ _ _ _ (h1 rfl)
      · exact h.elim

theorem exec_rm {C O dir sess} : ∀ d st, rmOK C d st = true → ∀ f (s s' : State) r,
    s.readFromIntermediate = false → s.output.bgp.isSome = true → s.localDefaultAction = false →
    exec f st (mkCtx C O dir sess) s = .ok (r, s') → RMRes C O d st s r s' := by
  intro d
  induction d with
  | zero => intro st h; simp [rmOK] at h
  | succ d ih =>
    intro st hok f s s' r hri hb hld h
    unfold rmOK at hok
    unfold RMRes
    split
    · rename_i b sets hl
      exact leaf_exec hl hri hb hld h
    · rename_i hl
      rw [hl] at hok
      simp only at hok
      split at hok
      · rename_i g t
        simp only [Bool.and_eq_true] at hok
        cases f with
        | zero => simp [exec] at h; cases h
        | succ f =>
        simp only [exec] at h
        obtain ⟨gr, s1, h1, h2⟩ := pbind h
        obtain ⟨hs1, hex, hgv⟩ := guard_exec hok.1 hri h1
        rw [hs1] at h2
        refine ⟨gr.value, hgv, ?_, ?_⟩
        · intro hv
          simp only [hex, Bool.false_eq_true, ↓reduceIte, hv] at h2
          obtain ⟨o, s2, h3, h4⟩ := pbind h2
          cases f with
          | zero => simp [execAll] at h3; cases h3
          | succ f =>
          rw [execAll_cons] at h3
          obtain ⟨rt, s3, h5, h6⟩ := pbind h3
          have hres := ih t hok.2 f s s3 rt hri hb hld h5
          obtain ⟨hrx, hrr⟩ := rmRes_shape _ _ _ _ _ hres
          rcases hrr with hrr | hrr
          · simp only [hrx, hrr, Bool.or_true, ↓reduceIte] at h6
            obtain ⟨rfl, rfl⟩ := ppure h6
            obtain ⟨rfl, rfl⟩ := ppure h4
            exact hres
          · subst hrr
            simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h6
            rw [execAll_nil] at h6
            obtain ⟨rfl, rfl⟩ := ppure h6
            obtain ⟨rfl, rfl⟩ := ppure h4
            exact hres
        · intro hv
          simp only [hex, Bool.false_eq_true, ↓reduceIte, hv] at h2
          obtain ⟨o, s2, h3, h4⟩ := pbind h2
          cases f with
          | zero => simp [execAll] at h3; cases h3
          | succ f =>
          rw [execAll_nil] at h3
          obtain ⟨rfl, rfl⟩ := ppure h3
          obtain ⟨rfl, rfl⟩ := ppure h4
          exact ⟨rfl, rfl⟩
      · rename_i g t fl
        simp only [Bool.and_eq_true] at hok
        cases f with
        | zero => simp [exec] at h; cases h
        | succ f =>
        simp only [exec] at h
        obtain ⟨gr, s1, h1, h2⟩ := pbind h
        obtain ⟨hs1, hex, hgv⟩ := guard_exec hok.1.1 hri h1
        rw [hs1] at h2
        refine ⟨gr.value, hgv, ?_, ?_⟩
        all_goals
          intro hv
          simp only [hex, Bool.false_eq_true, ↓reduceIte, hv] at h2
          obtain ⟨o, s2, h3, h4⟩ := pbind h2
          cases f with
          | zero => simp [execAll] at h3; cases h3
          | succ f =>
          rw [execAll_cons] at h3
          obtain ⟨rt, s3, h5, h6⟩ := pbind h3
          have hres := ih _ (by first | exact hok.1.2 | exact hok.2) f s s3 rt hri hb hld h5
          obtain ⟨hrx, hrr⟩ := rmRes_shape _ _ _ _ _ hres
          rcases hrr with hrr | hrr
          · simp only [hrx, hrr, Bool.or_true, ↓reduceIte] at h6
            obtain ⟨rfl, rfl⟩ := ppure h6
            obtain ⟨rfl, rfl⟩ := ppure h4
            exact hres
          · subst hrr
            simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h6
            rw [execAll_nil] at h6
            obtain ⟨rfl, rfl⟩ := ppure h6
            obtain ⟨rfl, rfl⟩ := ppure h4
            exact hres
      · simp at hok


/-! ## Whole policies -/

theorem eval_conj_cons (f : Nat) (e : BooleanExpr) (rest : List BooleanExpr) :
    eval (f+1) (.conjunction ⟨e :: rest⟩) = (eval f e >>= fun r =>
      if r.exit then pure r else if !r.value then pure { r with ret := false }
      else eval (f+1) (.conjunction ⟨rest⟩)) := by
  simp [eval]
  apply bind_congr; intro x
  by_cases h : x.exit = true <;> by_cases h' : x.value = true <;> simp [h, h']

theorem eval_conj_nil (f : Nat) : eval (f+1) (.conjunction ⟨[]⟩) = pure { value := true } := by
  simp [eval]

def restoreC (s0 s : State) : State :=
  { s with callExprContext := s0.callExprContext, localDefaultAction := s0.localDefaultAction }

theorem eval_call_run {f : Nat} {name : String} {p : RoutingPolicy} {ctx : Context} {s s' : State} {r : Result}
    (hp : ctx.config.routingPolicies.find? name = some p) (h : eval (f+1) (.call name) ctx s = .ok (r, s')) :
    ∃ r1 s1, callPolicy f p ctx { s with callExprContext := true } = .ok (r1, s1) ∧ r = { r1 with ret := false } ∧
      s' = restoreC s s1 := by
  simp only [eval] at h
  obtain ⟨a, s2, h1, h2⟩ := pbind h
  have e : lookupPolicy name ctx s = .ok (ctx.config.routingPolicies.find? name, s) := rfl
  rw [e, hp] at h1
  simp only [Except.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨ha, hs2⟩ := h1
  subst ha hs2
  simp only at h2
  obtain ⟨s3, s4, h3, h4⟩ := pbind h2
  have e3 : (get : PolicyM State) ctx s = .ok (s, s) := rfl
  rw [e3] at h3
  simp only [Except.ok.injEq, Prod.mk.injEq] at h3
  obtain ⟨hs3, hs4⟩ := h3
  subst hs3 hs4
  obtain ⟨u, s5, h5, h6⟩ := pbind h4
  have e5 : (modify (fun x : State => { x with callExprContext := true }) : PolicyM Unit) ctx s =
    .ok ((), { s with callExprContext := true }) := rfl
  rw [e5] at h5
  simp only [Except.ok.injEq, Prod.mk.injEq] at h5
  obtain ⟨-, hs5⟩ := h5
  subst hs5
  obtain ⟨r1, s6, h7, h8⟩ := pbind h6
  obtain ⟨u2, s7, h9, h10⟩ := pbind h8
  obtain ⟨hr, hs⟩ := ppure h10
  subst hr hs
  have e9 : ∀ g : State → State, (modify g : PolicyM Unit) ctx s6 = .ok ((), g s6) := fun _ => rfl
  rw [e9] at h9
  simp only [Except.ok.injEq, Prod.mk.injEq] at h9
  obtain ⟨-, hs7⟩ := h9
  subst hs7
  exact ⟨r1, s6, h7, rfl, rfl⟩

theorem process_run {ctx : Context} {P : RoutingPolicy} {out : Route} {o : Outcome}
    (h : process ctx P out = .ok o) : ∃ r s, callPolicy policyFuel P ctx { output := out } = .ok (r, s) ∧
      o.accepted = (r.value && s.suppressed != some true) ∧ o.output = s.output := by
  unfold process at h
  have : ((callPolicy policyFuel P).run ctx |>.run { output := out }) = callPolicy policyFuel P ctx { output := out } := rfl
  rw [this] at h
  cases hc : callPolicy policyFuel P ctx { output := out } with
  | error e => rw [hc] at h; cases h
  | ok rs =>
    rw [hc] at h
    obtain ⟨r, s⟩ := rs
    cases h
    exact ⟨r, s, rfl, rfl, rfl⟩

theorem rmRes_eff {C O} : ∀ d st s r s', RMRes C O d st s r s' → ∃ sets, SetsEff O sets s s' := by
  intro d
  induction d with
  | zero => intro st s r s' h; simp [RMRes] at h
  | succ d ih =>
    intro st s r s' h
    unfold RMRes at h
    split at h
    · exact ⟨_, h.2.2.2⟩
    · split at h
      · obtain ⟨v, _, h1, h2⟩ := h
        cases v
        · have h2 := h2 rfl
          split at h2
          · rw [h2.2]; exact ⟨[], by simp [SetsEff]⟩
          · exact ih _ _ _ _ h2
          · exact h2.elim
        · exact ih _ _ _ _ (h1 rfl)
      · exact h.elim

/-- The outcome of a route map, as an import policy. -/
theorem process_import {C O dir sess} {P : RoutingPolicy} {st : Statement} {d : Nat}
    (hP : P.statements = ⟨[st]⟩) (hok : rmOK C d st = true) {out : Route} (hb : out.bgp.isSome = true)
    {o : Outcome} (h : process (mkCtx C O dir sess) P out = .ok o) :
    ∃ s0 r s', RMRes C O d st s0 r s' ∧ s0.output = out ∧ o.accepted = r.value ∧ o.output = s'.output := by
  obtain ⟨R, S, hc, hacc, hout⟩ := process_run h
  obtain ⟨n, stmts⟩ := P
  simp only at hP; subst hP
  rw [show policyFuel = 255 + 1 from rfl, callPolicy_cons] at hc
  obtain ⟨r0, s0, hx, hk⟩ := pbind hc
  have hres := exec_rm d st hok 255 _ s0 r0 rfl hb rfl hx
  obtain ⟨hrx, hrr⟩ := rmRes_shape _ _ _ _ _ hres
  obtain ⟨sets, heff⟩ := rmRes_eff _ _ _ _ _ hres
  obtain ⟨_, _, _, _, _, _, hsup, hdef, _, _, _⟩ := heff
  refine ⟨_, r0, s0, hres, rfl, ?_, ?_⟩
  · rcases hrr with hrr | hrr
    · simp only [hrx, hrr, Bool.false_eq_true, ↓reduceIte] at hk
      obtain ⟨hR, hS⟩ := ppure hk
      rw [hacc, ← hR, ← hS, hsup]; simp
    · subst hrr
      simp only [Bool.false_eq_true, ↓reduceIte] at hk
      rw [callPolicy_nil_run] at hk
      cases hk
      rw [hacc, hdef]; simp
  · rcases hrr with hrr | hrr
    · simp only [hrx, hrr, Bool.false_eq_true, ↓reduceIte] at hk
      obtain ⟨hR, hS⟩ := ppure hk
      rw [hout, ← hS]
    · subst hrr
      simp only [Bool.false_eq_true, ↓reduceIte] at hk
      rw [callPolicy_nil_run] at hk
      cases hk
      rw [hout]


theorem exit_exec {f : Nat} {b : Bool} {ctx : Context} {s s' : State} {r : Result}
    (h : exec f (.static (if b then .exitAccept else .exitReject)) ctx s = .ok (r, s')) :
    r = { exit := true, value := b } ∧ s' = s := by
  cases f with
  | zero => simp [exec] at h; cases h
  | succ f =>
    simp only [exec] at h
    cases b <;> simp [staticStatement] at h <;> obtain ⟨h1, h2⟩ := ppure h <;> exact ⟨h1.symm, h2.symm⟩

/-- The outcome of a route map behind Batfish's peer export policy. -/
theorem process_export {C O dir sess} {P P1 P2 : RoutingPolicy} {c1 c2 : String} {st : Statement} {d : Nat}
    (hP : P.statements = ⟨[.ifThen (.conjunction ⟨[.call c1, .call c2]⟩) ⟨[.static .exitAccept]⟩
      ⟨[.static .exitReject]⟩]⟩)
    (h1 : C.routingPolicies.find? c1 = some P1) (hP1 : P1.statements = ⟨[.static .returnTrue]⟩)
    (h2 : C.routingPolicies.find? c2 = some P2) (hP2 : P2.statements = ⟨[st]⟩)
    (hok : rmOK C d st = true) {out : Route} (hb : out.bgp.isSome = true)
    {o : Outcome} (h : process (mkCtx C O dir sess) P out = .ok o) :
    ∃ s0 r s', RMRes C O d st s0 r s' ∧ s0.output = out ∧ s0.readFromIntermediate = false ∧
      o.accepted = r.value ∧ o.output = s'.output := by
  obtain ⟨R, S, hc, hacc, hout⟩ := process_run h
  obtain ⟨n, stmts⟩ := P
  simp only at hP; subst hP
  rw [show policyFuel = 255 + 1 from rfl, callPolicy_cons] at hc
  obtain ⟨r0, s0, hx, hk⟩ := pbind hc
  rw [show (255 : Nat) = 254 + 1 from rfl] at hx
  simp only [exec] at hx
  obtain ⟨gr, s1, hg, hx2⟩ := pbind hx
  -- the conjunction
  rw [show (254 : Nat) = 253 + 1 from rfl, eval_conj_cons] at hg
  obtain ⟨ra, sa, hca, hg2⟩ := pbind hg
  rw [show (253 : Nat) = 252 + 1 from rfl] at hca
  obtain ⟨ra1, sa1, hca1, hra, hsa⟩ := eval_call_run h1 hca
  obtain ⟨n1, stmts1⟩ := P1
  simp only at hP1; subst hP1
  rw [show (252 : Nat) = 251 + 1 from rfl, callPolicy_cons] at hca1
  obtain ⟨rb, sb, hcb, hcb2⟩ := pbind hca1
  obtain ⟨rfl, rfl⟩ := static_exec (b := true) rfl hcb
  simp only [Bool.false_eq_true, ↓reduceIte] at hcb2
  obtain ⟨hra1, hsa1⟩ := ppure hcb2
  subst hra1 hra hsa1 hsa
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hg2
  rw [eval_conj_cons] at hg2
  obtain ⟨rc, sc, hcc, hg3⟩ := pbind hg2
  obtain ⟨rc1, sc1, hcc1, hrc, hsc⟩ := eval_call_run h2 hcc
  obtain ⟨n2, stmts2⟩ := P2
  simp only at hP2; subst hP2
  rw [callPolicy_cons] at hcc1
  obtain ⟨rd, sd, hcd, hcd2⟩ := pbind hcc1
  have hres := exec_rm d st hok 251 _ sd rd rfl hb rfl hcd
  obtain ⟨hrx, hrr⟩ := rmRes_shape _ _ _ _ _ hres
  obtain ⟨sets, heff⟩ := rmRes_eff _ _ _ _ _ hres
  obtain ⟨_, _, _, _, _, _, hsup, hdef, _, _, _⟩ := heff
  -- the value of the call to the route map
  have hval : rc1.value = rd.value ∧ rc1.exit = false ∧ sc1 = sd := by
    rcases hrr with hrr | hrr
    · simp only [hrx, hrr, Bool.false_eq_true, ↓reduceIte] at hcd2
      obtain ⟨hR, hS⟩ := ppure hcd2
      rw [← hR, ← hS]; exact ⟨rfl, rfl, rfl⟩
    · subst hrr
      simp only [Bool.false_eq_true, ↓reduceIte] at hcd2
      rw [callPolicy_nil_run] at hcd2
      cases hcd2
      exact ⟨by simp only [hdef]; rfl, rfl, rfl⟩
  obtain ⟨hv, hx1, rfl⟩ := hval
  have hsup' : sc1.suppressed = none := by rw [hsup]; rfl
  subst hsc hrc
  refine ⟨_, rd, sc1, hres, rfl, rfl, ?_⟩
  cases hrdv : rd.value
  · simp only [hv, hrdv, hx1, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hg3
    obtain ⟨hgr, hsc'⟩ := ppure hg3
    subst hgr hsc'
    simp only [Bool.false_eq_true, ↓reduceIte] at hx2
    obtain ⟨o2, s2, hx3, hx4⟩ := pbind hx2
    rw [show (254 : Nat) = 253 + 1 from rfl, execAll_cons] at hx3
    obtain ⟨re, se, hxe, hxe2⟩ := pbind hx3
    obtain ⟨rfl, rfl⟩ := exit_exec (b := false) hxe
    simp only [Bool.true_or, ↓reduceIte] at hxe2
    obtain ⟨rfl, rfl⟩ := ppure hxe2
    obtain ⟨rfl, rfl⟩ := ppure hx4
    simp only [↓reduceIte] at hk
    obtain ⟨rfl, rfl⟩ := ppure hk
    exact ⟨by rw [hacc]; simp, by rw [hout]; rfl⟩
  · simp only [hv, hrdv, hx1, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hg3
    rw [eval_conj_nil] at hg3
    obtain ⟨hgr, hsc'⟩ := ppure hg3
    subst hgr hsc'
    simp only [Bool.false_eq_true, ↓reduceIte] at hx2
    obtain ⟨o2, s2, hx3, hx4⟩ := pbind hx2
    rw [show (254 : Nat) = 253 + 1 from rfl, execAll_cons] at hx3
    obtain ⟨re, se, hxe, hxe2⟩ := pbind hx3
    obtain ⟨rfl, rfl⟩ := exit_exec (b := true) hxe
    simp only [Bool.true_or, ↓reduceIte] at hxe2
    obtain ⟨rfl, rfl⟩ := ppure hxe2
    obtain ⟨rfl, rfl⟩ := ppure hx4
    simp only [↓reduceIte] at hk
    obtain ⟨rfl, rfl⟩ := ppure hk
    refine ⟨?_, by rw [hout]; rfl⟩
    rw [hacc]
    show (true && (restoreC _ sc1).suppressed != some true) = true
    simp [restoreC, hsup']


/-! ## Abstract evaluation, with partial knowledge of the guards -/

def absRM (K : BooleanExpr → Option Bool) : Nat → Statement → List (Bool × List Statement)
  | 0, _ => []
  | d + 1, st =>
    match leafOf st with
    | some (b, sets) => [(b, sets)]
    | none =>
      match st with
      | .ifThen g ⟨[t]⟩ ⟨fs⟩ =>
        let fl := match fs with
          | [] => [(false, [])]
          | [f] => absRM K d f
          | _ => []
        match K g with
        | some true => absRM K d t
        | some false => fl
        | none => absRM K d t ++ fl
      | _ => []

theorem absRM_sound {C O} {K : BooleanExpr → Option Bool}
    (hK : ∀ g v w, K g = some v → GuardV C O g w → w = v) :
    ∀ d st s r s', RMRes C O d st s r s' → ∃ x ∈ absRM K d st, r.value = x.1 ∧ SetsEff O x.2 s s' := by
  intro d
  induction d with
  | zero => intro st s r s' h; simp [RMRes] at h
  | succ d ih =>
    intro st s r s' h
    unfold RMRes at h
    unfold absRM
    cases hl : leafOf st with
    | some bs =>
      obtain ⟨b, sets⟩ := bs
      simp only [hl] at h ⊢
      exact ⟨(b, sets), by simp, h.2.2.1, h.2.2.2⟩
    | none =>
      simp only [hl] at h ⊢
      split at h
      · rename_i g t fs
        obtain ⟨v, hgv, h1, h2⟩ := h
        have hfl : v = false → ∃ x ∈ (match fs with
            | [] => [(false, [])]
            | [f] => absRM K d f
            | _ => []), r.value = x.1 ∧ SetsEff O x.2 s s' := by
          intro hv
          have h2 := h2 hv
          split at h2
          · obtain ⟨rfl, rfl⟩ := h2
            exact ⟨(false, []), by simp, rfl, by simp [SetsEff]⟩
          · simpa using ih _ _ _ _ h2
          · exact h2.elim
        cases hk : K g with
        | none =>
          simp only [List.mem_append]
          cases v
          · obtain ⟨x, hx, h3⟩ := hfl rfl; exact ⟨x, Or.inr hx, h3⟩
          · obtain ⟨x, hx, h3⟩ := ih _ _ _ _ (h1 rfl); exact ⟨x, Or.inl hx, h3⟩
        | some b =>
          have := hK g b v hk hgv
          subst this
          cases v
          · exact hfl rfl
          · exact ih _ _ _ _ (h1 rfl)
      · exact h.elim

/-! ### Knowledge of the guards -/

theorem permits_cons (nm : String) (line : AsPathAccessListLine) (rest : List AsPathAccessListLine) (p : AsPath) :
    AsPathAccessList.permits ⟨nm, ⟨line :: rest⟩⟩ p = (regexFind line.regex p.render >>= fun b =>
      if b then pure (line.action == .permit) else AsPathAccessList.permits ⟨nm, ⟨rest⟩⟩ p) := by
  simp [AsPathAccessList.permits]
  apply bind_congr; intro x
  cases x <;> simp

theorem permits_nil (nm : String) (p : AsPath) : AsPathAccessList.permits ⟨nm, ⟨[]⟩⟩ p = pure false := by
  simp [AsPathAccessList.permits]

def permitsWith (RO : String → Option Bool) : List AsPathAccessListLine → Option Bool
  | [] => some false
  | line :: rest =>
    match RO line.regex with
    | some true => some (line.action == .permit)
    | some false => permitsWith RO rest
    | none => none

theorem permitsWith_sound {RO : String → Option Bool} {p : AsPath}
    (hRO : ∀ re b, RO re = some b → regexFind re p.render = .ok b) (nm : String) :
    ∀ lines v, permitsWith RO lines = some v → AsPathAccessList.permits ⟨nm, ⟨lines⟩⟩ p = .ok v := by
  intro lines
  induction lines with
  | nil => intro v h; simp [permitsWith] at h; subst h; rw [permits_nil]; rfl
  | cons line rest ih =>
    intro v h
    rw [permits_cons]
    simp only [permitsWith] at h
    split at h
    · rename_i hr; rw [hRO _ _ hr]; simp at h; subst h; rfl
    · rename_i hr; rw [hRO _ _ hr]; exact ih v h
    · simp at h

def isPermitHas : LineAction × CommunitySetMatchExpr → Bool
  | (.permit, .hasCommunity (.is _)) => true
  | _ => false

def hasC : CommunitySetMatchExpr → Option Community
  | .hasCommunity (.is c) => some c
  | _ => none

def cmWith (CK : Community → Option Bool) : CommunitySetMatchExpr → Option Bool
  | .hasCommunity (.is c) => CK c
  | .acl ⟨lines⟩ =>
    if lines.all isPermitHas then
      if (lines.map (fun l => (hasC l.2).bind CK)).any (· == some true) then some true
      else if (lines.map (fun l => (hasC l.2).bind CK)).all (· == some false) then some false else none
    else none
  | _ => none

theorem anyM_pure_ok {α : Type} (xs : Array α) (f : α → Bool) :
    xs.anyM (m := EvalM) (fun c => pure (f c)) = .ok (xs.any f) := by
  rw [Array.anyM_pure]; rfl

theorem hasIs_eval (C : Configuration) (cs : CommunitySet) (fuel : Nat) (c : Community) :
    CommunitySetMatchExpr.eval ⟨C, cs⟩ (fuel + 2) (.hasCommunity (.is c)) cs = .ok (cs.contains c) := by
  simp only [CommunitySetMatchExpr.eval, CommunityMatchExpr.eval]
  rw [Array.anyM_pure]
  have : (cs.toArray.any fun c_1 => c_1 == c) = cs.contains c := by
    rw [Bool.eq_iff_iff]; simp [CommunitySet.contains, Array.any_eq_true, Array.mem_iff_getElem]
  rw [this]; rfl


theorem acl_cons (C : Configuration) (cs : CommunitySet) (fuel : Nat) (l : LineAction × CommunitySetMatchExpr)
    (rest : List (LineAction × CommunitySetMatchExpr)) :
    CommunitySetMatchExpr.eval ⟨C, cs⟩ (fuel + 1) (.acl ⟨l :: rest⟩) cs =
      (CommunitySetMatchExpr.eval ⟨C, cs⟩ fuel l.2 cs >>= fun b =>
        if b then pure (l.1 == .permit) else CommunitySetMatchExpr.eval ⟨C, cs⟩ (fuel + 1) (.acl ⟨rest⟩) cs) := by
  simp [CommunitySetMatchExpr.eval]
  apply bind_congr; intro x
  cases x <;> simp

theorem acl_nil (C : Configuration) (cs : CommunitySet) (fuel : Nat) :
    CommunitySetMatchExpr.eval ⟨C, cs⟩ (fuel + 1) (.acl ⟨[]⟩) cs = pure false := by
  simp [CommunitySetMatchExpr.eval]

theorem acl_eval (C : Configuration) (cs : CommunitySet) (fuel : Nat) :
    ∀ lines : List (LineAction × CommunitySetMatchExpr), lines.all isPermitHas = true →
    CommunitySetMatchExpr.eval ⟨C, cs⟩ (fuel + 3) (.acl ⟨lines⟩) cs =
      .ok (lines.any fun l => match hasC l.2 with | some c => cs.contains c | none => false) := by
  intro lines
  induction lines with
  | nil => intro _; rw [acl_nil]; rfl
  | cons l rest ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [acl_cons]
    obtain ⟨a, e⟩ := l
    unfold isPermitHas at h
    split at h
    · rename_i c heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [show fuel + 2 = fuel + 0 + 2 from rfl, hasIs_eval]
      cases hc : cs.contains c
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih h.2]
        simp [hasC, hc]
        rfl
      · simp [hasC, hc]; rfl
    · simp at h

theorem ref_eval {C : Configuration} {cs : CommunitySet} {fuel : Nat} {name : String} {e : CommunitySetMatchExpr}
    (he : C.communitySetMatchExprs.find? name = some e) :
    CommunitySetMatchExpr.eval ⟨C, cs⟩ (fuel + 1) (.reference name) cs = CommunitySetMatchExpr.eval ⟨C, cs⟩ fuel e cs := by
  simp [CommunitySetMatchExpr.eval, he]

theorem cmWith_sound {CK : Community → Option Bool} {C : Configuration} {cs : CommunitySet}
    (hCK : ∀ c b, CK c = some b → cs.contains c = b) {name : String} {e : CommunitySetMatchExpr}
    (he : C.communitySetMatchExprs.find? name = some e) {v w : Bool} (hv : cmWith CK e = some v)
    (hw : CommunitySetMatchExpr.eval ⟨C, cs⟩ policyFuel (.reference name) cs = .ok w) : w = v := by
  rw [show policyFuel = 255 + 1 from rfl, ref_eval he] at hw
  unfold cmWith at hv
  split at hv
  · rename_i c
    rw [show (255 : Nat) = 253 + 2 from rfl, hasIs_eval] at hw
    cases hw
    exact hCK c v hv
  · rename_i lines
    split at hv
    · rename_i hall'
      rw [show (255 : Nat) = 252 + 3 from rfl, acl_eval _ _ _ _ hall'] at hw
      cases hw
      have key : ∀ l ∈ lines, (match hasC l.2 with | some c => cs.contains c | none => false) =
          (((hasC l.2).bind CK) == some true) ∨ (hasC l.2).bind CK = none := by
        intro l hl
        cases hh : hasC l.2 with
        | none => left; rfl
        | some c =>
          simp only [Option.bind_some]
          cases hk : CK c with
          | none => right; rfl
          | some b => left; rw [hCK c b hk]; cases b <;> rfl
      split at hv
      · rename_i hany
        simp at hv; subst hv
        simp only [List.any_map, List.any_eq_true, Function.comp, beq_iff_eq] at hany
        obtain ⟨l, hl, hk⟩ := hany
        simp only [List.any_eq_true]
        refine ⟨l, hl, ?_⟩
        rcases key l hl with h1 | h1
        · rw [h1, hk]; rfl
        · rw [h1] at hk; cases hk
      · split at hv
        · rename_i _ hallf
          simp at hv; subst hv
          simp only [List.all_map, List.all_eq_true, Function.comp, beq_iff_eq] at hallf
          simp only [List.any_eq_false]
          intro l hl
          rcases key l hl with h1 | h1
          · rw [h1, hallf l hl]; simp
          · rw [hallf l hl] at h1; cases h1
        · simp at hv
    · simp at hv
  · simp at hv

def Kof (C : Configuration) (CK : Community → Option Bool) (RO : String → Option Bool)
    (PO : String → Option Bool) : BooleanExpr → Option Bool
  | .legacyMatchAsPath name => (C.asPathAccessLists.find? name).bind (fun l => permitsWith RO l.lines.toList)
  | .matchCommunities .input (.reference name) => (C.communitySetMatchExprs.find? name).bind (cmWith CK)
  | .matchPrefixSet (.named name) => PO name
  | _ => none

theorem Kof_sound {C : Configuration} {O : Route} {CK : Community → Option Bool} {RO PO : String → Option Bool}
    (hCK : ∀ c b, CK c = some b → O.communities.contains c = b)
    (hRO : ∀ re b, RO re = some b → regexFind re O.asPath.render = .ok b)
    (hPO : ∀ name b l, PO name = some b → C.routeFilterLists.find? name = some l → l.permits O.network = b) :
    ∀ g v w, Kof C CK RO PO g = some v → GuardV C O g w → w = v := by
  intro g v w hk hg
  unfold Kof at hk
  split at hk
  · rename_i name
    obtain ⟨l, hl, hp⟩ := hg
    rw [hl] at hk
    simp only [Option.bind_some] at hk
    have := permitsWith_sound hRO l.name l.lines.toList v hk
    obtain ⟨nm, ⟨lines⟩⟩ := l
    simp only at this
    rw [this] at hp; cases hp; rfl
  · rename_i name
    cases he : C.communitySetMatchExprs.find? name with
    | none => rw [he] at hk; simp at hk
    | some e =>
      rw [he] at hk
      exact cmWith_sound hCK he hk hg
  · rename_i name
    obtain ⟨l, hl, hp⟩ := hg
    rw [← hp]; exact hPO name v l hk hl
  · simp at hk

end FT
