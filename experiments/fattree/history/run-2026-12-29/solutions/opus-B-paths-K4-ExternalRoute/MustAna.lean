import experiments.fattree.runs.trial.AnaSound

/-!
# A flow-sensitive variant of the analysis: a community a policy has surely set

Each possible result comes with a flag: when it is set, the output route carries the community `C`.
-/

namespace FatTree.Paths.K4.Must
open LeanBatfish LeanBatfish.Policy FatTree.Paths.K4.Ana

abbrev FL := List (Result × Bool)

def setsC (C : Community) : CommunitySetExpr → Bool
  | .union es => match es.toList with
    | [.input, .literal cs] => cs.contains C
    | _ => false
  | _ => false

def isStop (r : Result) : Bool := r.exit || r.ret

/-- The results for any flag that the lower bound `b` allows. -/
def both {α : Type} (g : Bool → Option (List α)) (b : Bool) : Option (List α) :=
  if b then g true else do
    let A ← g false
    let B ← g true
    pure (A ++ B)

def seqA (f : Bool → Statement → Option FL) : Bool → List Statement → Option (List (Option Result × Bool))
  | fin, [] => some [(none, fin)]
  | fin, st :: rest => do
    let R ← f fin st
    let stops := (R.filter (isStop ·.1)).map fun x => (some x.1, x.2)
    let conts := R.filter (!isStop ·.1)
    if conts.isEmpty then pure stops else do
      let tail ← both (seqA f · rest) (conts.all (·.2))
      pure (stops ++ tail)

def seqC (f : Bool → Statement → Option FL) : Bool → List Statement → Option FL
  | fin, [] => some [({ fallThrough := true, value := false }, fin)]
  | fin, st :: rest => do
    let R ← f fin st
    let exits := R.filter (·.1.exit)
    let rets := (R.filter fun x => !x.1.exit && x.1.ret).map fun x => ({ x.1 with ret := false }, x.2)
    let conts := R.filter (!isStop ·.1)
    if conts.isEmpty then pure (exits ++ rets) else do
      let tail ← both (seqC f · rest) (conts.all (·.2))
      pure (exits ++ rets ++ tail)

def seqConj (f : Bool → BooleanExpr → Option FL) : Bool → List BooleanExpr → Option FL
  | fin, [] => some [({ value := true }, fin)]
  | fin, e :: rest => do
    let R ← f fin e
    let exits := R.filter (·.1.exit)
    let falses := (R.filter fun x => !x.1.exit && !x.1.value).map fun x => ({ x.1 with ret := false }, x.2)
    let conts := R.filter fun x => !x.1.exit && x.1.value
    if conts.isEmpty then pure (exits ++ falses) else do
      let tail ← both (seqConj f · rest) (conts.all (·.2))
      pure (exits ++ falses ++ tail)

def seqDisj (f : Bool → BooleanExpr → Option FL) : Bool → List BooleanExpr → Option FL
  | fin, [] => some [({ value := false }, fin)]
  | fin, e :: rest => do
    let R ← f fin e
    let exits := R.filter (·.1.exit)
    let trues := (R.filter fun x => !x.1.exit && x.1.value).map fun x => ({ x.1 with ret := false }, x.2)
    let conts := R.filter fun x => !x.1.exit && !x.1.value
    if conts.isEmpty then pure (exits ++ trues) else do
      let tail ← both (seqDisj f · rest) (conts.all (·.2))
      pure (exits ++ trues ++ tail)

mutual

def mAll (c : Configuration) (O : Oracle) (K : List Community) (C : Community) :
    Nat → Bool → Array Statement → Option (List (Option Result × Bool))
  | 0, _, _ => none
  | fuel + 1, fin, stmts => seqA (mExec c O K C fuel) fin stmts.toList

def mCall (c : Configuration) (O : Oracle) (K : List Community) (C : Community) :
    Nat → Bool → RoutingPolicy → Option FL
  | 0, _, _ => none
  | fuel + 1, fin, p => seqC (mExec c O K C fuel) fin p.statements.toList

def mExec (c : Configuration) (O : Oracle) (K : List Community) (C : Community) :
    Nat → Bool → Statement → Option FL
  | 0, _, _ => none
  | fuel + 1, fin, st =>
    match st with
    | .static t => (staticRes t).map (·.map (·, fin))
    | .ifThen g ts fs => do
      let G ← mEval c O K C fuel fin g
      let parts ← G.mapM fun x => if x.1.exit then pure [x] else do
        let T ← both (fun b => mAll c O K C fuel b (if x.1.value then ts else fs)) x.2
        pure (T.map fun y => (y.1.getD { fallThrough := true }, y.2))
      pure parts.flatten
    | .call name =>
      match c.routingPolicies.find? name with
      | some p => do let R ← mCall c O K C fuel fin p; pure (R.map fun x => ({ x.1 with ret := false }, x.2))
      | none => none
    | .comment => some [({}, fin)]
    | .setLocalPreference (.literal _) => some [({}, fin)]
    | .setMetric (.literal _) => some [({}, fin)]
    | .setCommunities e => if okComm K e then some [({}, setsC C e)] else none
    | .traceable inner => do
      let T ← mAll c O K C fuel fin inner
      pure (T.map fun y => (y.1.getD { fallThrough := true }, y.2))
    | _ => none

def mEval (c : Configuration) (O : Oracle) (K : List Community) (C : Community) :
    Nat → Bool → BooleanExpr → Option FL
  | 0, _, _ => none
  | fuel + 1, fin, e =>
    match e with
    | .static .true => some [({ value := true }, fin)]
    | .static .false => some [({ value := false }, fin)]
    | .call name =>
      match c.routingPolicies.find? name with
      | some p => do let R ← mCall c O K C fuel fin p; pure (R.map fun x => ({ x.1 with ret := false }, x.2))
      | none => none
    | .conjunction es => seqConj (mEval c O K C fuel) fin es.toList
    | .disjunction es => seqDisj (mEval c O K C fuel) fin es.toList
    | .not e => do
      let R ← mEval c O K C fuel fin e
      pure (R.map fun x => (if x.1.exit then x.1 else { value := !x.1.value }, x.2))
    | .legacyMatchAsPath n => some ((atomRes (O.asPath n)).map (·, false))
    | .matchCommunities .input (.reference n) => some ((atomRes (O.comm n)).map (·, false))
    | .matchPrefixSet (.named n) => some ((atomRes (O.pfx n)).map (·, false))
    | _ => none

end


open Std.Do

theorem both_sub {α : Type} {g : Bool → Option (List α)} {b : Bool} {L : List α} (h : both g b = some L)
    (e : Bool) (he : b = true → e = true) : ∃ L', g e = some L' ∧ ∀ x ∈ L', x ∈ L := by
  unfold both at h
  cases b
  · simp only [Bool.false_eq_true, ite_false, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨A, hA, B, hB, rfl⟩ := h
    cases e
    · exact ⟨A, hA, fun x hx => List.mem_append_left _ hx⟩
    · exact ⟨B, hB, fun x hx => List.mem_append_right _ hx⟩
  · simp only [ite_true] at h
    rw [he rfl]
    exact ⟨L, h, fun x hx => hx⟩

/-- The community `C` is on the output route. -/
abbrev G (C : Community) (s : State) : Prop := s.output.communities.contains C = true

theorem seqA_cons {f : Bool → Statement → Option FL} {fin : Bool} {st : Statement} {rest : List Statement}
    {Lr : List (Option Result × Bool)} (h : seqA f fin (st :: rest) = some Lr) :
    ∃ R, f fin st = some R ∧ (∀ y ∈ R, isStop y.1 = true → (some y.1, y.2) ∈ Lr) ∧
      (∀ y ∈ R, isStop y.1 = false → ∀ e : Bool, (y.2 = true → e = true) →
        ∃ Lr', seqA f e rest = some Lr' ∧ ∀ x ∈ Lr', x ∈ Lr) := by
  simp only [seqA, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨R, hR, h⟩ := h
  refine ⟨R, hR, ?_, ?_⟩
  · intro y hy hs
    have hm : (some y.1, y.2) ∈ (R.filter (isStop ·.1)).map fun x => (some x.1, x.2) :=
      List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy, hs⟩, rfl⟩
    split at h
    · simp only [Option.pure_def, Option.some.injEq] at h; subst h; exact hm
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨tail, _, rfl⟩ := h
      exact List.mem_append_left _ hm
  · intro y hy hs e he
    have hc : y ∈ R.filter (!isStop ·.1) := List.mem_filter.mpr ⟨hy, by simp [hs]⟩
    split at h
    · rename_i hemp; simp only [List.isEmpty_iff] at hemp; rw [hemp] at hc; cases hc
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨tail, ht, rfl⟩ := h
      obtain ⟨L', hL', hsub⟩ := both_sub ht e (fun hall => he (List.all_eq_true.mp hall y hc))
      exact ⟨L', hL', fun x hx => List.mem_append_right _ (hsub x hx)⟩

theorem seqC_cons {f : Bool → Statement → Option FL} {fin : Bool} {st : Statement} {rest : List Statement}
    {Lr : FL} (h : seqC f fin (st :: rest) = some Lr) :
    ∃ R, f fin st = some R ∧ (∀ y ∈ R, y.1.exit = true → y ∈ Lr) ∧
      (∀ y ∈ R, y.1.exit = false → y.1.ret = true → ({ y.1 with ret := false }, y.2) ∈ Lr) ∧
      (∀ y ∈ R, isStop y.1 = false → ∀ e : Bool, (y.2 = true → e = true) →
        ∃ Lr', seqC f e rest = some Lr' ∧ ∀ x ∈ Lr', x ∈ Lr) := by
  simp only [seqC, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨R, hR, h⟩ := h
  have key : ∀ x, x ∈ R.filter (·.1.exit) ++ (R.filter fun x => !x.1.exit && x.1.ret).map
      (fun x => ({ x.1 with ret := false }, x.2)) → x ∈ Lr := by
    intro x hx
    split at h
    · simp only [Option.pure_def, Option.some.injEq] at h; subst h; exact hx
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨tail, _, rfl⟩ := h
      exact List.mem_append_left _ hx
  refine ⟨R, hR, fun y hy he => key _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hy, he⟩)),
    fun y hy he hr => key _ (List.mem_append_right _ (List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy, by simp [he, hr]⟩, rfl⟩)), ?_⟩
  intro y hy hs e he
  have hc : y ∈ R.filter (!isStop ·.1) := List.mem_filter.mpr ⟨hy, by simp [hs]⟩
  split at h
  · rename_i hemp; simp only [List.isEmpty_iff] at hemp; rw [hemp] at hc; cases hc
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨tail, ht, rfl⟩ := h
    obtain ⟨L', hL', hsub⟩ := both_sub ht e (fun hall => he (List.all_eq_true.mp hall y hc))
    exact ⟨L', hL', fun x hx => List.mem_append_right _ (hsub x hx)⟩

theorem seqConj_cons {f : Bool → BooleanExpr → Option FL} {fin : Bool} {st : BooleanExpr} {rest : List BooleanExpr}
    {Lr : FL} (h : seqConj f fin (st :: rest) = some Lr) :
    ∃ R, f fin st = some R ∧ (∀ y ∈ R, y.1.exit = true → y ∈ Lr) ∧
      (∀ y ∈ R, y.1.exit = false → y.1.value = false → ({ y.1 with ret := false }, y.2) ∈ Lr) ∧
      (∀ y ∈ R, y.1.exit = false → y.1.value = true → ∀ e : Bool, (y.2 = true → e = true) →
        ∃ Lr', seqConj f e rest = some Lr' ∧ ∀ x ∈ Lr', x ∈ Lr) := by
  simp only [seqConj, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨R, hR, h⟩ := h
  have key : ∀ x, x ∈ R.filter (·.1.exit) ++ (R.filter fun x => !x.1.exit && !x.1.value).map
      (fun x => ({ x.1 with ret := false }, x.2)) → x ∈ Lr := by
    intro x hx
    split at h
    · simp only [Option.pure_def, Option.some.injEq] at h; subst h; exact hx
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨tail, _, rfl⟩ := h
      exact List.mem_append_left _ hx
  refine ⟨R, hR, fun y hy he => key _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hy, he⟩)),
    fun y hy he hr => key _ (List.mem_append_right _ (List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy, by simp [he, hr]⟩, rfl⟩)), ?_⟩
  intro y hy hs hv e he
  have hc : y ∈ R.filter (fun x => !x.1.exit && x.1.value) := List.mem_filter.mpr ⟨hy, by simp [hs, hv]⟩
  split at h
  · rename_i hemp; simp only [List.isEmpty_iff] at hemp; rw [hemp] at hc; cases hc
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨tail, ht, rfl⟩ := h
    obtain ⟨L', hL', hsub⟩ := both_sub ht e (fun hall => he (List.all_eq_true.mp hall y hc))
    exact ⟨L', hL', fun x hx => List.mem_append_right _ (hsub x hx)⟩

theorem seqDisj_cons {f : Bool → BooleanExpr → Option FL} {fin : Bool} {st : BooleanExpr} {rest : List BooleanExpr}
    {Lr : FL} (h : seqDisj f fin (st :: rest) = some Lr) :
    ∃ R, f fin st = some R ∧ (∀ y ∈ R, y.1.exit = true → y ∈ Lr) ∧
      (∀ y ∈ R, y.1.exit = false → y.1.value = true → ({ y.1 with ret := false }, y.2) ∈ Lr) ∧
      (∀ y ∈ R, y.1.exit = false → y.1.value = false → ∀ e : Bool, (y.2 = true → e = true) →
        ∃ Lr', seqDisj f e rest = some Lr' ∧ ∀ x ∈ Lr', x ∈ Lr) := by
  simp only [seqDisj, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨R, hR, h⟩ := h
  have key : ∀ x, x ∈ R.filter (·.1.exit) ++ (R.filter fun x => !x.1.exit && x.1.value).map
      (fun x => ({ x.1 with ret := false }, x.2)) → x ∈ Lr := by
    intro x hx
    split at h
    · simp only [Option.pure_def, Option.some.injEq] at h; subst h; exact hx
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨tail, _, rfl⟩ := h
      exact List.mem_append_left _ hx
  refine ⟨R, hR, fun y hy he => key _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hy, he⟩)),
    fun y hy he hr => key _ (List.mem_append_right _ (List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy, by simp [he, hr]⟩, rfl⟩)), ?_⟩
  intro y hy hs hv e he
  have hc : y ∈ R.filter (fun x => !x.1.exit && !x.1.value) := List.mem_filter.mpr ⟨hy, by simp [hs, hv]⟩
  split at h
  · rename_i hemp; simp only [List.isEmpty_iff] at hemp; rw [hemp] at hc; cases hc
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨tail, ht, rfl⟩ := h
    obtain ⟨L', hL', hsub⟩ := both_sub ht e (fun hall => he (List.all_eq_true.mp hall y hc))
    exact ⟨L', hL', fun x hx => List.mem_append_right _ (hsub x hx)⟩

theorem eval_setsC {C : Community} {e : CommunitySetExpr} (he : setsC C e = true)
    (ctx : CommunityContext) {cs' : CommunitySet} (h : e.eval ctx policyFuel = .ok cs') :
    cs'.contains C = true := by
  cases e with
  | union es =>
    rcases es with ⟨l⟩
    simp only [setsC] at he
    split at he
    · rename_i _ lit
      have hf : policyFuel = 254 + 1 + 1 := rfl
      generalize 254 = k at hf
      rw [hf] at h
      simp only [CommunitySetExpr.eval, Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil] at h
      simp [pure, Except.pure, bind, Except.bind] at h
      simp only [Functor.map, Except.map, Except.ok.injEq] at h
      subst h
      rw [Comm.contains_ofArray]
      simp only [List.map_toArray, List.map_cons, List.map_nil, Array.mem_flatten, List.mem_toArray,
        List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      right
      have := Comm.contains_ofArray lit C
      simp only [CommunitySet.contains, Array.contains_iff_mem] at this
      rw [this]
      simpa using he
    · cases he
  | _ => simp [setsC] at he

theorem mifThen_spec {c : Configuration} {O : Oracle} {K : List Community} {C : Community} {fuel : Nat}
    {fin : Bool} {g : BooleanExpr} {ts fs : Array Statement}
    (h : (mExec c O K C (fuel + 1) fin (.ifThen g ts fs)).isSome = true) :
    (mEval c O K C fuel fin g).isSome = true ∧
    (∀ x ∈ (mEval c O K C fuel fin g).getD [], x.1.exit = true → x ∈ (mExec c O K C (fuel + 1) fin (.ifThen g ts fs)).getD []) ∧
    (∀ x ∈ (mEval c O K C fuel fin g).getD [], x.1.exit = false → ∀ e : Bool, (x.2 = true → e = true) →
      (mAll c O K C fuel e (if x.1.value = true then ts else fs)).isSome = true ∧
      ∀ o ∈ (mAll c O K C fuel e (if x.1.value = true then ts else fs)).getD [],
        (o.1.getD { fallThrough := true }, o.2) ∈ (mExec c O K C (fuel + 1) fin (.ifThen g ts fs)).getD []) := by
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp h
  simp only [mExec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hL
  obtain ⟨G, hG, parts, hparts, rfl⟩ := hL
  have hp := mapM_some hparts
  obtain ⟨hp1, hp2⟩ := hp
  simp only [mExec, hG, hparts, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some,
    Option.isSome_some, true_and]
  refine ⟨fun x hx he => ?_, fun x hx he e hfe => ?_⟩
  · subst hp1
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hx, by simp [he]⟩
  · have hsome := hp2 x hx
    simp only [he, Bool.false_eq_true, ite_false] at hsome
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hsome
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hT
    obtain ⟨T', hT', rfl⟩ := hT
    obtain ⟨L', hL', hsub⟩ := both_sub hT' e hfe
    refine ⟨by rw [hL']; rfl, fun o ho => ?_⟩
    subst hp1
    refine List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hx, ?_⟩
    simp only [he, Bool.false_eq_true, ite_false, hT', Option.bind_some, Option.pure_def, Option.getD_some]
    rw [hL'] at ho
    exact List.mem_map_of_mem (hsub o ho)

theorem mcall_spec {c : Configuration} {O : Oracle} {K : List Community} {C : Community} {fuel : Nat}
    {fin : Bool} {name : String} (h : (mExec c O K C (fuel + 1) fin (.call name)).isSome = true) :
    ∃ p, c.routingPolicies.find? name = some p ∧ (mCall c O K C fuel fin p).isSome = true ∧
      ∀ x ∈ (mCall c O K C fuel fin p).getD [], ({ x.1 with ret := false }, x.2) ∈
        (mExec c O K C (fuel + 1) fin (.call name)).getD [] := by
  simp only [mExec] at h ⊢
  rcases hp : c.routingPolicies.find? name with _ | p
  · simp [hp] at h
  · rcases hA : mCall c O K C fuel fin p with _ | R
    · simp [hp, hA] at h
    · refine ⟨p, rfl, by rw [hA]; rfl, fun x hx => ?_⟩
      simp only [hp, hA, Option.getD_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hx ⊢
      exact List.mem_map_of_mem hx

theorem mcallE_spec {c : Configuration} {O : Oracle} {K : List Community} {C : Community} {fuel : Nat}
    {fin : Bool} {name : String} (h : (mEval c O K C (fuel + 1) fin (.call name)).isSome = true) :
    ∃ p, c.routingPolicies.find? name = some p ∧ (mCall c O K C fuel fin p).isSome = true ∧
      ∀ x ∈ (mCall c O K C fuel fin p).getD [], ({ x.1 with ret := false }, x.2) ∈
        (mEval c O K C (fuel + 1) fin (.call name)).getD [] := by
  simp only [mEval] at h ⊢
  rcases hp : c.routingPolicies.find? name with _ | p
  · simp [hp] at h
  · rcases hA : mCall c O K C fuel fin p with _ | R
    · simp [hp, hA] at h
    · refine ⟨p, rfl, by rw [hA]; rfl, fun x hx => ?_⟩
      simp only [hp, hA, Option.getD_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hx ⊢
      exact List.mem_map_of_mem hx

theorem mtrace_spec {c : Configuration} {O : Oracle} {K : List Community} {C : Community} {fuel : Nat}
    {fin : Bool} {inner : Array Statement} (h : (mExec c O K C (fuel + 1) fin (.traceable inner)).isSome = true) :
    (mAll c O K C fuel fin inner).isSome = true ∧
      ∀ o ∈ (mAll c O K C fuel fin inner).getD [], (o.1.getD { fallThrough := true }, o.2) ∈
        (mExec c O K C (fuel + 1) fin (.traceable inner)).getD [] := by
  simp only [mExec] at h ⊢
  rcases hA : mAll c O K C fuel fin inner with _ | T
  · simp [hA] at h
  · refine ⟨by simp, fun o ho => ?_⟩
    simp only [hA, Option.getD_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at ho ⊢
    exact List.mem_map_of_mem ho

theorem mnot_spec {c : Configuration} {O : Oracle} {K : List Community} {C : Community} {fuel : Nat}
    {fin : Bool} {e : BooleanExpr} (h : (mEval c O K C (fuel + 1) fin (.not e)).isSome = true) :
    (mEval c O K C fuel fin e).isSome = true ∧
      ∀ x ∈ (mEval c O K C fuel fin e).getD [], (if x.1.exit then x.1 else { value := !x.1.value }, x.2) ∈
        (mEval c O K C (fuel + 1) fin (.not e)).getD [] := by
  simp only [mEval] at h ⊢
  rcases hA : mEval c O K C fuel fin e with _ | R
  · simp [hA] at h
  · refine ⟨by simp, fun x hx => ?_⟩
    simp only [hA, Option.getD_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hx ⊢
    exact List.mem_map_of_mem hx

theorem mem_or_bool {α : Type} (L : List α) (r : α) (b : Bool) :
    ((∃ a, a ∈ L ∧ a = r ∧ b = false) ∨ (∃ a, a ∈ L ∧ a = r ∧ b = true)) ↔ r ∈ L := by
  cases b <;> simp

set_option maxHeartbeats 4000000 in
theorem msound (ctx0 : Context) (o0 : Route) (K : List Community) (O : Oracle) (C : Community)
    (hO : OracleOk O ctx0)
    (hU : ctx0.useOutputAttributes = false) (hB : ctx0.outputKind = .bgp)
    (hC : ctx0.original.communities = o0.communities) (hBgp : o0.bgp.isSome = true) : ∀ fuel,
    (∀ fin stmts, ⦃fun ctx s => ⌜fin = decide (G C s) ∧ Fr ctx0 o0 K ctx s ∧ (mAll ctx0.config O K C fuel fin stmts).isSome⌝⦄
      execAll fuel stmts
      ⦃⇓? res ctx s => ⌜Fr ctx0 o0 K ctx s ∧ ∃ f, (res, f) ∈ (mAll ctx0.config O K C fuel fin stmts).getD [] ∧ (f = true → G C s)⌝⦄) ∧
    (∀ fin p, ⦃fun ctx s => ⌜fin = decide (G C s) ∧ Fr ctx0 o0 K ctx s ∧ (mCall ctx0.config O K C fuel fin p).isSome⌝⦄
      callPolicy fuel p
      ⦃⇓? r ctx s => ⌜Fr ctx0 o0 K ctx s ∧ ∃ f, (r, f) ∈ (mCall ctx0.config O K C fuel fin p).getD [] ∧ (f = true → G C s)⌝⦄) ∧
    (∀ fin st, ⦃fun ctx s => ⌜fin = decide (G C s) ∧ Fr ctx0 o0 K ctx s ∧ (mExec ctx0.config O K C fuel fin st).isSome⌝⦄
      exec fuel st
      ⦃⇓? r ctx s => ⌜Fr ctx0 o0 K ctx s ∧ ∃ f, (r, f) ∈ (mExec ctx0.config O K C fuel fin st).getD [] ∧ (f = true → G C s)⌝⦄) ∧
    (∀ fin e, ⦃fun ctx s => ⌜fin = decide (G C s) ∧ Fr ctx0 o0 K ctx s ∧ (mEval ctx0.config O K C fuel fin e).isSome⌝⦄
      eval fuel e
      ⦃⇓? r ctx s => ⌜Fr ctx0 o0 K ctx s ∧ ∃ f, (r, f) ∈ (mEval ctx0.config O K C fuel fin e).getD [] ∧ (f = true → G C s)⌝⦄) := by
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
    refine ⟨fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_⟩ <;>
      mvcgen [execAll, callPolicy, exec, eval] <;> simp_all [mAll, mCall, mExec, mEval]
  | succ fuel ih =>
    obtain ⟨hAll, hCall, hExec, hEval⟩ := ih
    refine ⟨fun fin stmts => ?_, fun fin p => ?_, fun fin st => ?_, fun fin e => ?_⟩
    · mvcgen [execAll, hExec]
      invariants
      · Invariant.withEarlyReturnNewDo
          (onContinue := fun cur _ ctx s => ⌜Fr ctx0 o0 K ctx s ∧ ∃ Lr,
            seqA (mExec ctx0.config O K C fuel) (decide (G C s)) cur.suffix = some Lr ∧
            (∀ x ∈ Lr, x ∈ (mAll ctx0.config O K C (fuel + 1) fin stmts).getD [])⌝)
          (onReturn := fun r _ ctx s => ⌜Fr ctx0 o0 K ctx s ∧ ∃ f, (r, f) ∈ (mAll ctx0.config O K C (fuel + 1) fin stmts).getD [] ∧ (f = true → G C s)⌝)
          (onExcept := ExceptConds.true)
      all_goals clear hAll hCall hExec hEval hLift
      all_goals try simp only [true_and]
      case vc1.step.pre =>
        rename_i _ _ _ _ _ _ _ _ _ _ hinv
        rcases hinv with ⟨_, hfr, Lr, hLr, _⟩ | ⟨_, _, hnil, _⟩
        · obtain ⟨R, hR, _⟩ := seqA_cons hLr
          exact ⟨hfr, by rw [hR]; rfl⟩
        · cases hnil
      case vc2.step.post.success.isTrue =>
        rename_i _ _ _ _ _ _ _ _ _ _ hinv r hst _ _ hmem
        rcases hinv with ⟨_, _, Lr, hLr, hsub⟩ | ⟨_, _, hnil, _⟩
        · obtain ⟨R, hR, hstop, _⟩ := seqA_cons hLr
          obtain ⟨hfr, f, hf, hg⟩ := hmem
          rw [hR] at hf
          exact Or.inr ⟨some r, rfl, hfr, f, hsub _ (hstop (r, f) hf (by simpa [isStop] using hst)), hg⟩
        · cases hnil
      case vc3.step.post.success.isFalse =>
        rename_i _ _ _ _ _ _ _ _ _ _ hinv r hst _ _ hmem
        rcases hinv with ⟨_, _, Lr, hLr, hsub⟩ | ⟨_, _, hnil, _⟩
        · obtain ⟨R, hR, _, hcont⟩ := seqA_cons hLr
          obtain ⟨hfr, f, hf, hg⟩ := hmem
          rw [hR] at hf
          obtain ⟨Lr', hLr', hsub'⟩ := hcont (r, f) hf (by simpa [isStop] using hst) (decide (G C _))
            (fun hf => by simpa using hg hf)
          exact Or.inl ⟨hfr, Lr', hLr', fun x hx => hsub _ (hsub' x hx)⟩
        · cases hnil
      case vc5.succ.refine_1.pre =>
        rename_i _ _ hpre
        obtain ⟨hfin, hfr, hs⟩ := hpre
        obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hs
        refine Or.inl ⟨hfr, L, ?_, by simp [hL]⟩
        rw [← hfin]; simpa [mAll] using hL
      case vc6.succ.refine_1.post.success.h_1 =>
        rename_i _ _ _ _ a hr _ _ h
        rcases h with ⟨hn, _⟩ | ⟨a', ha', _, hfr, f, hf, hg⟩
        · rw [hr] at hn; cases hn
        · rw [hr] at ha'; cases ha'; exact ⟨hfr, f, hf, hg⟩
      case vc7.succ.refine_1.post.success.h_2 =>
        rename_i _ _ _ _ hr _ _ h
        rcases h with ⟨_, hfr, Lr, hLr, hsub⟩ | ⟨a', ha', _⟩
        · simp only [seqA, Option.some.injEq] at hLr
          subst hLr
          exact ⟨hfr, _, hsub _ (List.mem_singleton_self _), by simp⟩
        · rw [hr] at ha'; cases ha'
    · mvcgen [callPolicy, hExec]
      invariants
      · Invariant.withEarlyReturnNewDo
          (onContinue := fun cur _ ctx s => ⌜Fr ctx0 o0 K ctx s ∧ ∃ Lr,
            seqC (mExec ctx0.config O K C fuel) (decide (G C s)) cur.suffix = some Lr ∧
            (∀ x ∈ Lr, x ∈ (mCall ctx0.config O K C (fuel + 1) fin p).getD [])⌝)
          (onReturn := fun r _ ctx s => ⌜Fr ctx0 o0 K ctx s ∧ ∃ f, (r, f) ∈ (mCall ctx0.config O K C (fuel + 1) fin p).getD [] ∧ (f = true → G C s)⌝)
          (onExcept := ExceptConds.true)
      all_goals clear hAll hCall hExec hEval hLift
      all_goals try simp only [true_and]
      case vc1.step.pre =>
        rename_i _ _ _ _ _ _ _ _ _ _ hinv
        rcases hinv with ⟨_, hfr, Lr, hLr, _⟩ | ⟨_, _, hnil, _⟩
        · obtain ⟨R, hR, _⟩ := seqC_cons hLr
          exact ⟨hfr, by rw [hR]; rfl⟩
        · cases hnil
      case vc2.step.post.success.isTrue =>
        rename_i _ _ _ _ _ _ _ _ _ _ hinv r hst _ _ hmem
        rcases hinv with ⟨_, _, Lr, hLr, hsub⟩ | ⟨_, _, hnil, _⟩
        · obtain ⟨R, hR, hexit, _⟩ := seqC_cons hLr
          obtain ⟨hfr, f, hf, hg⟩ := hmem
          rw [hR] at hf
          exact Or.inr ⟨r, rfl, hfr, f, hsub _ (hexit (r, f) hf hst), hg⟩
        · cases hnil
      case vc3.step.post.success.isFalse.isTrue =>
        rename_i _ _ _ _ _ _ _ _ _ _ hinv r hne hret _ _ hmem
        rcases hinv with ⟨_, _, Lr, hLr, hsub⟩ | ⟨_, _, hnil, _⟩
        · obtain ⟨R, hR, _, hr, _⟩ := seqC_cons hLr
          obtain ⟨hfr, f, hf, hg⟩ := hmem
          rw [hR] at hf
          exact Or.inr ⟨_, rfl, hfr, f, hsub _ (hr (r, f) hf (by simpa using hne) hret), hg⟩
        · cases hnil
      case vc4.step.post.success.isFalse.isFalse =>
        rename_i _ _ _ _ _ _ _ _ _ _ hinv r hne hret _ _ hmem
        rcases hinv with ⟨_, _, Lr, hLr, hsub⟩ | ⟨_, _, hnil, _⟩
        · obtain ⟨R, hR, _, _, hcont⟩ := seqC_cons hLr
          obtain ⟨hfr, f, hf, hg⟩ := hmem
          rw [hR] at hf
          obtain ⟨Lr', hLr', hsub'⟩ := hcont (r, f) hf (by simp [isStop, hne, hret]) (decide (G C _))
            (fun hf => by simpa using hg hf)
          exact Or.inl ⟨hfr, Lr', hLr', fun x hx => hsub _ (hsub' x hx)⟩
        · cases hnil
      case vc6.succ.refine_2.pre =>
        rename_i _ _ hpre
        obtain ⟨hfin, hfr, hs⟩ := hpre
        obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hs
        refine Or.inl ⟨hfr, L, ?_, by simp [hL]⟩
        rw [← hfin]; simpa [mCall] using hL
      case vc7.succ.refine_2.post.success.h_1 =>
        rename_i _ _ _ _ a hr _ _ h
        rcases h with ⟨hn, _⟩ | ⟨a', ha', _, hfr, f, hf, hg⟩
        · rw [hr] at hn; cases hn
        · rw [hr] at ha'; cases ha'; exact ⟨hfr, f, hf, hg⟩
      case vc8.succ.refine_2.post.success.h_2 =>
        rename_i _ _ _ _ hr _ _ h
        rcases h with ⟨_, hfr, Lr, hLr, hsub⟩ | ⟨a', ha', _⟩
        · simp only [seqC, Option.some.injEq] at hLr
          subst hLr
          rw [hfr.2.1]
          exact ⟨hfr, _, hsub _ (List.mem_singleton_self _), by simp⟩
        · rw [hr] at ha'; cases ha'
    · cases st
      case static t =>
        clear hAll hCall hExec hEval hLift
        cases t <;> mvcgen [exec, staticStatement, startWritingIntermediate] <;> simp_all [mExec, staticRes, Fr]
      case comment =>
        clear hAll hCall hExec hEval hLift
        mvcgen [exec] <;> simp_all [mExec]
      case setLocalPreference e =>
        clear hAll hCall hExec hEval hLift
        cases e <;> mvcgen [exec, write, writeBgp, evalLong] <;> simp_all +zetaDelta [Fr, mExec, G]
      case setMetric e =>
        clear hAll hCall hExec hEval hLift
        cases e <;> mvcgen [exec, write, writeBgp, evalLong] <;> simp_all +zetaDelta [Fr, mExec, G]
      case ifThen g ts fs =>
        mvcgen [exec, hEval, hAll]
        all_goals clear hAll hCall hExec hEval hLift
        all_goals try simp only [true_and]
        case vc1.pre =>
          rename_i _ _ h; obtain ⟨hfin, hfr, hs⟩ := h; subst hfin; exact ⟨hfr, (mifThen_spec hs).1⟩
        case vc2.post.success.isTrue =>
          rename_i _ _ hpre r hex _ _ hmem
          obtain ⟨hfin, _, hs⟩ := hpre; subst hfin
          obtain ⟨hfr, f, hf, hg⟩ := hmem
          exact ⟨hfr, f, (mifThen_spec hs).2.1 (r, f) hf hex, hg⟩
        case vc3.post.success.isFalse.pre =>
          rename_i _ _ hpre r hex _ _ hmem
          obtain ⟨hfin, _, hs⟩ := hpre; subst hfin
          obtain ⟨hfr, f, hf, hg⟩ := hmem
          exact ⟨hfr, ((mifThen_spec hs).2.2 (r, f) hf (by simpa using hex) (decide (G C _))
            (fun h => by simpa using hg h)).1⟩
        case vc4.post.success.isFalse.post.success.h_1 =>
          rename_i _ _ hpre r hex _ _ hmem0 _ r2 _ _ _ hmem
          obtain ⟨hfin, _, hs⟩ := hpre; subst hfin
          obtain ⟨_, f0, hf0, hg0⟩ := hmem0
          obtain ⟨hfr, f, hf, hg⟩ := hmem
          exact ⟨hfr, f, ((mifThen_spec hs).2.2 (r, f0) hf0 (by simpa using hex) (decide (G C _))
            (fun h => by simpa using hg0 h)).2 (some r2, f) hf, hg⟩
        case vc5.post.success.isFalse.post.success.h_2 =>
          rename_i _ _ hpre r hex _ _ hmem0 _ _ _ _ hmem
          obtain ⟨hfin, _, hs⟩ := hpre; subst hfin
          obtain ⟨_, f0, hf0, hg0⟩ := hmem0
          obtain ⟨hfr, f, hf, hg⟩ := hmem
          exact ⟨hfr, f, ((mifThen_spec hs).2.2 (r, f0) hf0 (by simpa using hex) (decide (G C _))
            (fun h => by simpa using hg0 h)).2 (none, f) hf, hg⟩
      case call name =>
        mvcgen [exec, hCall, lookupPolicy]
        all_goals clear hAll hCall hExec hEval hLift
        all_goals try simp only [true_and]
        case vc1.h_1 =>
          rename_i _ _ hpre hp _
          obtain ⟨hfin, hfr, hs⟩ := hpre
          rw [hfr.1] at hp
          obtain ⟨p, hp', _⟩ := mcall_spec hs
          rw [hp] at hp'; cases hp'
        case vc2.h_2.pre =>
          rename_i _ _ hpre p hp _ _
          obtain ⟨hfin, hfr, hs⟩ := hpre
          rw [hfr.1] at hp
          obtain ⟨p', hp', hsome, _⟩ := mcall_spec hs
          rw [hp] at hp'; cases hp'
          subst hfin
          simp_all +zetaDelta [Fr, G]
        case vc3.h_2.post.success =>
          rename_i _ _ hpre p hp _ _ r _ _ hmem _
          obtain ⟨hfin, hfr, hs⟩ := hpre
          rw [hfr.1] at hp
          obtain ⟨p', hp', _, hres⟩ := mcall_spec hs
          rw [hp] at hp'; cases hp'
          subst hfin
          obtain ⟨hfr2, f, hf, hg⟩ := hmem
          have hf' := hres (r, f) (by simpa +zetaDelta [G] using hf)
          refine ⟨by simp_all +zetaDelta [Fr], f, hf', fun h => by simpa +zetaDelta [G] using hg h⟩
      case traceable inner =>
        mvcgen [exec, hAll]
        all_goals clear hAll hCall hExec hEval hLift
        all_goals try simp only [true_and]
        case vc1.pre =>
          rename_i _ _ h; obtain ⟨hfin, hfr, hs⟩ := h; subst hfin; exact ⟨hfr, (mtrace_spec hs).1⟩
        case vc2.post.success.h_1 =>
          rename_i _ _ hpre _ r hr _ _ hmem
          obtain ⟨hfin, _, hs⟩ := hpre; subst hfin
          obtain ⟨hfr, f, hf, hg⟩ := hmem
          exact ⟨hfr, f, (mtrace_spec hs).2 (some r, f) hf, hg⟩
        case vc3.post.success.h_2 =>
          rename_i _ _ hpre _ hr _ _ hmem
          obtain ⟨hfin, _, hs⟩ := hpre; subst hfin
          obtain ⟨hfr, f, hf, hg⟩ := hmem
          exact ⟨hfr, f, (mtrace_spec hs).2 (none, f) hf, hg⟩
      case setCommunities e =>
        clear hAll hCall hExec hEval
        mvcgen [exec, write, writeBgp, hLift, communityContext, readCommunities, intermediate]
        all_goals simp_all +zetaDelta [Fr, mExec, G]
        case vc9.isTrue.isFalse.isFalse.post.success.isTrue =>
          have h := ‹_ ∧ CommunitySetExpr.eval _ policyFuel e = Except.ok _›
          have hok := (‹_ ∧ _ ∧ okComm K e = true›).2.2
          have := eval_okComm hok _ h.2
          refine ⟨commOk_set h.1.2.2.2.2.2.2.1 this.1 this.2, fun hs => ?_⟩
          have he := h.1.2.2.2.2.2.2.1
          have hb : (Erase _).bgp.isSome = (Erase o0).bgp.isSome := congrArg (fun x => x.bgp.isSome) he
          simp only [Erase, Option.isSome_map, hBgp] at hb
          obtain ⟨bb, hbb⟩ := Option.isSome_iff_exists.mp hb
          simp only [Route.modifyBgp, Route.communities, hbb, Option.map_some, Option.getD_some]
          exact eval_setsC hs _ h.2
        case vc11.isFalse =>
          rename_i h; simp [OutputKind.hasBgpAttributes] at h
      all_goals
        intro ctx s h
        have h2 := h.2.2
        simp [mExec] at h2
    · cases e
      case static t =>
        clear hAll hCall hExec hEval hLift
        cases t <;> mvcgen [eval] <;> simp_all [mEval, Fr]
      case conjunction es =>
        mvcgen [eval, hEval]
        invariants
        · Invariant.withEarlyReturnNewDo
            (onContinue := fun cur _ ctx s => ⌜Fr ctx0 o0 K ctx s ∧ ∃ Lr,
              seqConj (mEval ctx0.config O K C fuel) (decide (G C s)) cur.suffix = some Lr ∧
              (∀ x ∈ Lr, x ∈ (mEval ctx0.config O K C (fuel + 1) fin (.conjunction es)).getD [])⌝)
            (onReturn := fun r _ ctx s => ⌜Fr ctx0 o0 K ctx s ∧ ∃ f, (r, f) ∈ (mEval ctx0.config O K C (fuel + 1) fin (.conjunction es)).getD [] ∧ (f = true → G C s)⌝)
            (onExcept := ExceptConds.true)
        all_goals clear hAll hCall hExec hEval hLift
        all_goals try simp only [true_and]
        case vc1.step.pre =>
          rename_i _ _ _ _ _ _ _ _ _ _ hinv
          rcases hinv with ⟨_, hfr, Lr, hLr, _⟩ | ⟨_, _, hnil, _⟩
          · obtain ⟨R, hR, _⟩ := seqConj_cons hLr
            exact ⟨hfr, by rw [hR]; rfl⟩
          · cases hnil
        case vc2.step.post.success.isTrue =>
          rename_i _ _ _ _ _ _ _ _ _ _ hinv r hst _ _ hmem
          rcases hinv with ⟨_, _, Lr, hLr, hsub⟩ | ⟨_, _, hnil, _⟩
          · obtain ⟨R, hR, hexit, _⟩ := seqConj_cons hLr
            obtain ⟨hfr, f, hf, hg⟩ := hmem
            rw [hR] at hf
            exact Or.inr ⟨r, rfl, hfr, f, hsub _ (hexit (r, f) hf hst), hg⟩
          · cases hnil
        case vc3.step.post.success.isFalse.isTrue =>
          rename_i _ _ _ _ _ _ _ _ _ _ hinv r hne hv _ _ hmem
          rcases hinv with ⟨_, _, Lr, hLr, hsub⟩ | ⟨_, _, hnil, _⟩
          · obtain ⟨R, hR, _, hr, _⟩ := seqConj_cons hLr
            obtain ⟨hfr, f, hf, hg⟩ := hmem
            rw [hR] at hf
            exact Or.inr ⟨_, rfl, hfr, f, hsub _ (hr (r, f) hf (by simpa using hne) (by simpa using hv)), hg⟩
          · cases hnil
        case vc4.step.post.success.isFalse.isFalse =>
          rename_i _ _ _ _ _ _ _ _ _ _ hinv r hne hv _ _ hmem
          rcases hinv with ⟨_, _, Lr, hLr, hsub⟩ | ⟨_, _, hnil, _⟩
          · obtain ⟨R, hR, _, _, hcont⟩ := seqConj_cons hLr
            obtain ⟨hfr, f, hf, hg⟩ := hmem
            rw [hR] at hf
            obtain ⟨Lr', hLr', hsub'⟩ := hcont (r, f) hf (by simpa using hne) (by simpa using hv) (decide (G C _))
              (fun hf => by simpa using hg hf)
            exact Or.inl ⟨hfr, Lr', hLr', fun x hx => hsub _ (hsub' x hx)⟩
          · cases hnil
        case vc6.pre =>
          rename_i _ _ hpre
          obtain ⟨hfin, hfr, hs⟩ := hpre
          obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hs
          refine Or.inl ⟨hfr, L, ?_, by simp [hL]⟩
          rw [← hfin]; simpa [mEval] using hL
        case vc7.post.success.h_1 =>
          rename_i _ _ _ _ a hr _ _ h
          rcases h with ⟨hn, _⟩ | ⟨a', ha', _, hfr, f, hf, hg⟩
          · rw [hr] at hn; cases hn
          · rw [hr] at ha'; cases ha'; exact ⟨hfr, f, hf, hg⟩
        case vc8.post.success.h_2 =>
          rename_i _ _ _ _ hr _ _ h
          rcases h with ⟨_, hfr, Lr, hLr, hsub⟩ | ⟨a', ha', _⟩
          · simp only [seqConj, Option.some.injEq] at hLr
            subst hLr
            exact ⟨hfr, _, hsub _ (List.mem_singleton_self _), by simp⟩
          · rw [hr] at ha'; cases ha'
      case disjunction es =>
        mvcgen [eval, hEval]
        invariants
        · Invariant.withEarlyReturnNewDo
            (onContinue := fun cur _ ctx s => ⌜Fr ctx0 o0 K ctx s ∧ ∃ Lr,
              seqDisj (mEval ctx0.config O K C fuel) (decide (G C s)) cur.suffix = some Lr ∧
              (∀ x ∈ Lr, x ∈ (mEval ctx0.config O K C (fuel + 1) fin (.disjunction es)).getD [])⌝)
            (onReturn := fun r _ ctx s => ⌜Fr ctx0 o0 K ctx s ∧ ∃ f, (r, f) ∈ (mEval ctx0.config O K C (fuel + 1) fin (.disjunction es)).getD [] ∧ (f = true → G C s)⌝)
            (onExcept := ExceptConds.true)
        all_goals clear hAll hCall hExec hEval hLift
        all_goals try simp only [true_and]
        case vc1.step.pre =>
          rename_i _ _ _ _ _ _ _ _ _ _ hinv
          rcases hinv with ⟨_, hfr, Lr, hLr, _⟩ | ⟨_, _, hnil, _⟩
          · obtain ⟨R, hR, _⟩ := seqDisj_cons hLr
            exact ⟨hfr, by rw [hR]; rfl⟩
          · cases hnil
        case vc2.step.post.success.isTrue =>
          rename_i _ _ _ _ _ _ _ _ _ _ hinv r hst _ _ hmem
          rcases hinv with ⟨_, _, Lr, hLr, hsub⟩ | ⟨_, _, hnil, _⟩
          · obtain ⟨R, hR, hexit, _⟩ := seqDisj_cons hLr
            obtain ⟨hfr, f, hf, hg⟩ := hmem
            rw [hR] at hf
            exact Or.inr ⟨r, rfl, hfr, f, hsub _ (hexit (r, f) hf hst), hg⟩
          · cases hnil
        case vc3.step.post.success.isFalse.isTrue =>
          rename_i _ _ _ _ _ _ _ _ _ _ hinv r hne hv _ _ hmem
          rcases hinv with ⟨_, _, Lr, hLr, hsub⟩ | ⟨_, _, hnil, _⟩
          · obtain ⟨R, hR, _, hr, _⟩ := seqDisj_cons hLr
            obtain ⟨hfr, f, hf, hg⟩ := hmem
            rw [hR] at hf
            exact Or.inr ⟨_, rfl, hfr, f, hsub _ (hr (r, f) hf (by simpa using hne) (by simpa using hv)), hg⟩
          · cases hnil
        case vc4.step.post.success.isFalse.isFalse =>
          rename_i _ _ _ _ _ _ _ _ _ _ hinv r hne hv _ _ hmem
          rcases hinv with ⟨_, _, Lr, hLr, hsub⟩ | ⟨_, _, hnil, _⟩
          · obtain ⟨R, hR, _, _, hcont⟩ := seqDisj_cons hLr
            obtain ⟨hfr, f, hf, hg⟩ := hmem
            rw [hR] at hf
            obtain ⟨Lr', hLr', hsub'⟩ := hcont (r, f) hf (by simpa using hne) (by simpa using hv) (decide (G C _))
              (fun hf => by simpa using hg hf)
            exact Or.inl ⟨hfr, Lr', hLr', fun x hx => hsub _ (hsub' x hx)⟩
          · cases hnil
        case vc6.pre =>
          rename_i _ _ hpre
          obtain ⟨hfin, hfr, hs⟩ := hpre
          obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hs
          refine Or.inl ⟨hfr, L, ?_, by simp [hL]⟩
          rw [← hfin]; simpa [mEval] using hL
        case vc7.post.success.h_1 =>
          rename_i _ _ _ _ a hr _ _ h
          rcases h with ⟨hn, _⟩ | ⟨a', ha', _, hfr, f, hf, hg⟩
          · rw [hr] at hn; cases hn
          · rw [hr] at ha'; cases ha'; exact ⟨hfr, f, hf, hg⟩
        case vc8.post.success.h_2 =>
          rename_i _ _ _ _ hr _ _ h
          rcases h with ⟨_, hfr, Lr, hLr, hsub⟩ | ⟨a', ha', _⟩
          · simp only [seqDisj, Option.some.injEq] at hLr
            subst hLr
            exact ⟨hfr, _, hsub _ (List.mem_singleton_self _), by simp⟩
          · rw [hr] at ha'; cases ha'
      case call name =>
        mvcgen [eval, hCall, lookupPolicy]
        all_goals clear hAll hCall hExec hEval hLift
        all_goals try simp only [true_and]
        case vc1.h_1 =>
          rename_i _ _ hpre hp _
          obtain ⟨hfin, hfr, hs⟩ := hpre
          rw [hfr.1] at hp
          obtain ⟨p, hp', _⟩ := mcallE_spec hs
          rw [hp] at hp'; cases hp'
        case vc2.h_2.pre =>
          rename_i _ _ hpre p hp _
          obtain ⟨hfin, hfr, hs⟩ := hpre
          rw [hfr.1] at hp
          obtain ⟨p', hp', hsome, _⟩ := mcallE_spec hs
          rw [hp] at hp'; cases hp'
          subst hfin
          simp_all +zetaDelta [Fr, G]
        case vc3.h_2.post.success =>
          rename_i _ _ hpre p hp _ r _ _ hmem _
          obtain ⟨hfin, hfr, hs⟩ := hpre
          rw [hfr.1] at hp
          obtain ⟨p', hp', _, hres⟩ := mcallE_spec hs
          rw [hp] at hp'; cases hp'
          subst hfin
          obtain ⟨hfr2, f, hf, hg⟩ := hmem
          have hf' := hres (r, f) (by simpa +zetaDelta [G] using hf)
          refine ⟨by simp_all +zetaDelta [Fr], f, hf', fun h => by simpa +zetaDelta [G] using hg h⟩
      case not e =>
        mvcgen [eval, hEval]
        all_goals clear hAll hCall hExec hEval hLift
        all_goals try simp only [true_and]
        case vc1.pre =>
          rename_i _ _ h; obtain ⟨hfin, hfr, hs⟩ := h; subst hfin; exact ⟨hfr, (mnot_spec hs).1⟩
        case vc2.post.success =>
          rename_i _ _ hpre r _ _ hmem
          obtain ⟨hfin, _, hs⟩ := hpre; subst hfin
          obtain ⟨hfr, f, hf, hg⟩ := hmem
          exact ⟨hfr, f, (mnot_spec hs).2 (r, f) hf, hg⟩
      case legacyMatchAsPath n =>
        mvcgen [eval, hLift]
        all_goals clear hAll hCall hExec hEval hLift
        all_goals simp_all +zetaDelta [Fr, mEval]
        all_goals cases hq : O.asPath n
        all_goals try simp [atomRes]
        all_goals rename_i b
        all_goals obtain ⟨l, hl, hpl⟩ := hO.1 n b hq
        all_goals simp_all
      case matchCommunities se me =>
        cases se <;> cases me <;> (try (intro ctx s h; have h2 := h.2.2; simp [mEval] at h2; done))
        mvcgen [eval, hLift, communityContext, readCommunities, intermediate]
        all_goals clear hAll hCall hExec hEval hLift
        all_goals simp_all +zetaDelta [Fr, mEval]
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
        · intro ctx s h; have h2 := h.2.2; simp [mEval] at h2
        mvcgen [eval]
        all_goals clear hAll hCall hExec hEval hLift
        all_goals simp_all +zetaDelta [Fr, mEval]
        all_goals rename_i n _ _ _ _ _ hf
        all_goals cases hq : O.pfx n
        all_goals try (simp [atomRes]; done)
        all_goals try (rename_i b; obtain ⟨l, hl, hpl⟩ := hO.2.2 n b hq; simp_all [atomRes]; done)
      all_goals
        intro ctx s h
        have h2 := h.2.2
        simp [mEval] at h2


/-- **A policy whose accepting results all have the flag set writes the community `C`.** -/
theorem process_must {ctx : Context} {pol : RoutingPolicy} {out : Route} {o : Outcome} {O : Oracle}
    {K : List Community} {C : Community} {L : FL}
    (hA : mCall ctx.config O K C policyFuel (out.communities.contains C) pol = some L)
    (hall : L.all (fun x => !x.1.value || x.2) = true) (hO : OracleOk O ctx)
    (hU : ctx.useOutputAttributes = false) (hB : ctx.outputKind = .bgp)
    (hC : ctx.original.communities = out.communities) (hBgp : out.bgp.isSome = true)
    (h : process ctx pol out = .ok o) (hacc : o.accepted = true) :
    o.output.communities.contains C = true := by
  simp only [process, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i res hres
    cases h
    have := triple_result ((msound ctx out K O C hO hU hB hC hBgp policyFuel).2.1 (out.communities.contains C) pol)
      (P := fun ctx' s => out.communities.contains C = decide (G C s) ∧ Fr ctx out K ctx' s ∧
        (mCall ctx.config O K C policyFuel (out.communities.contains C) pol).isSome = true)
      ⟨by simp [G], ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun c h => h, fun c h => Or.inl h⟩, by rw [hA]; rfl⟩ hres
    obtain ⟨_, f, hf, hg⟩ := this
    rw [hA] at hf
    simp only [Option.getD_some] at hf
    have := List.all_eq_true.mp hall _ hf
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hacc
    simp only [hacc.1, Bool.not_true, Bool.false_or] at this
    exact hg this

end FatTree.Paths.K4.Must
