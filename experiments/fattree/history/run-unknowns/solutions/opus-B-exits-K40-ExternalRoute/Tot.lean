import experiments.fattree.runs.trial.Sound2

/-!
# Policies that never fail

When everything about the route is known, `absExec` decides every policy of the fragment
(`totCall`, a check on the policy). With `sound2`, such a policy never fails, whatever the route
(`process_ok_tot`). The library's `Policy.callOk` does not accept community lists with several
lines (`CommunitySetMatchExpr.acl`), which the fabric's `BLOCK-*` lists are.
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Policy

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem process_ok2 {E : AEnv} {ctx : Context} {pol : RoutingPolicy} {acc : Bool}
    {A : List Community} (hc : CtxOk E ctx) (habs : absProcess E pol = some (acc, A)) (o : Route) :
    ∃ res, Policy.process ctx pol o = .ok res := by
  unfold absProcess at habs
  split at habs
  · rename_i r A0 h0
    obtain ⟨s', h1, h2⟩ := (sound2 E ctx hc policyFuel).2.2.1 pol [] { output := o } r A0
      ⟨rfl, rfl, rfl, rfl⟩ h0
    unfold Policy.process
    simp only [runP] at h1
    rw [h1]
    exact ⟨_, rfl⟩
  · cases habs

def totCSM (c : Configuration) : Nat → CommunitySetMatchExpr → Bool
  | 0, _ => false
  | f + 1, .hasCommunity (.is _) => match f with
    | 0 => false
    | _ + 1 => true
  | f + 1, .reference name => match c.communitySetMatchExprs.find? name with
    | some e => totCSM c f e
    | none => false
  | f + 1, .acl lines => lines.toList.attach.all fun ⟨(_, e), _⟩ => totCSM c f e
  | _ + 1, _ => false

def totStatic : StaticStatementType → Bool
  | .exitAccept | .exitReject | .returnFalse | .returnTrue | .returnLocalDefaultAction => true
  | _ => false

mutual

def totExec (c : Configuration) : Nat → Statement → Bool
  | 0, _ => false
  | _ + 1, .static t => totStatic t
  | f + 1, .ifThen g ts fs => totEval c f g && totExecAll c f ts && totExecAll c f fs
  | f + 1, .traceable inner => totExecAll c f inner
  | _ + 1, .setCommunities e => match e with
    | .union es => match es.toList with
      | [.input, .literal _] => true
      | _ => false
    | _ => false
  | _ + 1, .setLocalPreference e => match e with
    | .literal _ => true
    | _ => false
  | _ + 1, .setMetric e => match e with
    | .literal _ => true
    | _ => false
  | _ + 1, .comment => true
  | _ + 1, _ => false

def totExecAll (c : Configuration) : Nat → Array Statement → Bool
  | 0, _ => false
  | f + 1, sts => sts.toList.all (totExec c f)

def totCall (c : Configuration) : Nat → RoutingPolicy → Bool
  | 0, _ => false
  | f + 1, p => p.statements.toList.all (totExec c f)

def totEval (c : Configuration) : Nat → BooleanExpr → Bool
  | 0, _ => false
  | _ + 1, .static .true => true
  | _ + 1, .static .false => true
  | f + 1, .call name => match c.routingPolicies.find? name with
    | some p => totCall c f p
    | none => false
  | f + 1, .conjunction es => es.toList.all (totEval c f)
  | f + 1, .not e => totEval c f e
  | _ + 1, .matchPrefixSet ps => match ps with
    | .explicit _ => true
    | .named name => (c.routeFilterLists.find? name).isSome
  | _ + 1, .matchCommunities se me => match se with
    | .input => totCSM c policyFuel me
    | _ => false
  | _ + 1, _ => false

end

/-- Everything about the route is known. -/
structure Total (E : AEnv) (c : Configuration) : Prop where
  cfg : E.cfg = c
  kn : ∀ c', (E.kn c').isSome = true
  pfxE : ∀ sp, (E.pfx (.explicit sp)).isSome = true
  pfxN : ∀ name, (c.routeFilterLists.find? name).isSome = true → (E.pfx (.named name)).isSome = true

theorem absAcl_tot (g : CommunitySetMatchExpr → Option Bool) :
    ∀ (lines : List (LineAction × CommunitySetMatchExpr)), (∀ x ∈ lines, (g x.2).isSome = true) →
      ∃ b, absAcl g lines = some b := by
  intro lines
  induction lines with
  | nil => intro _; exact ⟨false, rfl⟩
  | cons x rest ih =>
    intro h
    obtain ⟨a, e⟩ := x
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h (a, e) (List.mem_cons_self))
    simp only [absAcl, hb]
    cases b
    · exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    · exact ⟨_, rfl⟩

theorem totCSM_sound {E : AEnv} {c : Configuration} (hE : Total E c) :
    ∀ f me, totCSM c f me = true → ∃ b, absCSM E f me = some b := by
  intro f
  induction f with
  | zero => intro me h; simp [totCSM] at h
  | succ f ih =>
    intro me h
    cases me with
    | hasCommunity m =>
      cases m with
      | is c' =>
        cases f with
        | zero => simp [totCSM] at h
        | succ g => exact Option.isSome_iff_exists.mp (hE.kn c')
      | _ => simp [totCSM] at h
    | reference name =>
      simp only [totCSM] at h
      simp only [absCSM, hE.cfg]
      split at h
      · rename_i e he; simp only [he]; exact ih e h
      · cases h
    | acl lines =>
      simp only [totCSM, List.all_eq_true] at h
      simp only [absCSM]
      exact absAcl_tot _ _ fun x hx => by
        obtain ⟨b, hb⟩ := ih x.2 (h ⟨x, hx⟩ (List.mem_attach _ _))
        simp [hb]
    | _ => simp [totCSM] at h

theorem seqStmts_tot (g : Statement → List Community → AR) :
    ∀ (L : List Statement) A, (∀ st ∈ L, ∀ A, ∃ r A', g st A = some (r, A')) →
      ∃ res A', seqStmts g L A = some (res, A') := by
  intro L
  induction L with
  | nil => intro A _; exact ⟨none, A, rfl⟩
  | cons st rest ih =>
    intro A h
    obtain ⟨r, A1, h1⟩ := h st List.mem_cons_self A
    simp only [seqStmts, h1]
    split
    · exact ⟨_, _, rfl⟩
    · exact ih A1 fun s hs A => h s (List.mem_cons_of_mem _ hs) A

theorem callStmts_tot (g : Statement → List Community → AR) :
    ∀ (L : List Statement) A, (∀ st ∈ L, ∀ A, ∃ r A', g st A = some (r, A')) →
      ∃ res A', callStmts g L A = some (res, A') := by
  intro L
  induction L with
  | nil => intro A _; exact ⟨_, A, rfl⟩
  | cons st rest ih =>
    intro A h
    obtain ⟨r, A1, h1⟩ := h st List.mem_cons_self A
    simp only [callStmts, h1]
    split
    · exact ⟨_, _, rfl⟩
    · split
      · exact ⟨_, _, rfl⟩
      · exact ih A1 fun s hs A => h s (List.mem_cons_of_mem _ hs) A

theorem conjLoop_tot (g : BooleanExpr → List Community → AR) :
    ∀ (L : List BooleanExpr) A, (∀ e ∈ L, ∀ A, ∃ r A', g e A = some (r, A')) →
      ∃ res A', conjLoop g L A = some (res, A') := by
  intro L
  induction L with
  | nil => intro A _; exact ⟨_, A, rfl⟩
  | cons e rest ih =>
    intro A h
    obtain ⟨r, A1, h1⟩ := h e List.mem_cons_self A
    simp only [conjLoop, h1]
    split
    · exact ⟨_, _, rfl⟩
    · split
      · exact ⟨_, _, rfl⟩
      · exact ih A1 fun s hs A => h s (List.mem_cons_of_mem _ hs) A

theorem finishAll_tot {x : Option (Option Result × List Community)} (h : ∃ res A', x = some (res, A')) :
    ∃ r A', finishAll x = some (r, A') := by
  obtain ⟨res, A', rfl⟩ := h
  cases res <;> exact ⟨_, _, rfl⟩

theorem tot_sound {E : AEnv} {c : Configuration} (hE : Total E c) : ∀ f,
    (∀ st A, totExec c f st = true → ∃ r A', absExec E f st A = some (r, A')) ∧
    (∀ sts A, totExecAll c f sts = true → ∃ r A', absExecAll E f sts A = some (r, A')) ∧
    (∀ p A, totCall c f p = true → ∃ r A', absCall E f p A = some (r, A')) ∧
    (∀ e A, totEval c f e = true → ∃ r A', absEval E f e A = some (r, A')) := by
  intro f
  induction f with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ h <;> simp [totExec, totExecAll, totCall, totEval] at h
  | succ f ih =>
    obtain ⟨ihS, ihA, ihC, ihE⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro st A h
      cases st with
      | static t =>
        cases t <;> simp [totExec, totStatic] at h <;> exact ⟨_, _, rfl⟩
      | ifThen g ts fs =>
        simp only [totExec, Bool.and_eq_true] at h
        obtain ⟨⟨hg, hts⟩, hfs⟩ := h
        obtain ⟨gr, A1, h1⟩ := ihE g A hg
        simp only [absExec, h1]
        split
        · exact ⟨_, _, rfl⟩
        · split
          · exact finishAll_tot (ihA ts A1 hts)
          · exact finishAll_tot (ihA fs A1 hfs)
      | traceable inner =>
        simp only [totExec] at h
        simp only [absExec]
        exact finishAll_tot (ihA inner A h)
      | setCommunities e =>
        simp only [totExec] at h
        simp only [absExec]
        split at h
        · split at h
          · rename_i es L hes; simp only [hes]; exact ⟨_, _, rfl⟩
          · cases h
        · cases h
      | setLocalPreference e =>
        cases e <;> simp [totExec] at h; exact ⟨_, _, rfl⟩
      | setMetric e =>
        cases e <;> simp [totExec] at h; exact ⟨_, _, rfl⟩
      | comment => exact ⟨_, _, rfl⟩
      | _ => simp [totExec] at h
    · intro sts A h
      simp only [totExecAll, List.all_eq_true] at h
      simp only [absExecAll]
      exact seqStmts_tot _ _ A fun st hst A => ihS st A (h st hst)
    · intro p A h
      simp only [totCall, List.all_eq_true] at h
      simp only [absCall]
      exact callStmts_tot _ _ A fun st hst A => ihS st A (h st hst)
    · intro e A h
      cases e with
      | static t => cases t <;> simp [totEval] at h <;> exact ⟨_, _, rfl⟩
      | call name =>
        simp only [totEval] at h
        simp only [absEval, hE.cfg]
        split at h
        · rename_i p hp
          simp only [hp]
          obtain ⟨r, A', h1⟩ := ihC p A h
          simp only [h1]; exact ⟨_, _, rfl⟩
        · cases h
      | conjunction es =>
        simp only [totEval, List.all_eq_true] at h
        simp only [absEval]
        exact conjLoop_tot _ _ A fun e he A => ihE e A (h e he)
      | not e =>
        simp only [totEval] at h
        obtain ⟨r, A', h1⟩ := ihE e A h
        simp only [absEval, h1]; exact ⟨_, _, rfl⟩
      | matchPrefixSet ps =>
        simp only [absEval]
        cases ps with
        | explicit sp =>
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hE.pfxE sp)
          simp only [hb]; exact ⟨_, _, rfl⟩
        | named name =>
          simp only [totEval] at h
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hE.pfxN name h)
          simp only [hb]; exact ⟨_, _, rfl⟩
      | matchCommunities se me =>
        cases se <;> simp only [totEval, reduceCtorEq] at h
        obtain ⟨b, hb⟩ := totCSM_sound hE policyFuel me h
        simp only [absEval, hb]; exact ⟨_, _, rfl⟩
      | _ => simp [totEval] at h

/-- Everything about the original route of a context. -/
def envOf (ctx : Context) : AEnv where
  cfg := ctx.config
  kn c := some (ctx.original.communities.contains c)
  pfx
    | .explicit sp => some (sp.containsPrefix ctx.original.network)
    | .named name => (ctx.config.routeFilterLists.find? name).map (·.permits ctx.original.network)

theorem envOf_ok {ctx : Context} (huse : ctx.useOutputAttributes = false)
    (hkind : ctx.outputKind = .bgp) : CtxOk (envOf ctx) ctx := by
  refine ⟨rfl, huse, hkind, fun c b h => ?_, fun sp b h => ?_, fun name b h => ?_⟩
  · simp only [envOf, Option.some.injEq] at h; exact h
  · simp only [envOf, Option.some.injEq] at h; exact h
  · simp only [envOf, Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    exact ⟨l, hl, rfl⟩

theorem envOf_total (ctx : Context) : Total (envOf ctx) ctx.config := by
  refine ⟨rfl, fun _ => rfl, fun _ => rfl, fun name h => ?_⟩
  simp only [envOf]
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h
  simp [hl]

/-- **A policy of the fragment never fails.** -/
theorem process_ok_tot {ctx : Context} {pol : RoutingPolicy} (huse : ctx.useOutputAttributes = false)
    (hkind : ctx.outputKind = .bgp) (htot : totCall ctx.config policyFuel pol = true) (o : Route) :
    ∃ res, Policy.process ctx pol o = .ok res := by
  obtain ⟨r, A, h⟩ := (tot_sound (envOf_total ctx) policyFuel).2.2.1 pol [] htot
  have habs : absProcess (envOf ctx) pol = some (r.value, A) := by
    unfold absProcess; rw [h]
  exact process_ok2 (envOf_ok huse hkind) habs o

end FatTree.Exits.K40.Sol
