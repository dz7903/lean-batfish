import experiments.fattree.runs.trial.SymSound
import LeanBatfishLib

/-! # Soundness of the symbolic evaluator: loops -/
namespace FatTreeProof
open LeanBatfish LeanBatfish.Policy Std.Do
abbrev Context := LeanBatfish.Policy.Context
abbrev State := LeanBatfish.Policy.State

set_option linter.deprecated.syntax false

structure Runs (K : Know) (ctx : Context) : Prop where
  config : ctx.config = K.config
  useOut : ctx.useOutputAttributes = false
  kind : ctx.outputKind = .bgp
  comms : KnowsComms K ctx.original.communities
  pfx : ∀ n ∈ K.noPfx, ∀ l, K.config.routeFilterLists.find? n = some l → l.permits ctx.original.network = false

def Clean (s : State) : Bool :=
  !s.defaultAction && !s.localDefaultAction && !s.readFromIntermediate && !s.writeToIntermediate &&
    s.suppressed.isNone

structure Ghost where
  val : Route
  orig : Route
  ok : Bool

def Matches {β : Type} (sym : Option (β × List W)) (orig o0 : Route) (r : β) (s : State) : Prop :=
  ∀ r' ws, sym = some (r', ws) → r = r' ∧ Clean s = true ∧ s.output = applyWs orig ws o0

abbrev Pre (K : Know) (g : Ghost) (ctx : Context) (s : State) : Prop :=
  Runs K ctx ∧ g.orig = ctx.original ∧ (g.ok = true → Clean s = true ∧ s.output = g.val)

abbrev Post {β : Type} (K : Know) (sym : Option (β × List W)) (g : Ghost) (r : β) (ctx : Context) (s : State) : Prop :=
  Runs K ctx ∧ g.orig = ctx.original ∧ (g.ok = true → Matches sym g.orig g.val r s)

theorem all_sound (K : Know) (fuel : Nat)
    (hExec : ∀ st (g : Ghost), ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ exec fuel st
      ⦃⇓? r ctx s => ⌜Post K (symExec K fuel st) g r ctx s⌝⦄)
    (stmts : Array Statement) (g : Ghost) :
    ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ execAll (fuel + 1) stmts
      ⦃⇓? r ctx s => ⌜Post K (symAll K (fuel + 1) stmts) g r ctx s⌝⦄ := by
  obtain ⟨o0, orig, ok⟩ := g
  mvcgen [execAll, hExec]
  invariants
  · ⇓? ⟨cur, b⟩ ctx s => ⌜Runs K ctx ∧ orig = ctx.original ∧
      (ok = true → match symPre (symExec K fuel) allStop cur.prefix with
      | some (none, ws) => b.1 = none ∧ Clean s = true ∧ s.output = applyWs orig ws o0
      | some (some r, ws) => cur.suffix = [] ∧ b.1 = some r ∧ Clean s = true ∧ s.output = applyWs orig ws o0
      | none => True)⌝
  case vc1.g => rename_i ctx s _; exact ⟨s.output, orig, Clean s⟩
  case vc2.step.pre =>
    rename_i h; exact ⟨h.1, h.2.1, fun hc => ⟨hc, rfl⟩⟩
  case vc3.step.post.success.isTrue =>
    rename_i hl _ _ _ hinv r hstop _ _ hm
    refine ⟨hm.1, hm.2.1.trans rfl, fun hok => ?_⟩
    have hm := hm.2.2
    have hinv := hinv.2.2 hok
    rw [hl, ← List.singleton_append, ← List.append_assoc, symPre, List.foldl_append, ← symPre,
      symPre_append]
    split at hinv
    · rename_i ws hpre
      obtain ⟨_, hc, hout⟩ := hinv
      rw [hpre]
      simp only [preStep]
      cases hs : symExec K fuel _ with
      | none => simp [foldl_preStep_none]
      | some p =>
        obtain ⟨r', ws'⟩ := p
        obtain ⟨rfl, hc', hout'⟩ := hm hc r' ws' hs
        have : allStop r = some (some r) := by simp [allStop, hstop]
        simp only [this, foldl_preStep_some]
        refine ⟨trivial, by simp, hc', ?_⟩
        rw [hout', hout, applyWs_append]
    · exact absurd hinv.1 (by simp)
    · rename_i hpre; rw [hpre]; simp [preStep, foldl_preStep_none]
  case vc4.step.post.success.isFalse =>
    rename_i hinv r hstop _ _ hm
    refine ⟨hm.1, hm.2.1.trans rfl, fun hok => ?_⟩
    have hm := hm.2.2
    have hinv := hinv.2.2 hok
    rw [symPre_append]
    split at hinv
    · rename_i ws hpre
      obtain ⟨_, hc, hout⟩ := hinv
      rw [hpre]
      simp only [preStep]
      cases hs : symExec K fuel _ with
      | none => simp
      | some p =>
        obtain ⟨r', ws'⟩ := p
        obtain ⟨rfl, hc', hout'⟩ := hm hc r' ws' hs
        have : allStop r = none := by simp [allStop] at hstop ⊢; exact hstop
        simp only [this]
        refine ⟨trivial, hc', ?_⟩
        rw [hout', hout, applyWs_append]
    · exact absurd hinv.1 (by simp)
    · rename_i hpre; rw [hpre]; simp [preStep]
  case vc6.pre =>
    rename_i h
    exact ⟨h.1, h.2.1, fun hok => by simp [symPre, applyWs, h.2.2 hok]⟩
  case vc7.post.success.h_1 =>
    rename_i r a hb _ _ hinv
    refine ⟨hinv.1, hinv.2.1, fun hok r' ws hsym => ?_⟩
    have hinv := hinv.2.2 hok
    simp only [symAll, symLoop_symPre] at hsym
    split at hinv
    · rename_i ws0 hpre; rw [hpre] at hsym; simp at hsym; rw [hb] at hinv; simp at hinv
    · rename_i r0 ws0 hpre; rw [hpre] at hsym; simp at hsym
      obtain ⟨rfl, rfl⟩ := hsym
      obtain ⟨_, h1, hc, hout⟩ := hinv
      rw [hb] at h1; simp at h1; exact ⟨h1, hc, hout⟩
    · rename_i hpre; rw [hpre] at hsym; simp at hsym
  case vc8.post.success.h_2 =>
    rename_i r hb _ _ hinv
    refine ⟨hinv.1, hinv.2.1, fun hok r' ws hsym => ?_⟩
    have hinv := hinv.2.2 hok
    simp only [symAll, symLoop_symPre] at hsym
    split at hinv
    · rename_i ws0 hpre; rw [hpre] at hsym; simp at hsym
      obtain ⟨rfl, rfl⟩ := hsym
      exact ⟨rfl, hinv.2⟩
    · rename_i r0 ws0 hpre; rw [hpre] at hsym; simp at hsym
      obtain ⟨rfl, rfl⟩ := hsym
      obtain ⟨_, h1, _⟩ := hinv
      rw [hb] at h1; simp at h1
    · rename_i hpre; rw [hpre] at hsym; simp at hsym


theorem call_sound (K : Know) (fuel : Nat)
    (hExec : ∀ st (g : Ghost), ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ exec fuel st
      ⦃⇓? r ctx s => ⌜Post K (symExec K fuel st) g r ctx s⌝⦄)
    (p : RoutingPolicy) (g : Ghost) :
    ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ callPolicy (fuel + 1) p
      ⦃⇓? r ctx s => ⌜Post K (symCall K (fuel + 1) p) g r ctx s⌝⦄ := by
  obtain ⟨o0, orig, ok⟩ := g
  mvcgen [callPolicy, hExec]
  invariants
  · ⇓? ⟨cur, b⟩ ctx s => ⌜Runs K ctx ∧ orig = ctx.original ∧
      (ok = true → match symPre (symExec K fuel) callStop cur.prefix with
      | some (none, ws) => b.1 = none ∧ Clean s = true ∧ s.output = applyWs orig ws o0
      | some (some r, ws) => cur.suffix = [] ∧ b.1 = some r ∧ Clean s = true ∧ s.output = applyWs orig ws o0
      | none => True)⌝
  case vc1.g => rename_i ctx s _; exact ⟨s.output, orig, Clean s⟩
  case vc2.step.pre =>
    rename_i h; exact ⟨h.1, h.2.1, fun hc => ⟨hc, rfl⟩⟩
  case vc3.step.post.success.isTrue =>
    rename_i hl _ _ _ hinv r hstop _ _ hm
    have hcs : callStop r = some r := by simp [callStop, hstop]
    refine ⟨hm.1, hm.2.1.trans rfl, fun hok => ?_⟩
    have hm := hm.2.2
    have hinv := hinv.2.2 hok
    rw [hl, ← List.singleton_append, ← List.append_assoc, symPre, List.foldl_append, ← symPre,
      symPre_append]
    split at hinv
    · rename_i ws hpre
      obtain ⟨_, hc, hout⟩ := hinv
      rw [hpre]
      simp only [preStep]
      cases hs : symExec K fuel _ with
      | none => simp [foldl_preStep_none]
      | some p =>
        obtain ⟨r', ws'⟩ := p
        obtain ⟨rfl, hc', hout'⟩ := hm hc r' ws' hs
        simp only [hcs, foldl_preStep_some]
        refine ⟨trivial, by simp, hc', ?_⟩
        rw [hout', hout, applyWs_append]
    · exact absurd hinv.1 (by simp)
    · rename_i hpre; rw [hpre]; simp [preStep, foldl_preStep_none]
  case vc4.step.post.success.isFalse.isTrue =>
    rename_i hl _ _ _ hinv r hstop hret _ _ hm
    have hcs : callStop r = some { r with ret := false } := by simp [callStop, hstop, hret]
    refine ⟨hm.1, hm.2.1.trans rfl, fun hok => ?_⟩
    have hm := hm.2.2
    have hinv := hinv.2.2 hok
    rw [hl, ← List.singleton_append, ← List.append_assoc, symPre, List.foldl_append, ← symPre,
      symPre_append]
    split at hinv
    · rename_i ws hpre
      obtain ⟨_, hc, hout⟩ := hinv
      rw [hpre]
      simp only [preStep]
      cases hs : symExec K fuel _ with
      | none => simp [foldl_preStep_none]
      | some p =>
        obtain ⟨r', ws'⟩ := p
        obtain ⟨rfl, hc', hout'⟩ := hm hc r' ws' hs
        simp only [hcs, foldl_preStep_some]
        refine ⟨trivial, by simp, hc', ?_⟩
        rw [hout', hout, applyWs_append]
    · exact absurd hinv.1 (by simp)
    · rename_i hpre; rw [hpre]; simp [preStep, foldl_preStep_none]
  case vc5.step.post.success.isFalse.isFalse =>
    rename_i hinv r hstop hret _ _ hm
    have hcs : callStop r = none := by simp [callStop, hstop, hret]
    refine ⟨hm.1, hm.2.1.trans rfl, fun hok => ?_⟩
    have hm := hm.2.2
    have hinv := hinv.2.2 hok
    rw [symPre_append]
    split at hinv
    · rename_i ws hpre
      obtain ⟨_, hc, hout⟩ := hinv
      rw [hpre]
      simp only [preStep]
      cases hs : symExec K fuel _ with
      | none => simp
      | some p =>
        obtain ⟨r', ws'⟩ := p
        obtain ⟨rfl, hc', hout'⟩ := hm hc r' ws' hs
        simp only [hcs]
        refine ⟨trivial, hc', ?_⟩
        rw [hout', hout, applyWs_append]
    · exact absurd hinv.1 (by simp)
    · rename_i hpre; rw [hpre]; simp [preStep]
  case vc7.pre =>
    rename_i h
    exact ⟨h.1, h.2.1, fun hok => by simp [symPre, applyWs, h.2.2 hok]⟩
  case vc8.post.success.h_1 =>
    rename_i r a hb _ _ hinv
    refine ⟨hinv.1, hinv.2.1, fun hok r' ws hsym => ?_⟩
    have hinv := hinv.2.2 hok
    simp only [symCall, symLoop_symPre] at hsym
    split at hinv
    · rename_i ws0 hpre; rw [hpre] at hsym; simp at hsym; rw [hb] at hinv; simp at hinv
    · rename_i r0 ws0 hpre; rw [hpre] at hsym; simp at hsym
      obtain ⟨rfl, rfl⟩ := hsym
      obtain ⟨_, h1, hc, hout⟩ := hinv
      rw [hb] at h1; simp at h1; exact ⟨h1, hc, hout⟩
    · rename_i hpre; rw [hpre] at hsym; simp at hsym
  case vc9.post.success.h_2 =>
    rename_i r hb _ _ hinv
    refine ⟨hinv.1, hinv.2.1, fun hok r' ws hsym => ?_⟩
    have hinv := hinv.2.2 hok
    simp only [symCall, symLoop_symPre] at hsym
    split at hinv
    · rename_i ws0 hpre; rw [hpre] at hsym; simp at hsym
      obtain ⟨rfl, rfl⟩ := hsym
      have hc := hinv.2.1
      simp only [Clean, Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact ⟨by simp [hc.1.1.1.1], hinv.2⟩
    · rename_i r0 ws0 hpre; rw [hpre] at hsym; simp at hsym
      obtain ⟨rfl, rfl⟩ := hsym
      obtain ⟨_, h1, _⟩ := hinv
      rw [hb] at h1; simp at h1
    · rename_i hpre; rw [hpre] at hsym; simp at hsym


theorem conj_sound (K : Know) (fuel : Nat)
    (hEval : ∀ e (g : Ghost), ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ eval fuel e
      ⦃⇓? r ctx s => ⌜Post K (symEval K fuel e) g r ctx s⌝⦄)
    (es : Array BooleanExpr) (g : Ghost) :
    ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ eval (fuel + 1) (.conjunction es)
      ⦃⇓? r ctx s => ⌜Post K (symEval K (fuel + 1) (.conjunction es)) g r ctx s⌝⦄ := by
  obtain ⟨o0, orig, ok⟩ := g
  mvcgen [eval, hEval]
  invariants
  · ⇓? ⟨cur, b⟩ ctx s => ⌜Runs K ctx ∧ orig = ctx.original ∧
      (ok = true → match symPre (symEval K fuel) conjStop cur.prefix with
      | some (none, ws) => b.1 = none ∧ Clean s = true ∧ s.output = applyWs orig ws o0
      | some (some r, ws) => cur.suffix = [] ∧ b.1 = some r ∧ Clean s = true ∧ s.output = applyWs orig ws o0
      | none => True)⌝
  case vc1.g => rename_i ctx s _; exact ⟨s.output, orig, Clean s⟩
  case vc2.step.pre =>
    rename_i h; exact ⟨h.1, h.2.1, fun hc => ⟨hc, rfl⟩⟩
  case vc3.step.post.success.isTrue =>
    rename_i hl _ _ _ hinv r hstop _ _ hm
    have hcs : conjStop r = some r := by simp [conjStop, hstop]
    refine ⟨hm.1, hm.2.1.trans rfl, fun hok => ?_⟩
    have hm := hm.2.2
    have hinv := hinv.2.2 hok
    rw [hl, ← List.singleton_append, ← List.append_assoc, symPre, List.foldl_append, ← symPre,
      symPre_append]
    split at hinv
    · rename_i ws hpre
      obtain ⟨_, hc, hout⟩ := hinv
      rw [hpre]
      simp only [preStep]
      cases hs : symEval K fuel _ with
      | none => simp [foldl_preStep_none]
      | some p =>
        obtain ⟨r', ws'⟩ := p
        obtain ⟨rfl, hc', hout'⟩ := hm hc r' ws' hs
        simp only [hcs, foldl_preStep_some]
        refine ⟨trivial, by simp, hc', ?_⟩
        rw [hout', hout, applyWs_append]
    · exact absurd hinv.1 (by simp)
    · rename_i hpre; rw [hpre]; simp [preStep, foldl_preStep_none]
  case vc4.step.post.success.isFalse.isTrue =>
    rename_i hl _ _ _ hinv r hstop hret _ _ hm
    have hcs : conjStop r = some { r with ret := false } := by simp [conjStop, hstop, hret]
    refine ⟨hm.1, hm.2.1.trans rfl, fun hok => ?_⟩
    have hm := hm.2.2
    have hinv := hinv.2.2 hok
    rw [hl, ← List.singleton_append, ← List.append_assoc, symPre, List.foldl_append, ← symPre,
      symPre_append]
    split at hinv
    · rename_i ws hpre
      obtain ⟨_, hc, hout⟩ := hinv
      rw [hpre]
      simp only [preStep]
      cases hs : symEval K fuel _ with
      | none => simp [foldl_preStep_none]
      | some p =>
        obtain ⟨r', ws'⟩ := p
        obtain ⟨rfl, hc', hout'⟩ := hm hc r' ws' hs
        simp only [hcs, foldl_preStep_some]
        refine ⟨trivial, by simp, hc', ?_⟩
        rw [hout', hout, applyWs_append]
    · exact absurd hinv.1 (by simp)
    · rename_i hpre; rw [hpre]; simp [preStep, foldl_preStep_none]
  case vc5.step.post.success.isFalse.isFalse =>
    rename_i hinv r hstop hret _ _ hm
    have hcs : conjStop r = none := by simp [conjStop, hstop]; simpa using hret
    refine ⟨hm.1, hm.2.1.trans rfl, fun hok => ?_⟩
    have hm := hm.2.2
    have hinv := hinv.2.2 hok
    rw [symPre_append]
    split at hinv
    · rename_i ws hpre
      obtain ⟨_, hc, hout⟩ := hinv
      rw [hpre]
      simp only [preStep]
      cases hs : symEval K fuel _ with
      | none => simp
      | some p =>
        obtain ⟨r', ws'⟩ := p
        obtain ⟨rfl, hc', hout'⟩ := hm hc r' ws' hs
        simp only [hcs]
        refine ⟨trivial, hc', ?_⟩
        rw [hout', hout, applyWs_append]
    · exact absurd hinv.1 (by simp)
    · rename_i hpre; rw [hpre]; simp [preStep]
  case vc7.pre =>
    rename_i h
    exact ⟨h.1, h.2.1, fun hok => by simp [symPre, applyWs, h.2.2 hok]⟩
  case vc8.post.success.h_1 =>
    rename_i r a hb _ _ hinv
    refine ⟨hinv.1, hinv.2.1, fun hok r' ws hsym => ?_⟩
    have hinv := hinv.2.2 hok
    simp only [symEval, symLoop_symPre] at hsym
    split at hinv
    · rename_i ws0 hpre; rw [hpre] at hsym; simp at hsym; rw [hb] at hinv; simp at hinv
    · rename_i r0 ws0 hpre; rw [hpre] at hsym; simp at hsym
      obtain ⟨rfl, rfl⟩ := hsym
      obtain ⟨_, h1, hc, hout⟩ := hinv
      rw [hb] at h1; simp at h1; exact ⟨h1, hc, hout⟩
    · rename_i hpre; rw [hpre] at hsym; simp at hsym
  case vc9.post.success.h_2 =>
    rename_i r hb _ _ hinv
    refine ⟨hinv.1, hinv.2.1, fun hok r' ws hsym => ?_⟩
    have hinv := hinv.2.2 hok
    simp only [symEval, symLoop_symPre] at hsym
    split at hinv
    · rename_i ws0 hpre; rw [hpre] at hsym; simp at hsym
      obtain ⟨rfl, rfl⟩ := hsym
      exact ⟨rfl, hinv.2⟩
    · rename_i r0 ws0 hpre; rw [hpre] at hsym; simp at hsym
      obtain ⟨rfl, rfl⟩ := hsym
      obtain ⟨_, h1, _⟩ := hinv
      rw [hb] at h1; simp at h1
    · rename_i hpre; rw [hpre] at hsym; simp at hsym


/-- A part of the interpreter the symbolic evaluator does not handle keeps the context. -/
theorem unsupported {α β : Type} (K : Know) (x : PolicyM α) (sym : Option (β × List W))
    (hsym : sym = none) (g : Ghost) (r2 : α → β) :
    ⦃fun ctx s => ⌜Pre K g ctx s⌝⦄ x ⦃⇓? r ctx s => ⌜Post K sym g (r2 r) ctx s⌝⦄ := by
  intro ctx s h
  simp only [wp, ReaderT.run, StateT.run, PredTrans.apply] at h ⊢
  unfold PredTrans.pushArg
  simp only [StateT.run, Functor.map, PredTrans.apply, PredTrans.bind, PredTrans.pure, Function.comp_def]
  cases hx : (x ctx) s with
  | ok a =>
    show (wp⟦(pure a : Except String _)⟧ _).down
    simp only [WP.pure]
    exact ⟨h.1, h.2.1, fun _ r' ws hs => by simp [hsym] at hs⟩
  | error e =>
    show (wp⟦(throw e : Except String _)⟧ _).down
    simp; exact True.intro

end FatTreeProof
