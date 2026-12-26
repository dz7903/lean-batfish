import LeanBatfishLib
import experiments.fattree.runs.trial.Sim

/-!
# Policies of the fragment never fail

A policy of the fragment of `Sim.lean` runs to completion on any route, in any context: it
reads nothing that can be missing, and it nests less than the fuel allows.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Policy

/-- A computation succeeds from any state that does not read intermediate attributes, and
leaves such a state. -/
def OkR {α : Type} (cfg : Configuration) (x : PolicyM α) : Prop :=
  ∀ ctx s, ctx.config = cfg → s.readFromIntermediate = false →
    ∃ a s', x ctx s = .ok (a, s') ∧ s'.readFromIntermediate = false

variable {cfg : Configuration}

theorem okR_pure {α : Type} (a : α) : OkR cfg (pure a) :=
  fun _ s _ hs => ⟨a, s, rfl, hs⟩

theorem okR_bind {α β : Type} {x : PolicyM α} {f : α → PolicyM β} (hx : OkR cfg x)
    (hf : ∀ a, OkR cfg (f a)) : OkR cfg (x >>= f) := by
  intro ctx s hc hs
  obtain ⟨a, s', h1, h2⟩ := hx ctx s hc hs
  rw [run_bind, h1]
  exact hf a ctx s' hc h2

theorem okR_get_bind {β : Type} {f : State → PolicyM β}
    (hf : ∀ s, s.readFromIntermediate = false → OkR cfg (f s)) : OkR cfg (get >>= f) := by
  intro ctx s hc hs
  rw [run_bind]
  exact hf s hs ctx s hc hs

theorem okR_read_bind {β : Type} {f : Context → PolicyM β}
    (hf : ∀ c, c.config = cfg → OkR cfg (f c)) : OkR cfg (read >>= f) := by
  intro ctx s hc hs
  rw [run_bind]
  exact hf ctx hc ctx s hc hs

theorem okR_modify {f : State → State}
    (hf : ∀ s, s.readFromIntermediate = false → (f s).readFromIntermediate = false) :
    OkR cfg (modify f) :=
  fun _ s _ hs => ⟨(), f s, rfl, hf s hs⟩

theorem okR_liftEval {α : Type} {x : EvalM α} {a : α} (h : x = .ok a) : OkR cfg (liftEval x) := by
  intro ctx s _ hs
  subst h
  exact ⟨a, s, rfl, hs⟩

theorem okR_ite {α : Type} {c : Prop} [Decidable c] {x y : PolicyM α}
    (hx : c → OkR cfg x) (hy : ¬ c → OkR cfg y) : OkR cfg (if c then x else y) := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem okR_forIn_list {α β : Type} (l : List α) (f : α → β → PolicyM (ForInStep β))
    (hf : ∀ a ∈ l, ∀ b, OkR cfg (f a b)) : ∀ b, OkR cfg (forIn l b f) := by
  induction l with
  | nil => intro b; exact okR_pure b
  | cons a l ih =>
    intro b
    rw [List.forIn_cons]
    refine okR_bind (hf a (by simp) b) fun r => ?_
    cases r with
    | done b' => exact okR_pure b'
    | yield b' => exact ih (fun a ha => hf a (by simp [ha])) b'

theorem okR_forIn {α β : Type} (xs : Array α) (f : α → β → PolicyM (ForInStep β))
    (hf : ∀ a ∈ xs, ∀ b, OkR cfg (f a b)) (b : β) : OkR cfg (forIn xs b f) := by
  rw [← Array.forIn_toList]
  exact okR_forIn_list xs.toList f (fun a ha => hf a (Array.mem_toList_iff.mp ha)) b

theorem okR_write (f : Route → Route) : OkR cfg (write f) :=
  okR_modify fun _ hs => hs

theorem okR_writeBgp (f : BgpAttrs → BgpAttrs) : OkR cfg (writeBgp f) := by
  unfold writeBgp
  exact okR_read_bind fun c _ => okR_ite (fun _ => okR_write _) (fun _ => okR_pure _)

theorem okR_readCommunities : OkR cfg readCommunities := by
  unfold readCommunities
  refine okR_read_bind fun c _ => okR_ite (fun _ => ?_) (fun _ => ?_)
  · exact okR_get_bind fun s _ => okR_pure _
  · exact okR_get_bind fun s hs => by rw [hs]; exact okR_pure _

/-- Community-set matches of the fragment never fail. -/
theorem okM_ok (M : List Community) : ∀ fuel d e, okM M cfg d e = true → d < fuel →
    ∀ (ctx : CommunityContext), ctx.config = cfg → ∀ s, ∃ b, e.eval ctx fuel s = .ok b := by
  intro fuel
  induction fuel with
  | zero => intro d e _ hd; omega
  | succ f ih =>
    intro d e hok hd ctx hc s
    cases d with
    | zero => simp [okM] at hok
    | succ d =>
      cases e with
      | hasCommunity m =>
        cases m
        case is c =>
          obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
          simp only [CommunitySetMatchExpr.eval]
          rw [anyM_is]
          exact ⟨_, rfl⟩
        all_goals simp [okM] at hok
      | acl lines =>
        simp only [okM, Array.all_eq_true'] at hok
        simp only [CommunitySetMatchExpr.eval]
        refine ok_bind ?_ fun r _ => ?_
        · rw [← Array.forIn_toList]
          refine ok_list_forIn (fun x hx b => ?_) _
          obtain ⟨v, hv⟩ := ih d x.2 (hok x (Array.mem_toList_iff.mp hx)) (by omega) ctx hc s
          rw [hv]
          cases v <;> exact ok_pure _
        · split <;> exact ok_pure _
      | reference name =>
        simp only [okM] at hok
        simp only [CommunitySetMatchExpr.eval, hc]
        split
        · rename_i e he
          rw [he] at hok
          exact ih d e hok (by omega) ctx hc s
        · rename_i he; rw [he] at hok; cases hok
      | _ => simp [okM] at hok

theorem okR_static (t : StaticStatementType) (h : okStatic t = true) :
    OkR cfg (staticStatement t) := by
  cases t <;> simp only [okStatic, Bool.false_eq_true] at h <;> simp only [staticStatement]
  all_goals first
    | exact okR_pure _
    | exact okR_get_bind fun _ _ => okR_pure _

theorem okR_all (M : List Community) : ∀ fuel d,
    (∀ stmts : Array Statement, (∀ st ∈ stmts, okS M cfg d st = true) → 2 * d + 2 ≤ fuel →
      OkR cfg (execAll fuel stmts)) ∧
    (∀ p : RoutingPolicy, (∀ st ∈ p.statements, okS M cfg d st = true) → 2 * d + 2 ≤ fuel →
      OkR cfg (callPolicy fuel p)) ∧
    (∀ st, okS M cfg d st = true → 2 * d + 1 ≤ fuel → OkR cfg (exec fuel st)) ∧
    (∀ e, okE M cfg d e = true → 2 * d + 1 ≤ fuel → OkR cfg (eval fuel e)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d
    refine ⟨fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ h => ?_⟩ <;> omega
  | succ fuel ih =>
    intro d
    refine ⟨fun stmts hok hf => ?_, fun p hok hf => ?_, fun st hok hf => ?_, fun e hok hf => ?_⟩
    · simp only [execAll]
      refine okR_bind (okR_forIn _ _ (fun st hst b => ?_) _) fun s => ?_
      · exact okR_bind ((ih d).2.2.1 st (hok st hst) (by omega)) fun r =>
          okR_ite (fun _ => okR_pure _) (fun _ => okR_pure _)
      · split <;> exact okR_pure _
    · simp only [callPolicy]
      refine okR_bind (okR_forIn _ _ (fun st hst b => ?_) _) fun s => ?_
      · exact okR_bind ((ih d).2.2.1 st (hok st hst) (by omega)) fun r =>
          okR_ite (fun _ => okR_pure _) (fun _ => okR_ite (fun _ => okR_pure _) (fun _ => okR_pure _))
      · split
        · exact okR_pure _
        · exact okR_get_bind fun _ _ => okR_pure _
    · cases d with
      | zero => simp [okS] at hok
      | succ d =>
        cases st with
        | static t =>
          simp only [okS] at hok
          simp only [exec]
          exact okR_static t hok
        | ifThen g ts fs =>
          simp only [okS, Bool.and_eq_true, Array.all_eq_true'] at hok
          obtain ⟨⟨hg, hts⟩, hfs⟩ := hok
          simp only [exec]
          refine okR_bind ((ih d).2.2.2 g hg (by omega)) fun r =>
            okR_ite (fun _ => okR_pure _) fun _ => ?_
          refine okR_bind ((ih d).1 _ ?_ (by omega)) fun x => ?_
          · split
            · exact hts
            · exact hfs
          · split <;> exact okR_pure _
        | traceable inner =>
          simp only [okS, Array.all_eq_true'] at hok
          simp only [exec]
          exact okR_bind ((ih d).1 _ hok (by omega)) fun x => by split <;> exact okR_pure _
        | setMetric e =>
          cases e <;> simp only [okS, Bool.false_eq_true] at hok
          simp only [exec, evalLong]
          exact okR_bind (okR_pure _) fun _ => okR_bind (okR_write _) fun _ => okR_pure _
        | setLocalPreference e =>
          cases e <;> simp only [okS, Bool.false_eq_true] at hok
          simp only [exec, evalLong]
          exact okR_bind (okR_pure _) fun _ => okR_bind (okR_writeBgp _) fun _ => okR_pure _
        | setCommunities e =>
          simp only [okS] at hok
          obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hok
          rw [addedLiteral_some hL]
          simp only [exec]
          refine okR_read_bind fun c _ => okR_ite (fun _ => ?_) (fun _ => okR_pure _)
          unfold communityContext
          refine okR_bind (okR_read_bind fun c _ => okR_bind okR_readCommunities fun i =>
            okR_pure _) fun cc => ?_
          exact okR_bind (okR_liftEval (eval_added _ _)) fun _ =>
            okR_bind (okR_writeBgp _) fun _ => okR_pure _
        | _ => simp [okS] at hok
    · cases d with
      | zero => simp [okE] at hok
      | succ d =>
        cases e with
        | call name =>
          simp only [okE] at hok
          simp only [eval]
          unfold lookupPolicy
          simp only [bind_assoc, pure_bind]
          refine okR_read_bind fun c hc => ?_
          rw [hc]
          split at hok
          · rename_i p hp
            simp only [hp, Array.all_eq_true'] at hok ⊢
            refine okR_get_bind fun s _ => okR_bind (okR_modify fun _ hs => hs) fun _ =>
              okR_bind ((ih d).2.1 p hok (by omega)) fun _ =>
                okR_bind (okR_modify fun _ hs => hs) fun _ => okR_pure _
          · rename_i hp
            simp only [hp]
            exact okR_bind (okR_modify fun _ hs => hs) fun _ => okR_pure _
        | conjunction es =>
          simp only [okE, Array.all_eq_true'] at hok
          simp only [eval]
          refine okR_bind (okR_forIn _ _ (fun c hc b => ?_) _) fun s => ?_
          · exact okR_bind ((ih d).2.2.2 c (hok c hc) (by omega)) fun r =>
              okR_ite (fun _ => okR_pure _) (fun _ => okR_ite (fun _ => okR_pure _) (fun _ => okR_pure _))
          · split <;> exact okR_pure _
        | matchCommunities se me =>
          cases se <;> simp only [okE, Bool.false_eq_true] at hok
          simp only [eval]
          unfold communityContext
          simp only [bind_assoc, pure_bind]
          refine okR_read_bind fun c hc => okR_bind okR_readCommunities fun i => ?_
          rw [show policyFuel = 255 + 1 from rfl, eval_input]
          refine okR_bind (okR_liftEval rfl) fun s => ?_
          obtain ⟨b, hb⟩ := okM_ok M (255 + 1) 16 me hok (by omega) { config := c.config, input := i } hc s
          exact okR_bind (okR_liftEval hb) fun _ => okR_pure _
        | matchPrefixSet ps =>
          cases ps <;> simp only [okE, Bool.false_eq_true] at hok
          simp only [eval]
          refine okR_read_bind fun c _ => ?_
          split
          · exact okR_pure _
          · exact okR_bind (okR_modify fun _ hs => hs) fun _ => okR_pure _
        | _ => simp [okE] at hok

/-- A policy of the fragment never fails. -/
theorem process_ok_frag (M : List Community) {p : RoutingPolicy}
    (hok : ∀ st ∈ p.statements, okS M cfg 16 st = true) (ctx : Context) (hc : ctx.config = cfg)
    (out : Route) : Ok (process ctx p out) := by
  obtain ⟨a, s', h, _⟩ := (okR_all (cfg := cfg) M policyFuel 16).2.1 p hok (by decide) ctx
    { output := out } hc rfl
  refine ⟨{ accepted := a.value && s'.suppressed != some true, output := s'.output }, ?_⟩
  unfold process
  simp only [StateT.run, ReaderT.run]
  rw [h]
  rfl

end FatTree.Trial
