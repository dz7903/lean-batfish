import experiments.fattree.runs.trial.Sym

/-! # Soundness of the symbolic evaluator -/
namespace FatTreeProof
open LeanBatfish LeanBatfish.Policy

def KnowsComms (K : Know) (s : CommunitySet) : Prop := ∀ c v, K.comm? c = some v → s.contains c = v

theorem symCsme_sound (K : Know) (ctx : CommunityContext) (hc : ctx.config = K.config) (s : CommunitySet)
    (hs : KnowsComms K s) : ∀ fuel e b, symCsme K fuel e = some b → e.eval ctx fuel s = .ok b := by
  intro fuel
  induction fuel with
  | zero => intro e b h; simp [symCsme] at h
  | succ fuel ih =>
    intro e b h
    cases e with
    | hasCommunity m =>
      cases fuel with
      | zero => cases m <;> simp [symCsme] at h
      | succ f =>
        cases m <;> simp [symCsme] at h
        rename_i c
        have := hs c b h
        unfold CommunitySetMatchExpr.eval
        simp only [CommunityMatchExpr.eval]
        rw [← this]
        simp [CommunitySet.contains, Array.anyM_pure]
        have : (s.toArray.any fun x => x == c) = decide (c ∈ s.toArray) := by
          apply Bool.eq_iff_iff.mpr; rw [Array.any_eq_true]; constructor
          · rintro ⟨i, hi, h⟩; simp at h; subst h; simp
          · intro h; obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (of_decide_eq_true h); exact ⟨i, hi, by simp⟩
        rw [this]; rfl
    | reference n =>
      simp only [symCsme] at h
      unfold CommunitySetMatchExpr.eval
      simp only [hc]
      split at h
      · rename_i e he; rw [he]; exact ih e b h
      · cases h
    | acl lines =>
      simp only [symCsme] at h
      unfold CommunitySetMatchExpr.eval
      simp only
      rw [← Array.forIn_toList]
      generalize lines.toList = l at h
      induction l with
      | nil => simp [symCsme.symAcl] at h; subst h; rfl
      | cons x l ihl =>
        obtain ⟨a, e⟩ := x
        simp only [symCsme.symAcl, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨v, hv, h⟩ := h
        have := ih e v hv
        simp only [List.forIn_cons, this]
        cases v with
        | true => simp at h; subst h; rfl
        | false =>
          simp at h
          have := ihl h
          simpa [bind, Except.bind, pure, Except.pure] using this
    | _ => simp [symCsme] at h

/-! ## Loops, one statement at a time -/

def preStep {α β : Type} (f : α → Option (Result × List W)) (stop : Result → Option β)
    (acc : Option (Option β × List W)) (x : α) : Option (Option β × List W) :=
  match acc with
  | some (none, ws) =>
    match f x with
    | some (r, ws') => some (stop r, ws ++ ws')
    | none => none
  | _ => acc

def symPre {α β : Type} (f : α → Option (Result × List W)) (stop : Result → Option β)
    (l : List α) : Option (Option β × List W) := l.foldl (preStep f stop) (some (none, []))

theorem foldl_preStep_none {α β : Type} (f : α → Option (Result × List W)) (stop : Result → Option β) :
    ∀ l : List α, l.foldl (preStep f stop) none = none := by
  intro l; induction l with
  | nil => rfl
  | cons x l ih => simpa [preStep] using ih

theorem foldl_preStep_some {α β : Type} (f : α → Option (Result × List W)) (stop : Result → Option β)
    (b : β) (ws : List W) :
    ∀ l : List α, l.foldl (preStep f stop) (some (some b, ws)) = some (some b, ws) := by
  intro l; induction l with
  | nil => rfl
  | cons x l ih => simpa [preStep] using ih

theorem symLoop_eq {α β : Type} (f : α → Option (Result × List W)) (stop : Result → Option β) (tail : β) :
    ∀ (l : List α) (ws0 : List W), symLoop f stop tail l ws0 =
      match l.foldl (preStep f stop) (some (none, ws0)) with
      | some (some b, ws) => some (b, ws)
      | some (none, ws) => some (tail, ws)
      | none => none := by
  intro l
  induction l with
  | nil => intro ws0; rfl
  | cons x l ih =>
    intro ws0
    simp only [symLoop, List.foldl_cons, preStep]
    cases hf : f x with
    | none => simp [foldl_preStep_none]
    | some p =>
      obtain ⟨r, ws'⟩ := p
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases hs : stop r with
      | some b => simp [foldl_preStep_some]
      | none => simp [ih]

theorem symPre_append {α β : Type} (f : α → Option (Result × List W)) (stop : Result → Option β)
    (l : List α) (x : α) : symPre f stop (l ++ [x]) = preStep f stop (symPre f stop l) x := by
  simp [symPre, List.foldl_append]

theorem symLoop_symPre {α β : Type} (f : α → Option (Result × List W)) (stop : Result → Option β)
    (tail : β) (l : List α) : symLoop f stop tail l [] =
      match symPre f stop l with
      | some (some b, ws) => some (b, ws)
      | some (none, ws) => some (tail, ws)
      | none => none := symLoop_eq f stop tail l []

theorem applyWs_append (orig : Route) (ws ws' : List W) (r : Route) :
    applyWs orig (ws ++ ws') r = applyWs orig ws' (applyWs orig ws r) := by
  simp [applyWs, List.foldl_append]

end FatTreeProof
