import experiments.fattree.runs.trial.CommSet

/-! # Community expressions on routes whose membership is known for some communities

`aCS`, `aCM` and `aCSM` evaluate community expressions abstractly: a community set as
"the input (or not), plus literal communities"; a community matcher as the literal set it
matches; a set matcher as a boolean, from the known membership of some communities in the
input set. Each is sound for the interpreter (`Match.lean`). -/

namespace FatTreeProof

open LeanBatfish

/-- The known membership of `c`. -/
def knownOf (known : List (Community × Bool)) (c : Community) : Option Bool :=
  (known.find? (·.1 == c)).map (·.2)

/-- The community set agrees with the known memberships. -/
def Knows (known : List (Community × Bool)) (cs : CommunitySet) : Prop :=
  ∀ c b, knownOf known c = some b → cs.contains c = b

/-- A community set: the input if the flag is set, plus literal communities. -/
def aCS (cfg : Configuration) : Nat → CommunitySetExpr → Option (Bool × Array Community)
  | 0, _ => none
  | _ + 1, .input => some (true, #[])
  | _ + 1, .literal cs => some (false, cs)
  | f + 1, .union es =>
    (es.toList.mapM (aCS cfg f)).map fun xs => (xs.any (·.1), xs.foldl (fun acc x => acc ++ x.2) #[])
  | _, _ => none

/-- A matcher that matches exactly the given communities. -/
def aCM (cfg : Configuration) : Nat → CommunityMatchExpr → Option (Array Community)
  | 0, _ => none
  | _ + 1, .is c => some #[c]
  | f + 1, .inSet s => match aCS cfg f s with
    | some (false, cs) => some cs
    | _ => none
  | f + 1, .reference n => (cfg.communityMatchExprs.find? n).bind (aCM cfg f)
  | _, _ => none

def aclA (g : CommunitySetMatchExpr → Option Bool) :
    List (LineAction × CommunitySetMatchExpr) → Option Bool
  | [] => some false
  | (action, e) :: rest => match g e with
    | some true => some (action == .permit)
    | some false => aclA g rest
    | none => none

/-- A set matcher's value on a set whose membership is known for the communities it reads. -/
def aCSM (cfg : Configuration) (known : List (Community × Bool)) :
    Nat → CommunitySetMatchExpr → Option Bool
  | 0, _ => none
  | f + 1, .hasCommunity m => do
    let L ← aCM cfg f m
    let bs ← L.toList.mapM (knownOf known)
    pure (bs.any id)
  | f + 1, .acl lines => aclA (aCSM cfg known f) lines.toList
  | f + 1, .reference n => (cfg.communitySetMatchExprs.find? n).bind (aCSM cfg known f)
  | _, _ => none

/-! ## Soundness -/

theorem contains_foldl_append (sets : List CommunitySet) (init : Array Community) (x : Community) :
    (sets.foldl (fun acc s => acc ++ s.toArray) init).contains x =
      (init.contains x || sets.any (·.contains x)) := by
  induction sets generalizing init with
  | nil => simp
  | cons s rest ih =>
    simp only [List.foldl_cons, ih, List.any_cons, CommunitySet.contains]
    simp [Array.contains_append, Bool.or_assoc]

theorem contains_foldl_append' (xs : List (Bool × Array Community)) (init : Array Community)
    (x : Community) :
    (xs.foldl (fun acc y => acc ++ y.2) init).contains x =
      (init.contains x || xs.any (·.2.contains x)) := by
  induction xs generalizing init with
  | nil => simp
  | cons s rest ih =>
    simp only [List.foldl_cons, ih, List.any_cons]
    simp [Array.contains_append, Bool.or_assoc]

theorem any_split (xs : List (Bool × Array Community)) (c : Bool) (x : Community) :
    ((xs.any (·.1) && c) || xs.any (·.2.contains x)) = xs.any (fun y => (y.1 && c) || y.2.contains x) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.any_cons]
    rw [← ih]
    generalize ys.any (·.1) = A
    generalize ys.any (·.2.contains x) = B
    generalize y.1 = a
    generalize y.2.contains x = b
    cases a <;> cases b <;> cases c <;> cases A <;> cases B <;> rfl

theorem aCS_sound (cfg : Configuration) (ctx : CommunityContext) (hc : ctx.config = cfg) :
    ∀ f e inc lits, aCS cfg f e = some (inc, lits) →
      ∃ R, e.eval ctx f = .ok R ∧ ∀ x, R.contains x = ((inc && ctx.input.contains x) || lits.contains x) := by
  intro f
  induction f with
  | zero => intro e inc lits h; simp [aCS] at h
  | succ f ih =>
    intro e inc lits h
    cases e with
    | input =>
      simp only [aCS, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ctx.input, by simp [CommunitySetExpr.eval, pure, Except.pure], by simp⟩
    | literal cs =>
      simp only [aCS, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨CommunitySet.ofArray cs, by simp [CommunitySetExpr.eval, pure, Except.pure], ?_⟩
      intro x; simp [contains_ofArray]
    | union es =>
      simp only [aCS, Option.map_eq_some_iff] at h
      obtain ⟨xs, hxs, hres⟩ := h
      simp only [Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      -- each element evaluates
      have key : ∀ (l : List CommunitySetExpr) (ys : List (Bool × Array Community)),
          l.mapM (aCS cfg f) = some ys →
          ∃ sets : List CommunitySet, l.mapM (fun e => e.eval ctx f) = .ok sets ∧
            ∀ x, sets.any (·.contains x) = ys.any (fun y => (y.1 && ctx.input.contains x) || y.2.contains x) := by
        intro l
        induction l with
        | nil => intro ys h; simp at h; subst h; exact ⟨[], rfl, by simp⟩
        | cons e rest ihl =>
          intro ys h
          simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq] at h
          obtain ⟨y, hy, ys', hys', rfl⟩ := h
          obtain ⟨R, hR, hRx⟩ := ih e y.1 y.2 hy
          obtain ⟨sets, hsets, hsx⟩ := ihl ys' hys'
          refine ⟨R :: sets, ?_, ?_⟩
          · simp [List.mapM_cons, hR, hsets, bind, Except.bind, pure, Except.pure]
          · intro x; simp [hRx, hsx]
      obtain ⟨sets, hsets, hsx⟩ := key es.toList xs hxs
      refine ⟨CommunitySet.ofArray (sets.toArray.foldl (· ++ ·.toArray) #[]), ?_, ?_⟩
      · simp only [CommunitySetExpr.eval, bind, Except.bind]
        rw [Array.mapM_eq_mapM_toList]
        simp [hsets, Functor.map, Except.map, pure, Except.pure]
      · intro x
        rw [contains_ofArray, ← Array.foldl_toList, contains_foldl_append, hsx,
          contains_foldl_append']
        simp only [Array.contains_empty, Bool.false_or, List.any_toArray]
        exact (any_split xs _ _).symm
    | _ => simp [aCS] at h


theorem aCM_sound (cfg : Configuration) (ctx : CommunityContext) (hc : ctx.config = cfg) :
    ∀ f m L, aCM cfg f m = some L → ∀ x, m.eval ctx f x = .ok (L.contains x) := by
  intro f
  induction f with
  | zero => intro m L h; simp [aCM] at h
  | succ f ih =>
    intro m L h x
    cases m with
    | is c =>
      simp only [aCM, Option.some.injEq] at h; subst h
      simp only [CommunityMatchExpr.eval, pure, Except.pure, Except.ok.injEq]
      by_cases hx : x = c <;> simp [hx]
    | inSet s =>
      simp only [aCM] at h
      split at h
      · rename_i cs hs
        simp only [Option.some.injEq] at h; subst h
        obtain ⟨R, hR, hRx⟩ := aCS_sound cfg ctx hc f s false cs hs
        simp [CommunityMatchExpr.eval, hR, hRx, bind, Except.bind, pure, Except.pure]
      · simp at h
    | reference n =>
      simp only [aCM, Option.bind_eq_some_iff] at h
      obtain ⟨e, he, h⟩ := h
      simp only [CommunityMatchExpr.eval, hc, he]
      exact ih e L h x
    | _ => simp [aCM] at h

theorem knows_mapM {known : List (Community × Bool)} {s : CommunitySet} (hk : Knows known s) :
    ∀ (L : List Community) bs, L.mapM (knownOf known) = some bs → bs.any id = L.any s.contains := by
  intro L
  induction L with
  | nil => intro bs h; simp at h; subst h; simp
  | cons c rest ih =>
    intro bs h
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs', hbs', rfl⟩ := h
    simp [ih bs' hbs', hk c b hb]

theorem aCSM_sound (cfg : Configuration) (known : List (Community × Bool)) (ctx : CommunityContext)
    (hc : ctx.config = cfg) (s : CommunitySet) (hk : Knows known s) :
    ∀ f e b, aCSM cfg known f e = some b → e.eval ctx f s = .ok b := by
  intro f
  induction f with
  | zero => intro e b h; simp [aCSM] at h
  | succ f ih =>
    intro e b h
    cases e with
    | hasCommunity m =>
      simp only [aCSM, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨L, hL, bs, hbs, rfl⟩ := h
      have hm := aCM_sound cfg ctx hc f m L hL
      simp only [CommunitySetMatchExpr.eval]
      have : (fun c => CommunityMatchExpr.eval ctx f m c) = fun c => pure (L.contains c) := by
        funext c; exact hm c
      rw [this, Array.anyM_pure, knows_mapM hk L.toList bs hbs]
      simp only [pure, Except.pure, Except.ok.injEq]
      apply Bool.eq_iff_iff.mpr
      simp only [Array.any_eq_true', List.any_eq_true, CommunitySet.contains, Array.contains_iff_mem, Array.mem_toList_iff]
      exact ⟨fun ⟨c, h1, h2⟩ => ⟨c, h2, h1⟩, fun ⟨c, h1, h2⟩ => ⟨c, h2, h1⟩⟩
    | acl lines =>
      simp only [aCSM] at h
      simp only [CommunitySetMatchExpr.eval]
      rw [← Array.forIn_toList]
      revert h
      generalize lines.toList = l
      intro h
      induction l with
      | nil => simp [aclA] at h; subst h; rfl
      | cons a rest ihl =>
        obtain ⟨action, e⟩ := a
        simp only [aclA] at h
        split at h
        · rename_i he
          simp only [Option.some.injEq] at h; subst h
          simp [List.forIn_cons, ih e true he, bind, Except.bind, pure, Except.pure]
        · rename_i he
          have := ihl h
          simp only [List.forIn_cons, ih e false he]
          simpa [bind, Except.bind, pure, Except.pure] using this
        · simp at h
    | reference n =>
      simp only [aCSM, Option.bind_eq_some_iff] at h
      obtain ⟨e, he, h⟩ := h
      simp only [CommunitySetMatchExpr.eval, hc, he]
      exact ih e b h
    | _ => simp [aCSM] at h

end FatTreeProof
