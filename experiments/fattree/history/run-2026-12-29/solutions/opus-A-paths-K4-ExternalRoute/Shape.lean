import experiments.fattree.runs.trial.RM

/-! # Recognizing route maps among policy statements -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Policy

def toGuard : BooleanExpr → Option Guard
  | .legacyMatchAsPath n => some (.asPath n)
  | .matchCommunities .input (.reference n) => some (.comm n)
  | .matchPrefixSet (.named n) => some (.pfx n)
  | _ => none

theorem toGuard_sound {e : BooleanExpr} {g : Guard} (h : toGuard e = some g) : e = g.toExpr := by
  unfold toGuard at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> rfl

def toSet : Statement → Option SetSt
  | .setLocalPreference (.literal n) => some (.lp n)
  | .setMetric (.literal n) => some (.metric n)
  | .setCommunities (.union es) =>
    match es.toList with
    | [.input, .literal cs] => some (.comm cs)
    | _ => none
  | _ => none

theorem toSet_sound {s : Statement} {x : SetSt} (h : toSet s = some x) : s = x.toStmt := by
  unfold toSet at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; rfl
  · simp only [Option.some.injEq] at h; subst h; rfl
  · rename_i es
    split at h
    · rename_i cs hes
      simp only [Option.some.injEq] at h; subst h
      have : es = #[.input, .literal cs] := by
        cases es; simp_all
      subst this; rfl
    · cases h
  · cases h

def toSets : List Statement → Option (List SetSt)
  | [] => some []
  | s :: ss => match toSet s, toSets ss with
    | some x, some xs => some (x :: xs)
    | _, _ => none

theorem toSets_sound {ss : List Statement} {xs : List SetSt} (h : toSets ss = some xs) :
    ss = xs.map SetSt.toStmt := by
  induction ss generalizing xs with
  | nil => simp only [toSets, Option.some.injEq] at h; subst h; rfl
  | cons s ss ih =>
    simp only [toSets] at h
    split at h
    · rename_i x xs' hx hxs
      simp only [Option.some.injEq] at h; subst h
      rw [List.map_cons, ← toSet_sound hx, ← ih hxs]
    · cases h

def isRT : Statement → Bool
  | .static .returnTrue => true
  | _ => false

theorem isRT_sound {s : Statement} (h : isRT s = true) : s = .static .returnTrue := by
  unfold isRT at h; split at h <;> first | rfl | cases h

def toBody (ss : List Statement) : Option (List SetSt) :=
  match ss.getLast? with
  | some l => if isRT l then toSets ss.dropLast else none
  | none => none

theorem toBody_sound {ss : List Statement} {xs : List SetSt} (h : toBody ss = some xs) :
    ss = body xs := by
  unfold toBody at h
  split at h
  · rename_i l hl
    split at h
    · rename_i hrt
      rw [body, ← toSets_sound h, ← isRT_sound hrt]
      have hne : ss ≠ [] := by intro h0; subst h0; simp at hl
      have hlast : ss.getLast hne = l := by
        rw [List.getLast?_eq_getLast hne] at hl; exact Option.some.inj hl
      rw [← hlast]; exact (List.dropLast_concat_getLast hne).symm
    · cases h
  · cases h


def isRF : List Statement → Bool
  | [.static .returnFalse] => true
  | _ => false

theorem isRF_sound {l : List Statement} (h : isRF l = true) : l = [.static .returnFalse] := by
  unfold isRF at h; split at h <;> first | rfl | cases h

def isRLDA : Statement → Bool
  | .static .returnLocalDefaultAction => true
  | _ => false

theorem isRLDA_sound {s : Statement} (h : isRLDA s = true) :
    s = .static .returnLocalDefaultAction := by
  unfold isRLDA at h; split at h <;> first | rfl | cases h

def toRM : Nat → Statement → Option RM
  | 0, _ => none
  | _ + 1, .traceable inner => (toBody inner.toList).map .permit
  | n + 1, .ifThen ge ts fs =>
    match toGuard ge, ts.toList, fs.toList with
    | some g, [.traceable inner], [s] =>
      if isRF inner.toList then (toRM n s).map (.deny g)
      else if isRLDA s then (toBody inner.toList).map (.permitIf g) else none
    | _, _, _ => none
  | _ + 1, _ => none

theorem arr_of_toList {α : Type} {a : Array α} {l : List α} (h : a.toList = l) : a = l.toArray := by
  cases a; simp_all

theorem toRM_sound : ∀ (n : Nat) {s : Statement} {rm : RM}, toRM n s = some rm → s = rm.stmt := by
  intro n
  induction n with
  | zero => intro s rm h; cases h
  | succ n ih =>
    intro s rm h
    cases s with
    | traceable inner =>
      simp only [toRM, Option.map_eq_some_iff] at h
      obtain ⟨sets, hb, rfl⟩ := h
      rw [RM.stmt, ← toBody_sound hb]
    | ifThen ge ts fs =>
      simp only [toRM] at h
      split at h
      · rename_i g inner s hg hts hfs
        rw [toGuard_sound hg, arr_of_toList hts, arr_of_toList hfs]
        split at h
        · rename_i hrf
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨rest, hr, rfl⟩ := h
          rw [RM.stmt, ← ih hr, arr_of_toList (isRF_sound hrf)]
        · split at h
          · rename_i _ hl
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨sets, hb, rfl⟩ := h
            rw [RM.stmt, isRLDA_sound hl, arr_of_toList (toBody_sound hb)]
          · cases h
      · cases h
    | _ => simp [toRM] at h

end FatTree.Paths.K4.Trial
