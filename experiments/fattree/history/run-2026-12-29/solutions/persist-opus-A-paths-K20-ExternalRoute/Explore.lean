import experiments.fattree.runs.trial.Stream

/-!
# Deciding regex facts over a regular language of strings

Strings `f ++ w` with `f` accepted by an automaton `A` and `w` by an automaton `B`. Trackers
follow regexes on `f ++ w` (`RS`) and on `w` alone (`RW`). An explored set of states, closed
under the steps, bounds the trackers' final states; a property of the final answers checked on
all of them holds of every such string (`explore_sound`).
-/

namespace FT

open LeanBatfish

structure DFA where
  step : Nat → Char → Option Nat
  acc : Nat → Bool

/-- Run a step function over characters of `alpha`; other characters fail. -/
def runS {σ : Type} (step : σ → Char → Option σ) : σ → List Char → Option σ
  | x, [] => some x
  | x, c :: cs => if c ∈ alpha then (step x c).bind (fun y => runS step y cs) else none

def Accepts (d : DFA) (q0 : Nat) (l : List Char) : Prop :=
  ∃ q, runS d.step q0 l = some q ∧ d.acc q = true

theorem runS_closed {σ : Type} (step : σ → Char → Option σ) (R : σ → Prop)
    (hR : ∀ x, R x → ∀ c ∈ alpha, ∀ y, step x c = some y → R y) :
    ∀ l x y, R x → runS step x l = some y → R y := by
  intro l
  induction l with
  | nil => intro x y hx h; simp [runS] at h; subst h; exact hx
  | cons c cs ih =>
    intro x y hx h
    simp only [runS] at h
    split at h
    · rename_i hc
      cases hs : step x c with
      | none => rw [hs] at h; simp at h
      | some z => rw [hs] at h; exact ih z y (hR x hx c hc z hs) h
    · simp at h

theorem runS_alpha {σ : Type} (step : σ → Char → Option σ) :
    ∀ l x y, runS step x l = some y → ∀ c ∈ l, c ∈ alpha := by
  intro l
  induction l with
  | nil => intro _ _ _ c hc; simp at hc
  | cons c cs ih =>
    intro x y h d hd
    simp only [runS] at h
    split at h
    · rename_i hc
      cases hs : step x c with
      | none => rw [hs] at h; simp at h
      | some z =>
        rw [hs] at h
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hc
        · exact ih z y h d hd
    · simp at h

/-! ## Trackers -/

abbrev Tr := Regex × (List Regex × Bool)

def stepTr (st : Bool) (c : Char) (x : Tr) : Tr := (x.1, stepT x.1 x.2 st c)

def initTr (r : Regex) : Tr := (r, ([r], false))

def finalTr (st : Bool) (x : Tr) : Bool := finalT x.2 st

/-- Phase A: automaton state, trackers on the whole string, whether nothing was read. -/
structure SA where
  q : Nat
  ts : List Tr
  st : Bool

/-- Phase B: also trackers on `w`, and whether nothing of `w` was read. -/
structure SB where
  q : Nat
  ts : List Tr
  st : Bool
  tw : List Tr
  stw : Bool

def stepA (d : DFA) (x : SA) (c : Char) : Option SA :=
  (d.step x.q c).map fun q' => { q := q', ts := x.ts.map (stepTr x.st c), st := false }

def stepB (d : DFA) (x : SB) (c : Char) : Option SB :=
  (d.step x.q c).map fun q' =>
    { q := q', ts := x.ts.map (stepTr x.st c), st := false, tw := x.tw.map (stepTr x.stw c),
      stw := false }

theorem runT_append (r : Regex) : ∀ (l m : List Char) st T,
    runT r (l ++ m) st T = runT r m (st && l.isEmpty) (runT r l st T) := by
  intro l
  induction l with
  | nil => intro m st T; simp [runT]
  | cons c l ih => intro m st T; simp [runT, ih]

theorem runS_A (d : DFA) : ∀ (l : List Char) (x y : SA), runS (stepA d) x l = some y →
    runS d.step x.q l = some y.q ∧ y.ts = x.ts.map (fun t => (t.1, runT t.1 l x.st t.2)) ∧
      y.st = (x.st && l.isEmpty) := by
  intro l
  induction l with
  | nil => intro x y h; simp [runS] at h; subst h; simp [runS, runT]
  | cons c cs ih =>
    intro x y h
    simp only [runS] at h ⊢
    split at h
    · rename_i hc
      simp only [hc, if_true]
      cases hs : d.step x.q c with
      | none => simp [stepA, hs] at h
      | some q' =>
        simp only [stepA, hs, Option.map_some, Option.bind_some] at h
        have := ih _ y h
        simp only at this
        refine ⟨by simpa using this.1, ?_, by simp [this.2.2]⟩
        rw [this.2.1]
        simp [stepTr, runT]
    · simp at h

theorem runS_B (d : DFA) : ∀ (l : List Char) (x y : SB), runS (stepB d) x l = some y →
    runS d.step x.q l = some y.q ∧ y.ts = x.ts.map (fun t => (t.1, runT t.1 l x.st t.2)) ∧
      y.st = (x.st && l.isEmpty) ∧ y.tw = x.tw.map (fun t => (t.1, runT t.1 l x.stw t.2)) ∧
      y.stw = (x.stw && l.isEmpty) := by
  intro l
  induction l with
  | nil => intro x y h; simp [runS] at h; subst h; simp [runS, runT]
  | cons c cs ih =>
    intro x y h
    simp only [runS] at h ⊢
    split at h
    · rename_i hc
      simp only [hc, if_true]
      cases hs : d.step x.q c with
      | none => simp [stepB, hs] at h
      | some q' =>
        simp only [stepB, hs, Option.map_some, Option.bind_some] at h
        have := ih _ y h
        simp only at this
        refine ⟨by simpa using this.1, ?_, by simp [this.2.2.1], ?_, by simp [this.2.2.2.2]⟩
        · rw [this.2.1]; simp [stepTr, runT]
        · rw [this.2.2.2.1]; simp [stepTr, runT]
    · simp at h

/-! ## Equality of states -/

def listEq {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => eq a b && listEq eq as bs
  | _, _ => false

theorem listEq_eq {α : Type} {eq : α → α → Bool} (h : ∀ a b, eq a b = true → a = b) :
    ∀ l m, listEq eq l m = true → l = m := by
  intro l
  induction l with
  | nil => intro m hm; cases m <;> simp_all [listEq]
  | cons a as ih =>
    intro m hm
    cases m with
    | nil => simp [listEq] at hm
    | cons b bs =>
      simp only [listEq, Bool.and_eq_true] at hm
      rw [h a b hm.1, ih bs hm.2]

def trEq (x y : Tr) : Bool := req x.1 y.1 && listEq req x.2.1 y.2.1 && x.2.2 == y.2.2

theorem trEq_eq : ∀ x y, trEq x y = true → x = y := by
  intro ⟨r, S, b⟩ ⟨r', S', b'⟩ h
  simp only [trEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, rfl⟩ := h
  rw [req_eq _ _ h1, listEq_eq req_eq _ _ h2]

def saEq (x y : SA) : Bool := x.q == y.q && listEq trEq x.ts y.ts && x.st == y.st

theorem saEq_eq : ∀ x y, saEq x y = true → x = y := by
  intro ⟨q, ts, st⟩ ⟨q', ts', st'⟩ h
  simp only [saEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl, h2⟩, rfl⟩ := h
  rw [listEq_eq trEq_eq _ _ h2]

def sbEq (x y : SB) : Bool :=
  x.q == y.q && listEq trEq x.ts y.ts && x.st == y.st && listEq trEq x.tw y.tw && x.stw == y.stw

theorem sbEq_eq : ∀ x y, sbEq x y = true → x = y := by
  intro ⟨q, ts, st, tw, stw⟩ ⟨q', ts', st', tw', stw'⟩ h
  simp only [sbEq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨rfl, h2⟩, rfl⟩, h4⟩, rfl⟩ := h
  rw [listEq_eq trEq_eq _ _ h2, listEq_eq trEq_eq _ _ h4]

def memB {α : Type} (eq : α → α → Bool) (x : α) (l : List α) : Bool := l.any (eq x)

theorem mem_of_memB {α : Type} {eq : α → α → Bool} (h : ∀ a b, eq a b = true → a = b) {x : α}
    {l : List α} (hm : memB eq x l = true) : x ∈ l := by
  simp only [memB, List.any_eq_true] at hm
  obtain ⟨y, hy, he⟩ := hm
  rw [h x y he]; exact hy

/-! ## Exploration -/

/-- Breadth-first exploration, with fuel; the result is checked afterwards. -/
def explore {σ : Type} (eq : σ → σ → Bool) (succ : σ → List σ) : Nat → List σ → List σ → List σ
  | 0, seen, _ => seen
  | fuel + 1, seen, todo =>
    match todo with
    | [] => seen
    | x :: rest =>
      let new := (succ x).foldl (fun acc y => if memB eq y seen || memB eq y acc then acc else y :: acc) []
      explore eq succ fuel (new ++ seen) (rest ++ new)

def succA (d : DFA) (x : SA) : List SA := alpha.filterMap (stepA d x)
def succB (d : DFA) (x : SB) : List SB := alpha.filterMap (stepB d x)

def closedA (d : DFA) (R : List SA) : Bool :=
  R.all fun x => alpha.all fun c => match stepA d x c with
    | none => true
    | some y => memB saEq y R

def closedB (d : DFA) (R : List SB) : Bool :=
  R.all fun x => alpha.all fun c => match stepB d x c with
    | none => true
    | some y => memB sbEq y R

def startB (qB : Nat) (RW : List Regex) (x : SA) : SB :=
  { q := qB, ts := x.ts, st := x.st, tw := RW.map initTr, stw := true }

/-- The check: explore, then verify closure and the property `P` of the final answers. -/
def exploreCheck (dA : DFA) (qA : Nat) (dB : DFA) (qB : Nat) (RS RW : List Regex)
    (P : List Bool → List Bool → Bool) (fuel : Nat := 20000) : Bool :=
  let a0 : SA := { q := qA, ts := RS.map initTr, st := true }
  let RA := explore saEq (succA dA) fuel [a0] [a0]
  let bs := (RA.filter (fun x => dA.acc x.q)).map (startB qB RW)
  let RB := explore sbEq (succB dB) fuel bs bs
  (RS.all okB && RW.all okB) && memB saEq a0 RA && closedA dA RA &&
    bs.all (fun b => memB sbEq b RB) && closedB dB RB &&
    RB.all fun y => !dB.acc y.q || P (y.ts.map (finalTr y.st)) (y.tw.map (finalTr y.stw))

theorem explore_sound (dA : DFA) (qA : Nat) (dB : DFA) (qB : Nat) (RS RW : List Regex)
    (P : List Bool → List Bool → Bool) (fuel : Nat)
    (hc : exploreCheck dA qA dB qB RS RW P fuel = true)
    (f w : List Char) (hf : Accepts dA qA f) (hw : Accepts dB qB w) :
    P (RS.map (fun r => acceptT r (f ++ w))) (RW.map (fun r => acceptT r w)) = true := by
  unfold exploreCheck at hc
  simp only [closedA, closedB, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨_, ha0⟩, hclA⟩, hbs⟩, hclB⟩, hP⟩ := hc
  generalize explore saEq (succA dA) fuel _ _ = RA at ha0 hclA hbs hclB hP
  generalize explore sbEq (succB dB) fuel _ _ = RB at hbs hclB hP
  obtain ⟨qf, hrf, haccf⟩ := hf
  obtain ⟨qw, hrw, haccw⟩ := hw
  -- run phase A
  have hA : ∀ l (x y : SA), x ∈ RA → runS (stepA dA) x l = some y → y ∈ RA := by
    apply runS_closed (stepA dA) (· ∈ RA)
    intro x hx c hc y hy
    have := hclA x hx c hc
    rw [hy] at this
    exact mem_of_memB saEq_eq this
  have hB : ∀ l (x y : SB), x ∈ RB → runS (stepB dB) x l = some y → y ∈ RB := by
    apply runS_closed (stepB dB) (· ∈ RB)
    intro x hx c hc y hy
    have := hclB x hx c hc
    rw [hy] at this
    exact mem_of_memB sbEq_eq this
  -- phase A run exists
  have runA : ∀ l (x : SA) q, runS dA.step x.q l = some q → ∃ y, runS (stepA dA) x l = some y := by
    intro l
    induction l with
    | nil => intro x q _; exact ⟨x, rfl⟩
    | cons c cs ih =>
      intro x q h
      simp only [runS] at h ⊢
      split at h
      · rename_i hc
        simp only [hc, if_true]
        cases hs : dA.step x.q c with
        | none => rw [hs] at h; simp at h
        | some q' =>
          rw [hs] at h
          simp only [Option.bind_some] at h
          obtain ⟨y, hy⟩ := ih (SA.mk q' (x.ts.map (stepTr x.st c)) false) q h
          exact ⟨y, by simp [stepA, hs, hy]⟩
      · simp at h
  have runB : ∀ l (x : SB) q, runS dB.step x.q l = some q → ∃ y, runS (stepB dB) x l = some y := by
    intro l
    induction l with
    | nil => intro x q _; exact ⟨x, rfl⟩
    | cons c cs ih =>
      intro x q h
      simp only [runS] at h ⊢
      split at h
      · rename_i hc
        simp only [hc, if_true]
        cases hs : dB.step x.q c with
        | none => rw [hs] at h; simp at h
        | some q' =>
          rw [hs] at h
          simp only [Option.bind_some] at h
          obtain ⟨y, hy⟩ := ih (SB.mk q' (x.ts.map (stepTr x.st c)) false (x.tw.map (stepTr x.stw c)) false) q h
          exact ⟨y, by simp [stepB, hs, hy]⟩
      · simp at h
  obtain ⟨ya, hya⟩ := runA f { q := qA, ts := RS.map initTr, st := true } qf hrf
  have ha0' := mem_of_memB saEq_eq ha0
  have hyaR := hA f _ ya ha0' hya
  obtain ⟨hqa, htsa, hsta⟩ := runS_A dA f _ ya hya
  simp only at hqa htsa hsta
  rw [hrf] at hqa
  cases hqa
  have hb : startB qB RW ya ∈ RB :=
    mem_of_memB sbEq_eq (hbs _ (List.mem_map.mpr ⟨ya, List.mem_filter.mpr ⟨hyaR, haccf⟩, rfl⟩))
  obtain ⟨yb, hyb⟩ := runB w (startB qB RW ya) qw hrw
  have hybR := hB w _ yb hb hyb
  obtain ⟨hqb, htsb, hstb, htwb, hstwb⟩ := runS_B dB w _ yb hyb
  simp only [startB] at hqb htsb hstb htwb hstwb
  rw [hrw] at hqb
  cases hqb
  have := hP yb hybR
  rw [haccw] at this
  simp only [Bool.not_true, Bool.false_or] at this
  rw [htsb, htwb, hstb, hstwb, htsa, hsta] at this
  simp only [List.map_map] at this
  have he : (f ++ w).isEmpty = (f.isEmpty && w.isEmpty) := by cases f <;> cases w <;> rfl
  refine Eq.trans ?_ this
  congr 1
  · apply List.map_congr_left
    intro r _
    simp [Function.comp, finalTr, initTr, acceptT, runT_append, he]

end FT
