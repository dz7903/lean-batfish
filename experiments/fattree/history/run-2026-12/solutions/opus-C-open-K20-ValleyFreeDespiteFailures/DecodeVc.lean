import experiments.fattree.runs.trial.Defs

/-!
# The solver's facts about the renderings of the interfaces

To read the ASes of a path off its rendering, the rendering is peeled one AS at a time: a
rendering in `R` is an AS in the token regex `T`, a space, and a rendering in `R'`. These are
facts about strings, proved by the solver. The tokens' numbers are then bounded (cvc5).
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

set_option crush.timeout 200

/-! ## Token regexes -/

def tA : Regex := re% "^42000[01][0-9]10[0-9]$"
def tC : Regex := re% "^42001000[0-9][0-9]$"
def tA0 : Regex := re% "^420000010[0-9]$"
def tD : Regex := re% "^4200000101$"
def tO : Regex := re% "^4200000200$"

/-! ## Suffixes of the drained path -/

def sDDDO : Regex := re% "^4200000101 4200000101 4200000101 4200000200$"
def sDDO : Regex := re% "^4200000101 4200000101 4200000200$"
def sDO : Regex := re% "^4200000101 4200000200$"

/-- A rendering in `R` that starts with an AS (no space in it) is a token of `T`, a space and a
rendering in `R'`. -/
def PeelOk (R T R' : Regex) : Prop :=
  ∀ x y : String, Plain x → Plain y → x.contains " " = false → R.find (x ++ " " ++ y) = true →
    T.find x = true ∧ R'.find y = true

/-- A rendering in `T` is one token. -/
def LastOk (T : Regex) : Prop :=
  (∀ x y : String, Plain x → Plain y → x.contains " " = false → T.find (x ++ " " ++ y) = false) ∧
  T.find "" = false

/-- A token does not start with a bracket. -/
def NoBracket (T : Regex) : Prop :=
  ∀ z : String, Plain z → T.find ("{" ++ z) = false ∧ T.find ("(" ++ z) = false ∧
    T.find ("[" ++ z) = false

macro "peel_vc" : tactic => `(tactic| (
  intro x y
  first | crush | (set_option crush.backend "cvc5" in crush)))

theorem peel_AO : PeelOk reAO tA0 tO := by peel_vc
theorem peel_DO : PeelOk reDO tD sDDDO := by peel_vc
theorem peel_DDDO : PeelOk sDDDO tD sDDO := by peel_vc
theorem peel_DDO : PeelOk sDDO tD sDO := by peel_vc
theorem peel_DO' : PeelOk sDO tD tO := by peel_vc
theorem peel_CAO : PeelOk reCAO tC reAO := by peel_vc
theorem peel_CDO : PeelOk reCDO tC reDO := by peel_vc
theorem peel_ACAO : PeelOk reACAO tA reCAO := by peel_vc
theorem peel_ACDO : PeelOk reACDO tA reCDO := by peel_vc




theorem last_O : LastOk tO := by
  refine ⟨?_, ?_⟩ <;> (try intro x) <;> (try intro y) <;> crush

theorem nb_A : NoBracket tA := by intro z; crush
theorem nb_C : NoBracket tC := by intro z; crush
theorem nb_A0 : NoBracket tA0 := by intro z; crush
theorem nb_D : NoBracket tD := by intro z; crush
theorem nb_O : NoBracket tO := by intro z; crush

/-! ## Bounds of the tokens -/

set_option crush.backend "cvc5" in
theorem bound_A (a : Nat) (h : tA.find (toString a) = true) : 4200000100 ≤ a ∧ a ≤ 4200019109 := by
  crush
set_option crush.backend "cvc5" in
theorem bound_C (a : Nat) (h : tC.find (toString a) = true) : 4200100000 ≤ a ∧ a ≤ 4200100099 := by
  crush
set_option crush.backend "cvc5" in
theorem bound_A0 (a : Nat) (h : tA0.find (toString a) = true) : 4200000100 ≤ a ∧ a ≤ 4200000109 := by
  crush
set_option crush.backend "cvc5" in
theorem bound_D (a : Nat) (h : tD.find (toString a) = true) : a = 4200000101 := by
  crush
set_option crush.backend "cvc5" in
theorem bound_O (a : Nat) (h : tO.find (toString a) = true) : a = 4200000200 := by
  crush

end FatTree.Open.K20.Sol
