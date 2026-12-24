import experiments.fattree.runs.trial.Defs

/-!
# Reading the tiers off a rendered shortest path, by the SMT solver

The regexes of the shortest paths (`reE0`, `reEP`) describe AS paths of 2 and 4 ASes. These
facts about strings and numbers take a rendering apart: it has no brackets (every segment is a
single AS), its first AS is of a given class, and an AS of a class is in a range of numbers.
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Smt

/-- A space, anywhere. -/
def reSp : Regex := re% " "

set_option crush.backend "cvc5" in
/-- A number is written without spaces. -/
theorem nospace (a : Nat) : Regex.find reSp (toString a) = false := by
  have := plain_repr a
  crush
def reAg0 : Regex := re% "^420000010[0-9]$"
def reAgP : Regex := re% "^4200(00[1-9]|01[0-9])10[0-9]$"
def reCore : Regex := re% "^42001000[0-9][0-9]$"


theorem peel_e0 (t1 t2 : String) (h1 : Plain t1) (h2 : Plain t2)
    (h0 : Plain (t1 ++ " " ++ t2)) (hd : Regex.find reSp t1 = false)
    (h : Regex.find reE0 (t1 ++ " " ++ t2) = true) :
    Regex.find reAg0 t1 = true ∧ t2 = "4200000200" := by
  crush

theorem peel_eP (t1 t2 : String) (h1 : Plain t1) (h2 : Plain t2)
    (h0 : Plain (t1 ++ " " ++ t2)) (hd : Regex.find reSp t1 = false)
    (h : Regex.find reEP (t1 ++ " " ++ t2) = true) :
    Regex.find reAgP t1 = true ∧ Regex.find reAP t2 = true := by
  crush

theorem peel_aP (t1 t2 : String) (h1 : Plain t1) (h2 : Plain t2)
    (h0 : Plain (t1 ++ " " ++ t2)) (hd : Regex.find reSp t1 = false)
    (h : Regex.find reAP (t1 ++ " " ++ t2) = true) :
    Regex.find reCore t1 = true ∧ Regex.find reE0 t2 = true := by
  crush

set_option crush.backend "cvc5" in
theorem num_ag0 (a : Nat) (h : Regex.find reAg0 (toString a) = true) :
    4200000100 ≤ a ∧ a ≤ 4200000109 := by
  crush

set_option crush.backend "cvc5" in
theorem num_agP (a : Nat) (h : Regex.find reAgP (toString a) = true) :
    4200001100 ≤ a ∧ a ≤ 4200019109 ∧ (a - 4200000100) % 1000 < 10 := by
  crush

set_option crush.backend "cvc5" in
theorem num_core (a : Nat) (h : Regex.find reCore (toString a) = true) :
    4200100000 ≤ a ∧ a ≤ 4200100099 := by
  crush

theorem nobr_e0 (s a b c : String) (hs : Plain s) (hc : c = "{" ∨ c = "(" ∨ c = "[")
    (he : s = a ++ c ++ b) (h : Regex.find reE0 s = true) : False := by
  subst he
  rcases hc with rfl | rfl | rfl <;> crush

theorem nobr_eP (s a b c : String) (hs : Plain s) (hc : c = "{" ∨ c = "(" ∨ c = "[")
    (he : s = a ++ c ++ b) (h : Regex.find reEP s = true) : False := by
  subst he
  rcases hc with rfl | rfl | rfl <;> crush

end FatTree.Plain.K20.Sol
