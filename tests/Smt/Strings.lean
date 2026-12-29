import LeanBatfishLib.Smt.Strings
import LeanBatfishLib.Smt.PathLang

/-! The tactic `strings`, on conditions like those of links. -/

open LeanBatfish LeanBatfish.Smt

def reA : Regex := re% " 646[0-4][0-9]$"
def reB : Regex := re% "(,|\\{|\\}|^|$| )(6460[0-9]|6461[0-9]|6462[0-9]|6463[0-9]|6464[0-9])$"
def reC : Regex := re% " 65400( 65400)+( [0-9]+)*$"
def reC' : Regex := re% " 65400 65400( |$)"
def reD : Regex := re% " 65200 [0-9]+$"
def wan : Re := .path (.str "64500") (.lessThan 4200000000)
def below : Re := .concat (.str "4200100") (.concat (.anyDigits 3) (.concat (.str " ") wan))

-- Two ways of writing a class agree on the paths of a shape.
example (p : AsPath) (h : InRe p.render wan.lang) (h1 : reB.find p.render = true) : reA.find p.render = true := by
  strings
example (p : AsPath) (h : InRe p.render wan.lang) (h1 : reC'.find p.render = false) : reC.find p.render = false := by
  strings
-- Prepending an AS keeps the classes and gives the next shape.
example (p : AsPath) (h : InRe p.render wan.lang) (h1 : reA.find p.render = true) (h2 : reD.find p.render = false) :
    reA.find ("4200100007 " ++ p.render) = true ∧ reD.find ("4200100007 " ++ p.render) = false ∧
      InRe ("4200100007 " ++ p.render) below.lang := by
  strings
-- A branch that the path makes impossible.
example (p : AsPath) (h : InRe p.render wan.lang) (h1 : reA.find p.render = false)
    (h2 : reB.find ("4200100007 " ++ p.render) = true) : (1 : Nat) = 2 := by
  strings
-- A loop check that cannot hold.
example (p : AsPath) (h : InRe p.render wan.lang) (h1 : Bgp.AsPath.containsAs p 4200000101 = true) : False := by
  have := fun h => inRe_of_containsAs (p := p) (a := 4200000101) (inRe_literal (s := "4200000101") (by decide)) h
  strings
-- What does not follow is not proved.
example (p : AsPath) (h : InRe p.render wan.lang) (h1 : reA.find p.render = true) : reD.find p.render = true ∨ True := by
  fail_if_success (have : reD.find p.render = true := by strings)
  exact Or.inr trivial

-- Conditionals on whether the path is empty, and tests one after the other, are one language.
example (p : AsPath) (h : InRe p.render wan.lang) (h1 : reA.find p.render = false) (h2 : reC'.find p.render = false)
    (h3 : (if reB.find (if p.render = "" then "4200100007" else "4200100007 " ++ p.render) = true then true
      else if reC.find p.render = true then true else false) = true) : False := by
  strings
-- A condition that is not about strings is split on.
example (p : AsPath) (b : Bool) (h : InRe p.render wan.lang) (h1 : reA.find p.render = false)
    (h2 : if b = true then reB.find p.render = true else reA.find ("4200100007 " ++ p.render) = true) : False := by
  strings
-- The string of a number that is not a literal.
example (p : AsPath) (s : String) (hs : Plain s) (h : InRe p.render wan.lang)
    (h0 : InRe s (Re.union (.str "4200100001") (.str "4200100002")).lang) (h1 : reA.find p.render = true) :
    reA.find (s ++ (" " ++ p.render)) = true ∧ InRe (s ++ (" " ++ p.render)) below.lang := by
  strings
/--
error: strings: the goal does not follow from what is known of the strings.
counterexample: the string
  "64500 64600"
agrees with every hypothesis about it, and not with
  reD.find p.render = true
-/
#guard_msgs in
example (p : AsPath) (h : InRe p.render wan.lang) (h1 : reA.find p.render = true) : reD.find p.render = true := by
  strings
/--
error: strings: the goal does not follow from what is known of the strings.
counterexample: the string
  "64500 64600"
agrees with every hypothesis about it
-/
#guard_msgs in
example (p : AsPath) (h : InRe p.render wan.lang) (h1 : reA.find p.render = true) : False := by
  strings
