import LeanBatfish
import LeanBatfishLib.Smt.Instances

/-!
# Literal regexes

`Regex.parse` is a `partial` function, so neither the kernel nor `simp` can run it. For a
literal regex, `re% "..."` parses it when the term is elaborated and writes the result out as a
term; `regexFind_of_parsesTo` turns a policy's `regexFind lit s` into `Regex.find r s` once
`parsesTo lit r` is checked by `native_decide`, which runs the parser.
-/

namespace LeanBatfish.Smt

open Lean Elab Term Meta LeanBatfish

/-- `lit` parses to `r`. -/
def parsesTo (lit : String) (r : Regex) : Bool :=
  match Regex.parse lit with
  | .ok r' => decide (r' = r)
  | .error _ => false

theorem parse_of_parsesTo {lit : String} {r : Regex} (h : parsesTo lit r = true) :
    Regex.parse lit = .ok r := by
  unfold parsesTo at h
  split at h
  · rename_i r' hr; simp only [decide_eq_true_eq] at h; subst h; exact hr
  · cases h

theorem regexFind_of_parsesTo {lit : String} {r : Regex} (h : parsesTo lit r = true) (s : String) :
    regexFind lit s = pure (r.find s) := by
  simp [regexFind, parse_of_parsesTo h]

/-- The regex a literal string parses to, as a term. -/
elab "re% " s:str : term => do
  match Regex.parse s.getString with
  | .ok r => return toExpr r
  | .error e => throwError "regex {s}: {e}"

end LeanBatfish.Smt
