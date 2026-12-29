import Crush

/-!
# Calling the solvers

`solve_vc` closes a verification condition with `crush`. Z3 and cvc5 decide different conditions fast,
above all those with strings and regular expressions, where one often answers in milliseconds what
the other does not in a minute. So `solve_vc` asks one after the other: the configured solver
(`crush.backend`), the other one, and then both again with more time (`smt.solve.long`). A machine under
load gets the longer limits too, so that a proof found on a quiet machine also builds in parallel with
others.
-/

namespace LeanBatfish.Smt

open Lean Elab Tactic Meta

register_option smt.solve.portfolio : Bool := {
  defValue := true
  descr := "`solve_vc`: ask the other solver, and then both with more time, where `crush` does not \
    decide a goal"
}

register_option smt.solve.long : Nat := {
  defValue := 60
  descr := "the time limit, in seconds, of the last calls of `solve_vc`; 0 for none"
}

/-- `crush`, with a portfolio of solvers (see the module's documentation). -/
elab "solve_vc" : tactic => do
  let opts ← getOptions
  let call : TacticM Unit := do evalTactic (← `(tactic| crush))
  unless smt.solve.portfolio.get opts do return ← call
  let backend := _root_.crush.backend.get opts
  let other := match backend with
    | .z3 => Crush.Backend.cvc5
    | .cvc5 => .z3
    | b => b
  let short := _root_.crush.timeout.get opts
  let long := smt.solve.long.get opts
  let attempts : List (Crush.Backend × Nat) :=
    [(backend, short), (other, short)] ++ if long > short then [(backend, long), (other, long)] else []
  let s ← saveState
  let mut first : Option Exception := none
  for (b, t) in attempts do
    try
      withOptions (fun o => _root_.crush.timeout.set (_root_.crush.backend.set o b) t) call
      return
    catch e =>
      s.restore
      if first.isNone then first := some e
      -- A model will not go away with more time.
      let msg ← e.toMessageData.toString
      if (msg.splitOn "the solver found a").length > 1 then throw e
  if let some e := first then throw e

end LeanBatfish.Smt
