import Crush

/-!
# Calling the solvers

`solve_vc` closes a verification condition with `crush`. Z3 and cvc5 decide different conditions fast,
above all those with strings and regular expressions, where one often answers in milliseconds what
the other does not in a minute. So `solve_vc` asks one after the other: the configured solver
(`crush.backend`), the other one, and then both again with more time (`smt.solve.long`).

The solvers' limits are in wall-clock time, so they must not have to share processors: a file whose
conditions are proved in parallel, and a build of several such files, would otherwise start more solvers
than there are processors, and conditions that take a second would time out. `solve_vc` therefore waits for
one of as many *slots* as there are processors (`smt.solve.slots`), which all Lean processes of the machine
share: locks on files in `/tmp/lean-smt-slots`.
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

register_option smt.solve.slots : Nat := {
  defValue := 0
  descr := "how many solvers `solve_vc` lets run at a time on the machine; 0 for as many as there are \
    processors (or as the container may use)"
}

/-- The number of processors this process may use: the container's quota, or those of the machine. -/
def processors : BaseIO Nat := do
  let atLeast (q p : Nat) : Option Nat := if p = 0 then none else some ((q + p - 1) / p)
  -- cgroup v2 has the quota and the period in one file, v1 in two (the quota is -1 without a limit).
  let v2 : IO (Option Nat) := do
    let s ← IO.FS.readFile "/sys/fs/cgroup/cpu.max"
    match (s.trimAscii.toString.splitOn " ").map String.toNat? with
    | [some q, some p] => return atLeast q p
    | _ => return none
  let v1 : IO (Option Nat) := do
    let number (f : String) : IO (Option Nat) := do
      return (← IO.FS.readFile s!"/sys/fs/cgroup/cpu/cpu.cfs_{f}_us").trimAscii.toString.toNat?
    match ← number "quota", ← number "period" with
    | some q, some p => return atLeast q p
    | _, _ => return none
  let quota : IO (Option Nat) := do
    match ← v2.toBaseIO with
    | .ok q => return q
    | .error _ => v1
  let count : IO Nat := do
    let s ← IO.FS.readFile "/proc/cpuinfo"
    return ((s.splitOn "\n").filter (·.startsWith "processor")).length
  let n ← (count : IO Nat).toBaseIO
  let n := match n with
    | .ok n => max n 1
    | .error _ => 8
  match ← (quota : IO (Option Nat)).toBaseIO with
  | .ok (some q) => return max 1 (min q n)
  | _ => return n

initialize processorCount : Nat ← processors

/-- The file of slot `i`, opened to be locked: made if need be, where that is allowed. -/
def openSlot (i : Nat) : IO (Option IO.FS.Handle) := do
  let dir : System.FilePath := "/tmp/lean-smt-slots"
  let file := dir / toString i
  try return some (← IO.FS.Handle.mk file .read)
  catch _ =>
    try
      IO.FS.createDirAll dir
      IO.FS.writeFile file ""
      return some (← IO.FS.Handle.mk file .read)
    catch _ => return none

/-- Take one of `n` slots, waiting for one to be free; none where the slots cannot be used. -/
partial def takeSlot (n : Nat) : IO (Option IO.FS.Handle) := do
  let mut opened := false
  for i in [0:n] do
    if let some h ← openSlot i then
      opened := true
      if ← h.tryLock then return some h
  unless opened do return none
  IO.sleep 25
  takeSlot n

/-- Run `x` in a slot. -/
def withSlot {α : Type} (x : TacticM α) : TacticM α := do
  let n := smt.solve.slots.get (← getOptions)
  let slot ← takeSlot (if n = 0 then processorCount else n)
  try x
  finally if let some h := slot then h.unlock

/-- `crush`, with a portfolio of solvers (see the module's documentation). -/
elab "solve_vc" : tactic => do
  let opts ← getOptions
  let call : TacticM Unit := withSlot do evalTactic (← `(tactic| crush))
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
