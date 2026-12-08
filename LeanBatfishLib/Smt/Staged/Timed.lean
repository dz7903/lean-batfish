import Lean

/-!
# Timing tactic steps

`timed "label" tac` runs `tac` and adds its wall-clock time to the label's total; `#timed`
prints the totals. For profiling the tactics of this folder when declarations elaborate in
parallel, where the profiler's own figures include waiting.
-/

namespace LeanBatfish.Staged

open Lean Elab Tactic

initialize timedRef : IO.Ref (Std.HashMap String (Nat × Nat)) ← IO.mkRef {}

elab "timed " s:str t:tacticSeq : tactic => do
  let t0 ← IO.monoNanosNow
  try
    evalTactic t
  finally
    let dt := (← IO.monoNanosNow) - t0
    timedRef.modify fun m =>
      let (n, total) := m.getD s.getString (0, 0)
      m.insert s.getString (n + 1, total + dt)

elab "#timed" : command => do
  let m ← timedRef.get
  for (k, (n, total)) in m.toArray.qsort (fun a b => a.2.2 > b.2.2) do
    logInfo m!"{k}: {n} calls, {total / 1000000} ms"

end LeanBatfish.Staged
