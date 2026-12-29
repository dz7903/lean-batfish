import LeanBatfishLib.Smt.Staged.ClassesTactic

/-! Prefix lists and blocks on a prefix that is not known (`prefix_bits`), and finding them in a goal. -/

open LeanBatfish LeanBatfish.Smt LeanBatfish.Staged

def dest : RouteFilterList := { name := "DEST", lines := #[
  { action := .permit, ipWildcard := { ip := { bits := 134217728 }, wildcardMask := 16777215 }, lengthRange := { lo := 16, hi := 24 } },
  { action := .permit, ipWildcard := { ip := { bits := 150994944 }, wildcardMask := 16777215 }, lengthRange := { lo := 16, hi := 24 } }] }

def own : RouteFilterList := { name := "OWN", lines := #[
  { action := .permit, ipWildcard := { ip := { bits := 167772160 }, wildcardMask := 16777215 }, lengthRange := { lo := 8, hi := 32 } },
  { action := .permit, ipWildcard := { ip := { bits := 2886729728 }, wildcardMask := 1048575 }, lengthRange := { lo := 12, hi := 32 } }] }

-- Two halves of a block are the block.
example (n : Prefix) (h1 : (Prefix.make (.ofOctets 8 0 0 0) ⟨7, by decide⟩).containsPrefix n = true)
    (h2 : 16 ≤ n.len.val) (h3 : n.len.val ≤ 24) : dest.permits n = true := by
  prefix_bits
  solve_vc

-- Without any bound on the length the tests are found as well: a goal of a trial that was reported as false.
example (n : Prefix) (h1 : (Prefix.make (.ofOctets 10 0 0 0) ⟨8, by decide⟩).containsPrefix n = false)
    (h2 : (Prefix.make (.ofOctets 172 16 0 0) ⟨12, by decide⟩).containsPrefix n = false) (h : own.permits n = true) : False := by
  run_tac do
    unless ← testsPrefix (← Lean.Elab.Tactic.getMainGoal) do throwError "the tests of the prefix are not found"
    unless ← lightSolve (← Lean.Elab.Tactic.getMainGoal) do throwError "not decided"
