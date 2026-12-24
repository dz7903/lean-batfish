import experiments.fattree.runs.trial.Defs

/-!
# The CB-edges' verification conditions, by the SMT solver

Every link from `u` to `v` with `dist v = dist u + 1` delivers a shortest route of `u` to `v`
as a shortest route of `v`, received from `u`, with `u`'s address as next hop.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The links along which shortest routes are carried. -/
def carryLinks : List (LinkSpec (Nat × Nat)) :=
  (bgpLinkSpecs.filter fun (u, v, _) => dist v == dist u + 1).map fun (u, v, s) =>
    { sender := u, receiver := v, session := s, label := (u, v) }

def carryTable : LinkTable (Nat × Nat) where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := carryLinks
  Pre := fun lb r => P lb.1 r ∧ r.asPath.length = dist lb.1 ∧ r.bgp.isSome = true
  Post := fun lb ip o => ∃ z, o = some z ∧ P lb.2 z ∧ z.asPath.length = dist lb.2 ∧ RecvFrom ip z ∧
    z.nextHop = .ip ip
  Err := fun _ _ => False

link_classes carry_vc : carryTable unfolding [P, Learned, Origin, Short, dist, RecvFrom, Route.asPath, NoFar, farAs, NoAs, and_true,
  Option.map_some, Option.getD_some, Option.isSome_some, Option.isSome_none]

end FatTree.Plain.K4.Sol
