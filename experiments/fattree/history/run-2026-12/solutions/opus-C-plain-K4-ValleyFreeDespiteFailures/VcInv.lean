import experiments.fattree.runs.trial.Defs

/-!
# The invariant's verification conditions, by the SMT solver

Every BGP link, from `u` to `v`, keeps routes within the interfaces: a route of `P u` (a BGP
route, or for `edge0_0` a main-RIB route exported directly) arrives, if at all, in `P v`,
received from `u`.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The links of the invariant: each BGP link for BGP routes, and the links from `edge0_0` for
the main-RIB routes it could export directly. -/
def invLinks : List (LinkSpec (Nat × Nat × Bool)) :=
  bgpLinkSpecs.map (fun (u, v, s) => { sender := u, receiver := v, session := s, label := (u, v, false) }) ++
  (bgpLinkSpecs.filter (·.1 == 12)).map fun (u, v, s) =>
    { sender := u, receiver := v, session := s, main := true, label := (u, v, true) }

def invTable : LinkTable (Nat × Nat × Bool) where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := invLinks
  Pre := fun lb r => P lb.1 r ∧ (if lb.2.2 then r.bgp = none else r.bgp.isSome = true)
  Post := fun lb ip o => ∀ z, o = some z → P lb.2.1 z ∧ RecvFrom ip z ∧
    (lb.2.2 = true → z.asPath.length = dist lb.2.1)
  Err := fun _ _ => True

link_classes inv_vc : invTable unfolding [P, Learned, Origin, Short, dist, RecvFrom, Route.asPath, NoFar, farAs, NoAs, and_true,
  Option.map_some, Option.getD_some, Option.isSome_some, Option.isSome_none]

end FatTree.Plain.K4.Sol
