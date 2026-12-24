# Notes: FatTree.Irregular.K4.valley_free

## Approach
- Safety: block analysis (`LeanBatfishLib/Lemmas/Model/Blocks.lean`) for the block {dst}:
  `Defs.lean` computes per-router over-approximations `U i` by a fixpoint (`iterU`), checked
  with `blockRouterCheck` (native_decide). `KeepsBlock` is then an invariant
  (`run_invariant`). Every route in `U i` for dst is valley-free (`vfCheck`).
- A second block (all /31 prefixes, `U2`) shows the link subnets' main-RIB routes are
  forwarding, so after its first update a router resolves every BGP neighbor's address.
- Liveness: layered argument along a tree of parents (levels `lvl`): origin edge0_0 (12)
  -> aggr0_* -> cores, edge0_1 -> other aggrs -> other edges. A generic layer lemma: if the
  states read eventually satisfy P, and an update from such states gives Q, then eventually
  forever Q (fair schedule). For each router, every route its parent may select (in U) is
  exported (advertiseInactive is true on every session) and imported with a resolvable next
  hop (`linkCheck`), so it has a candidate, and `selectBgp_nonempty` gives a best route.
- Origin: the connected 10.0.0.0/24 route is in its main RIB after its first update and
  redistributes into a BGP route; dominance (`selectBgp_dominant`, prefCmp) shows the best
  route for dst is a BGP route (not the connected one), which is what neighbors need.

## Status
- Thu Dec 10 11:01:53 UTC 2026: all computed checks pass (#eval); starting the Lean proof.
- Thu Dec 10 11:09:25 UTC 2026: proof complete. `./check.sh trial irregular 4 ValleyFree` passes: audit OK,
  comparator: "Your solution is okay!". No sorry and no axioms beyond the allowed ones.

## Files
- `Defs.lean`: fixpoint `iterU`, the blocks `blk` ({dst}) and `blk2` (/31 prefixes), and the Bool
  checks (`blockCheck`, `indexCheck`, `parentCheck`/`linkCheck`, `connCheck`, `vfCheck`,
  `bgpCheck`, `originCheck`), all proved `= true` by native_decide in `Main.lean`.
- `Theory.lean`: generic `layer` lemma (eventually-forever propagation under fair schedules).
- `Main.lean`: invariant (`inv_run`), first-update facts (`base_update`), non-origin step
  (`l1_step`), origin step (`l1_origin`, via `localBest_nonempty` and `selectBgp_dominant`), and
  the assembly `main` (strong induction on the level).
- `Solution.lean`: states `FatTree.Irregular.K4.valley_free` and applies `Sol.main`.

## What remains
Nothing.
