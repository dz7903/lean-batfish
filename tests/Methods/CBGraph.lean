import LeanBatfishLib.Methods.CBGraph

namespace Tests.CBGraph
open LeanBatfish.Theory CBGraph

private def f (i : Fin 3) (k : Nat := 0) : Fact 3 := ⟨i, k⟩

/-- A root at router 0, an edge 0 → 1, and a fact of router 2 that needs both router 1 and a
fact of its own (fact 1 of router 2, a root). -/
private def edges : List (Edge 3) :=
  [⟨[], f 0⟩, ⟨[f 0], f 1⟩, ⟨[], f 2 1⟩, ⟨[f 1, f 2 1], f 2⟩]

#guard connected edges (f 2)
#guard connected edges (f 1)
-- Without the root of router 2's own fact, router 2 is not connected.
#guard !connected (edges.erase ⟨[], f 2 1⟩) (f 2)
-- Without the link from router 1 to router 2, it is not connected either.
#guard !connected (avoiding [(2, 1)] edges) (f 2)
#guard connected (avoiding [(1, 2)] edges) (f 2)

example : Connected edges (f 2) := Connected.of_connected (by decide)

end Tests.CBGraph
