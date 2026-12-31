import solution.Generic
import spec.Model

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- Some listed peer of `(s, l)` at another site and the same level forms a tunnel with it. -/
def gatewayOk (s l : Nat) : Bool :=
  (peersOf s l).any fun (t, m) =>
    m == l && t != s && 1 ≤ t && t ≤ sites && checkPair (innerGateway s l) (innerGateway t l)

def allOk : Bool :=
  (numbers sites).all fun s => (numbers levels).all fun l => gatewayOk s l

end Company
