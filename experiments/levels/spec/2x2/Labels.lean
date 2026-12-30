import LeanBatfish.Semantics.SecurityLevels

/-! The inner networks of the company: the inner gateway of each, its site and its security level. -/

namespace Company

open LeanBatfish.Ipsec

def innerNetworks : List (InnerNetwork Nat Nat) :=
  [⟨"i1-1", 1, 1⟩, ⟨"i1-2", 1, 2⟩, ⟨"i2-1", 2, 1⟩, ⟨"i2-2", 2, 2⟩]

end Company
