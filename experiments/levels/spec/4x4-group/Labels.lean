import LeanBatfish.Semantics.SecurityLevels

/-! The inner networks of the company: the inner gateway of each, its site and its security level. -/

namespace Company

open LeanBatfish.Ipsec

def innerNetworks : List (InnerNetwork Nat Nat) :=
  [⟨"i1-1", 1, 1⟩, ⟨"i1-2", 1, 2⟩, ⟨"i1-3", 1, 3⟩, ⟨"i1-4", 1, 4⟩, ⟨"i2-1", 2, 1⟩,
   ⟨"i2-2", 2, 2⟩, ⟨"i2-3", 2, 3⟩, ⟨"i2-4", 2, 4⟩, ⟨"i3-1", 3, 1⟩, ⟨"i3-2", 3, 2⟩,
   ⟨"i3-3", 3, 3⟩, ⟨"i3-4", 3, 4⟩, ⟨"i4-1", 4, 1⟩, ⟨"i4-2", 4, 2⟩, ⟨"i4-3", 4, 3⟩,
   ⟨"i4-4", 4, 4⟩]

end Company
