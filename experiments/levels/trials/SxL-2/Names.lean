import spec.Model
import Std.Data.String.ToNat

namespace Company

theorem innerName_inj {s t l : Nat} (h : innerName s l = innerName t l) : s = t := by
  have h := congrArg String.toList h
  simp [innerName] at h
  apply Nat.repr_injective
  rw [Nat.repr_eq_ofList_toDigits, Nat.repr_eq_ofList_toDigits, h]

end Company
