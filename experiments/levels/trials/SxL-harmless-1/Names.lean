import spec.Model
open LeanBatfish LeanBatfish.Ipsec

namespace Company

theorem toDigits_inj {a b : Nat} (h : Nat.toDigits 10 a = Nat.toDigits 10 b) : a = b := by
  have := congrArg (Nat.ofDigitChars 10 · 0) h
  simpa [Nat.ofDigitChars_ten_toDigits] using this

theorem innerName_inj {a b l : Nat} (h : innerName a l = innerName b l) : a = b := by
  have := congrArg String.toList h
  simp [innerName, Nat.toString_eq_repr, Nat.toList_repr] at this
  exact toDigits_inj this

end Company
