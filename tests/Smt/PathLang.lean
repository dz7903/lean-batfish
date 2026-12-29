import LeanBatfishLib.Smt.PathLang
import LeanBatfishLib.Smt.ReDecide

/-! Languages of decimal strings and rendered AS paths, on examples. -/

open LeanBatfish LeanBatfish.Smt

/-- Whether `s` is in the language of `r`, by derivatives. -/
def accepts (r : Re) (s : String) : Bool := (Cre.ofRe r).accepts (s.toList.map Char.toNat)

-- `Re.lessThan n`: exactly the decimal strings of 1 to n - 1.
#guard [1, 2, 9, 10, 11, 99, 100, 101, 1000, 4200000000].all fun n =>
  [1, 2, 8, 9, 10, 11, 98, 99, 100, 101, 999, 1000, 4199999999, 4200000000].all fun a =>
    accepts (.lessThan n) (toString a) == decide (a < n)
#guard ["", "0", "01", "007", "1a", " 1", "1 "].all fun s => !accepts (.lessThan 4200000000) s

-- `Re.path`: paths of single ASes.
#guard accepts (.path (.str "64500") (.lessThan 65536)) "64500"
#guard accepts (.path (.str "64500") (.lessThan 65536)) "64500 1 65535"
#guard ["64501", "64500 65536", "64500  1", "64500 1 ", "64500 {1,2}"].all fun s =>
  !accepts (.path (.str "64500") (.lessThan 65536)) s

-- `Re.avoids`: no AS number of a language, also in sets.
#guard ["", "1 3", "123", "{1,3}", "21 12"].all (accepts (.avoids (.str "2")))
#guard ["2", "1 2", "2 1", "{1,2}", "{2,3} 4", "(2)", "[1,2]"].all fun s => !accepts (.avoids (.str "2")) s
