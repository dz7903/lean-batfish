import experiments.fattree.runs.trial.Explore

/-!
# The languages of rendered AS paths

`dF d`: `d` fabric ASes (`42` and eight digits), each followed by a space. `dW`: a WAN path, `64500`
then ASes written without leading zeros, none of ten digits beginning with `42`.
-/

namespace FT

open LeanBatfish

def isDig (c : Char) : Bool := c.isDigit

def dF (d : Nat) : DFA where
  step q c :=
    let t := q / 11
    let p := q % 11
    if d ≤ t then none
    else if p == 0 then (if c == '4' then some (q + 1) else none)
    else if p == 1 then (if c == '2' then some (q + 1) else none)
    else if p ≤ 9 then (if isDig c then some (q + 1) else none)
    else (if c == ' ' then some ((t + 1) * 11) else none)
  acc q := q == d * 11

def wAcc (q : Nat) : Bool := q == 5 || q == 7 || (11 ≤ q && q ≤ 21) || (32 ≤ q && q ≤ 39)

def dW : DFA where
  step q c :=
    if q == 0 then (if c == '6' then some 1 else none)
    else if q == 1 then (if c == '4' then some 2 else none)
    else if q == 2 then (if c == '5' then some 3 else none)
    else if q == 3 then (if c == '0' then some 4 else none)
    else if q == 4 then (if c == '0' then some 5 else none)
    else if c == ' ' then (if wAcc q then some 6 else none)
    else if !isDig c then none
    else if q == 6 then (if c == '0' then none else if c == '4' then some 7 else some 11)
    else if q == 7 then (if c == '2' then some 32 else some 12)
    else if 11 ≤ q && q ≤ 20 then some (q + 1)
    else if q == 21 then some 21
    else if 32 ≤ q && q ≤ 39 then some (q + 1)
    else if q == 40 then some 21
    else none
  acc := wAcc

end FT
