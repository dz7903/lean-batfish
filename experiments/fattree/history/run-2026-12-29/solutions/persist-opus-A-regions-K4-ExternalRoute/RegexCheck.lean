import experiments.fattree.runs.trial.RegexAuto

/-!
# Checking regexes on all renderings of the network's AS paths

An automaton `dstep` reads the renderings of AS paths `pre ++ [64500] ++ asns`: tokens of the
network's ASes (`42…`), then `64500`, then tokens of positive numbers that are not `42` followed by
eight digits. In product with simulations of regexes, run from the start of the string (`zs`) or
from the start of `64500` (`ws`, restarted at every token of the first part), the reachable states
are computed and a property of the final states checked (`checkAll`).
-/

namespace Company.Trial.Rx

open LeanBatfish

def isDigitC (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- States: 0 start, 20 start of a token after a network AS (both `P0`); 1, 2 in a network AS;
3–7 in `64500`; 8 start of an AS after `64500`; 9 in such an AS; 10 after its first `4`;
11–19 after `42` and 0–8 more digits; 99 dead. -/
def dstep (d : Nat) (c : Char) : Nat :=
  match d with
  | 0 | 20 => if c == '4' then 1 else if c == '6' then 3 else 99
  | 1 => if c == '2' then 2 else 99
  | 2 => if isDigitC c then 2 else if c == ' ' then 20 else 99
  | 3 => if c == '4' then 4 else 99
  | 4 => if c == '5' then 5 else 99
  | 5 => if c == '0' then 6 else 99
  | 6 => if c == '0' then 7 else 99
  | 7 => if c == ' ' then 8 else 99
  | 8 => if c == '4' then 10 else if isDigitC c && c != '0' then 9 else 99
  | 9 => if isDigitC c then 9 else if c == ' ' then 8 else 99
  | 10 => if c == '2' then 11 else if isDigitC c then 9 else if c == ' ' then 8 else 99
  | 11 => if isDigitC c then 12 else if c == ' ' then 8 else 99
  | 12 => if isDigitC c then 13 else if c == ' ' then 8 else 99
  | 13 => if isDigitC c then 14 else if c == ' ' then 8 else 99
  | 14 => if isDigitC c then 15 else if c == ' ' then 8 else 99
  | 15 => if isDigitC c then 16 else if c == ' ' then 8 else 99
  | 16 => if isDigitC c then 17 else if c == ' ' then 8 else 99
  | 17 => if isDigitC c then 18 else if c == ' ' then 8 else 99
  | 18 => if isDigitC c then 19 else if c == ' ' then 8 else 99
  | 19 => if isDigitC c then 9 else 99
  | _ => 99

def dacc (d : Nat) : Bool := d == 7 || d == 9 || d == 10 || (11 ≤ d && d ≤ 18)

def isP0 (d : Nat) : Bool := d == 0 || d == 20

theorem dstep_w (d : Nat) (c : Char) (h : 3 ≤ d ∧ d ≠ 20) : 3 ≤ dstep d c ∧ dstep d c ≠ 20 := by
  unfold dstep
  split <;> (try omega) <;> (repeat' split) <;> decide

/-- Product states: the automaton's state, whether a network AS was read, and the simulations. -/
abbrev PSt := Nat × Bool × List (Regex × SimSt) × List (Regex × SimSt)

def pstep (st : PSt) (c : Char) : PSt :=
  (dstep st.1 c, st.2.1 || (st.1 == 2 && c == ' '),
   st.2.2.1.map (fun p => (p.1, simStep p.1 p.2 c)),
   st.2.2.2.map (fun p => (p.1, simStep p.1 (if isP0 st.1 then simInit else p.2) c)))

def pinit (zs ws : List Regex) : PSt := (0, false, zs.map (·, simInit), ws.map (·, simInit))

def alphabet : List Char := [' ', '0', '1', '2', '3', '4', '5', '6', '7', '8', '9']

/-- Breadth-first search of the states reachable from `init`. -/
def reach (init : PSt) : Nat → List PSt → List PSt → List PSt
  | 0, seen, _ => seen
  | fuel + 1, seen, [] => seen
  | fuel + 1, seen, x :: todo =>
    let nexts := (alphabet.map (pstep x)).filter fun y => !seen.contains y
    let nexts := nexts.eraseDups
    reach init fuel (seen ++ nexts) (todo ++ nexts)

def closed (R : List PSt) : Bool := R.all fun x => alphabet.all fun c => R.contains (pstep x c)

/-- The check: from the reachable states, every state the automaton accepts at satisfies `P`. -/
def checkAll (zs ws : List Regex) (P : Bool → List Bool → List Bool → Bool) : Bool :=
  let R := reach (pinit zs ws) 100000 [pinit zs ws] [pinit zs ws]
  R.contains (pinit zs ws) && closed R &&
    R.all fun st => !dacc st.1 || P st.2.1 (st.2.2.1.map fun p => simFinal p.1 p.2)
      (st.2.2.2.map fun p => simFinal p.1 p.2)

theorem closed_run {R : List PSt} (hc : closed R = true) :
    ∀ (cs : List Char) (x : PSt), x ∈ R → (∀ c ∈ cs, c ∈ alphabet) → cs.foldl pstep x ∈ R := by
  intro cs
  induction cs with
  | nil => intro x hx _; exact hx
  | cons c cs ih =>
    intro x hx hcs
    simp only [List.foldl_cons]
    apply ih _ _ (fun c' h => hcs c' (List.mem_cons_of_mem _ h))
    simp only [closed, List.all_eq_true] at hc
    have := hc x hx c (hcs c List.mem_cons_self)
    simpa using this

theorem checkAll_sound {zs ws : List Regex} {P : Bool → List Bool → List Bool → Bool}
    (h : checkAll zs ws P = true) (cs : List Char) (hcs : ∀ c ∈ cs, c ∈ alphabet)
    (hd : dacc (cs.foldl pstep (pinit zs ws)).1 = true) :
    let st := cs.foldl pstep (pinit zs ws)
    P st.2.1 (st.2.2.1.map fun p => simFinal p.1 p.2) (st.2.2.2.map fun p => simFinal p.1 p.2) = true := by
  simp only [checkAll, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hm := closed_run h2 cs _ (by simpa using h1) hcs
  have := h3 _ hm
  simp only [hd, Bool.not_true, Bool.false_or] at this
  exact this

/-! ## The components of a run -/

theorem run_fst (cs : List Char) : ∀ st : PSt, (cs.foldl pstep st).1 = cs.foldl dstep st.1 := by
  induction cs with
  | nil => intro st; rfl
  | cons c cs ih => intro st; simp only [List.foldl_cons]; rw [ih]; rfl

theorem run_zs (cs : List Char) : ∀ st : PSt,
    (cs.foldl pstep st).2.2.1 = st.2.2.1.map (fun p => (p.1, cs.foldl (simStep p.1) p.2)) := by
  induction cs with
  | nil => intro st; simp
  | cons c cs ih =>
    intro st; simp only [List.foldl_cons]; rw [ih]
    simp [pstep, List.map_map, Function.comp_def]

end Company.Trial.Rx
