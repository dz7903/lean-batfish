import experiments.fattree.runs.trial.Table
import experiments.fattree.runs.trial.Closed

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

/-- The closed links, by hostnames. -/
def closedMap : Std.HashMap (String × String) (List Nat) :=
  (closedRaw.splitOn ";").foldl (init := {}) fun m e =>
    match e.splitOn " " with
    | [a, b, ts] => m.insert (a, b) ((ts.splitOn ",").map String.toNat!)
    | _ => m

/-- The tenants the link from `s` to `r` is closed to. -/
def closedOf (s r : Nat) : List Nat :=
  closedMap.getD ((configAt snapshot s).hostname, (configAt snapshot r).hostname) []

def tenants : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]

/-- The labels of the link from `s` to `r`. -/
def labelsOf (s r : Nat) : List Lbl :=
  let ts := tierOf (configAt snapshot s).hostname
  let tr := tierOf (configAt snapshot r).hostname
  if ts ≤ tr then [.up ((if tr == 2 then 6 else 0) + s % 6)] else
    .deliv (ts == 2) (closedOf s r) ::
      tenants.flatMap fun t => [.keep (ts == 2) t true, .keep (ts == 2) t false]

/-- Every link with each of its labels. -/
def allLinks : List (LinkSpec Lbl) := network.routers.toList.flatMap fun r => r.bgpLinks.toList.flatMap fun l =>
    (labelsOf l.sender r.index).map fun lb =>
      { sender := l.sender, receiver := r.index, session := l.session, label := lb }

/-- The category of a label, for splitting the verification conditions into modules. -/
def Lbl.cat : Lbl → Nat
  | .up b => b % 12
  | .deliv c _ => if c then 12 else 13
  | .keep c t b => 14 + (if c then 16 else 0) + (t % 8) * 2 + (if b then 1 else 0)

theorem Lbl.cat_lt (l : Lbl) : l.cat < 46 := by
  cases l with
  | up b => have := Nat.mod_lt b (show 12 > 0 by decide); simp [Lbl.cat]; omega
  | deliv c B => cases c <;> simp [Lbl.cat]
  | keep c t b =>
    have := Nat.mod_lt t (show 8 > 0 by decide)
    cases c <;> cases b <;> simp [Lbl.cat] <;> omega

def tableOf (links : List (LinkSpec Lbl)) : LinkTable Lbl where
  net := none
  cfg := configAt snapshot
  links := links
  Pre := KeepPre
  Post := KeepPost
  Err := KeepErr

def table : LinkTable Lbl := tableOf allLinks

end FatTree.Exits.K40.Sol
