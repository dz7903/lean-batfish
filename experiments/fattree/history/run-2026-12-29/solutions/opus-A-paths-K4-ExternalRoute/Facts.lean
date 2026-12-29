import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.RegexBasics

/-! # Facts about regular expressions on rendered AS paths, and about prefix lists (open) -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree

def fabricAses : List Nat := coreAses ++ aggrAses

/-- The AS path of fabric ASes `F` prepended to the WAN path `64500 :: asns`. -/
def pathOf (F asns : List Nat) : AsPath := ((F ++ 64500 :: asns).map AsSet.single).toArray

def WanAses (asns : List Nat) : Prop := ∀ a ∈ asns, 0 < a ∧ a < 4200000000

/-- Prepending a fabric AS keeps the class. -/
theorem class_prepend (u : Nat) {a : Nat} (ha : a ∈ fabricAses) {F asns : List Nat}
    (hF : ∀ b ∈ F, b ∈ fabricAses) (hw : WanAses asns) :
    regexFind (classRegex u) (pathOf (a :: F) asns).render =
      regexFind (classRegex u) (pathOf F asns).render := by
  sorry

def fabRegex : String :=
  "(,|\\{|\\}|^|$| )42[0-9][0-9][0-9][0-9][0-9][0-9][0-9][0-9](,|\\{|\\}|^|$| )"

/-- FROM-WAN's FABRIC-AS list does not match a WAN path. -/
theorem fab_wan {asns : List Nat} (hw : WanAses asns) :
    regexFind fabRegex (pathOf [] asns).render = .ok false := by
  sorry

/-- The filters on the down links, with the class each is meant to match. -/
def filterTable : List (String × Nat) :=
  [("(,|\\{|\\}|^|$| )6461( |$)", 4), ("^[0-9 ]* 646[0-4][0-9]$", 1),
   ("[^0-9]647[0-9][0-9]$", 2), ("( 65400)+ 65400(,|\\{|\\}|^|$| )", 8),
   ("(,|\\{|\\}|^|$| )647[0-4][0-9]$", 2), ("(,|\\{|\\}|^|$| )647[5-9][0-9]$", 2),
   ("(,|\\{|\\}|^|$| )6461 [0-9]", 4), ("(,|\\{|\\}|^|$| )6461$", 4),
   ("^[0-9 ]* 65200 [1-9][0-9]*$", 7), ("(,|\\{|\\}|^|$| )65200 [0-9]*$", 7),
   ("(,|\\{|\\}|^|$| )65400( 65400)+( [0-9]+)*$", 8), ("(,|\\{|\\}|^|$| )11537 .", 5),
   ("^[0-9 ]* 11537( [0-9]+)+$", 5), ("(,|\\{|\\}|^|$| )3356(,|\\{|\\}|^|$| )", 3),
   ("(,|\\{|\\}|^|$| )1299(,|\\{|\\}|^|$| )", 3), ("(,|\\{|\\}|^|$| )646[0-4][0-9]$", 1),
   ("64500 ([0-9]+ )*647[0-9][0-9]$", 2), ("(,|\\{|\\}|^|$| )6461(,|\\{|\\}|^|$| )", 4),
   ("[^0-9](3356|1299)(,|\\{|\\}|^|$| )", 3),
   ("(,|\\{|\\}|^|$| )65400(,|\\{|\\}|^|$| )65400(,|\\{|\\}|^|$| )", 8),
   ("(,|\\{|\\}|^|$| )(6460[0-9]|6461[0-9]|6462[0-9]|6463[0-9]|6464[0-9])$", 1),
   ("(,|\\{|\\}|^|$| )65301(,|\\{|\\}|^|$| )65302(,|\\{|\\}|^|$| )[0-9]", 6),
   ("(,|\\{|\\}|^|$| )65301(,|\\{|\\}|^|$| )65302$", 6),
   ("(,|\\{|\\}|^|$| )65200 ([0-9]|[1-9][0-9]+)$", 7),
   ("(,|\\{|\\}|^|$| )65301 65302( |$)", 6)]

/-- Each filter matches only paths of its class. -/
theorem filter_imp {re : String} {u : Nat} (h : (re, u) ∈ filterTable) {F asns : List Nat}
    (hF : ∀ b ∈ F, b ∈ fabricAses) (hw : WanAses asns)
    (hm : regexFind re (pathOf F asns).render = .ok true) :
    regexFind (classRegex u) (pathOf F asns).render = .ok true := by
  sorry

theorem tableParse : filterTable.all (fun x => match Regex.parse x.1 with
    | .ok _ => true
    | .error _ => false) = true := by native_decide

theorem filter_sound {re : String} {u : Nat} (h : (re, u) ∈ filterTable) {F asns : List Nat}
    (hF : ∀ b ∈ F, b ∈ fabricAses) (hw : WanAses asns) :
    ∃ b, regexFind re (pathOf F asns).render = .ok b ∧
      (b = true → regexFind (classRegex u) (pathOf F asns).render = .ok true) := by
  have hp := List.all_eq_true.mp tableParse _ h
  simp only at hp
  split at hp
  · rename_i r hr
    have hrf : ∀ s, regexFind re s = .ok (r.find s) := fun s => by
      unfold regexFind; rw [hr]; rfl
    refine ⟨r.find (pathOf F asns).render, hrf _, fun hb => ?_⟩
    apply filter_imp h hF hw
    rw [hrf, hb]
  · cases hp

theorem dotstar (s : String) : regexFind ".*" s = .ok true := dotstar' s

end FatTree.Paths.K4.Trial
