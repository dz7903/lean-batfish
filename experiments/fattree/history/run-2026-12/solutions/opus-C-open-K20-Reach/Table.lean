import experiments.fattree.runs.trial.Defs

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- Whether the link from a router of kind `s` to one of kind `d` delivers the destination. -/
def delivers (s d : K) (dhost : String) : Bool :=
  match s, d with
  | .e00, .aggr0 | .aggr0, .core | .core, .aggrP | .aggrP, .edge => true
  | .aggr0, .edge => dhost.startsWith "edge0_"
  | _, _ => false

def hostAt (u : Nat) : String := (configAt snapshot u).hostname

/-- The links of one receiver. -/
def linksOf (v : Nat) : List (LinkSpec Lbl) :=
  (network.routers[v]!).bgpLinks.toList.flatMap fun l =>
    let s := kindOf (hostAt l.sender)
    let d := kindOf (hostAt v)
    let m : Mode := if delivers s d (hostAt v) then .deliver else .keep
    let base : LinkSpec Lbl := LinkSpec.mk l.sender v l.session false (Lbl.mk s d m)
    if s == .e00 then
      [base, LinkSpec.mk l.sender v l.session true (Lbl.mk s d .keepMain)]
    else [base]

def table : LinkTable Lbl where
  net := some dst
  cfg := configAt snapshot
  links := (List.range network.size).flatMap linksOf
  Pre := Pre
  Post := Post
  Err := Err

end FatTree.Open.K20.Sol
