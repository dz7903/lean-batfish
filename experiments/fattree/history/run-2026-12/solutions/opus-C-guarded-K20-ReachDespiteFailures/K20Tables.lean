import experiments.fattree.runs.trial.Iface
import experiments.fattree.spec.guarded.k20.Model

namespace FatTree.GuardedProof.K20
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged
open FatTree.Guarded.K20

def role (i : Nat) : Nat := roleOf (snapshot.configs[i]!).hostname

def linkSpecs (main : Bool) (keep : Nat → Bool) : List (LinkSpec Nat) :=
  (List.range network.size).flatMap fun v =>
    (network.routers[v]!.bgpLinks.toList.filterMap fun l =>
      let label := 10 * role l.sender + role v
      if keep label then
        some { sender := l.sender, receiver := v, session := l.session, main, label }
      else none)

def keepTable : LinkTable Nat where
  net := some dst
  cfg := configAt snapshot
  links := linkSpecs false fun _ => true
  Pre := Pre
  Post := KeepPost
  Err := KeepErr

def mainTable : LinkTable Nat where
  net := some dst
  cfg := configAt snapshot
  links := linkSpecs true fun label => label / 10 == 0
  Pre := MainPre
  Post := KeepPost
  Err := KeepErr

def giveTable : LinkTable Nat where
  net := some dst
  cfg := configAt snapshot
  links := linkSpecs false giveLabel
  Pre := Pre
  Post := GivePost
  Err := GiveErr

link_classes keep_ok : keepTable unfolding [Pre, down, KeepPost, KeepErr, P, R, P0, P1, P2, P3, P4, Clean,
  Route.asPath, Route.communities, Route.isBgpRoute, Option.map_some, Option.map_none,
  Option.getD_some, Option.getD_none, Option.isSome_some, Option.isSome_none, Bool.false_and,
  Bool.true_and, Bool.not_eq_true', Bool.and_eq_true, Nat.reduceDiv, Nat.reduceMod, Bool.or_true,
  Bool.true_or, Bool.or_false, Bool.false_or]

link_classes main_ok : mainTable unfolding [MainPre, down, KeepPost, KeepErr, P, R, P0, P1, P2, P3, P4, Clean,
  Route.asPath, Route.communities, Route.isBgpRoute, Option.map_some, Option.map_none,
  Option.getD_some, Option.getD_none, Option.isSome_some, Option.isSome_none, Bool.false_and,
  Bool.true_and, Bool.not_eq_true', Bool.and_eq_true, Nat.reduceDiv, Nat.reduceMod, Bool.or_true,
  Bool.true_or, Bool.or_false, Bool.false_or]

link_classes give_ok : giveTable unfolding [Pre, down, GivePost, GiveErr, P, P0, P1, P2, P3, P4, Clean,
  Route.asPath, Route.communities, Route.isBgpRoute, Option.map_some, Option.map_none,
  Option.getD_some, Option.getD_none, Option.isSome_some, Option.isSome_none, Bool.false_and,
  Bool.true_and, Bool.not_eq_true', Bool.and_eq_true, Nat.reduceDiv, Nat.reduceMod, Bool.or_true,
  Bool.true_or, Bool.or_false, Bool.false_or]

end FatTree.GuardedProof.K20
