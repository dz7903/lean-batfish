import experiments.fattree.runs.trial.Defs

/-!
The links from cores to aggregation routers keep the edge routers' ASes off the path. The label
is the core's AS, so that it stays a literal in each class and the solver compares numbers, not
strings.
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

def specsP : List (LinkSpec Nat) :=
  (List.range 500).flatMap fun v => (network.routers[v]!.bgpLinks.toList.filterMap fun l =>
    if isDown l.sender v && role l.sender == 2 then
      some { sender := l.sender, receiver := v, session := l.session, label := l.session.remoteAs }
    else none)

def PreP (_ : Nat) (r : Route) : Prop := Rt CoreA r

def PostP (_ : Nat) (_ : Ip) (o : Option Route) : Prop :=
  ∀ z, o = some z → Rt (fun a => ∀ e ∈ edgeASes, Bgp.AsPath.containsAs a.asPath e = false) z

def tblPath : LinkTable Nat where
  net := none
  cfg := configAt snapshot
  links := specsP
  Pre := PreP
  Post := PostP
  Err := fun _ _ => True

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
link_classes tblPathOk : tblPath unfolding [PreP, PostP, Rt, CoreA, edgeASes,
  List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]

end FatTree.Exits.K20.Trial
