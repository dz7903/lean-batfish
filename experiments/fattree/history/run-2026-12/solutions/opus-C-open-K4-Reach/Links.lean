import experiments.fattree.runs.trial.Graph

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The BGP links of the network, labelled by the roles of sender and receiver. -/
def bgpLinkSpecs : List (LinkSpec (Nat × Nat)) :=
  (List.finRange network.size).flatMap fun v =>
    network.routers[v].bgpLinks.toList.map fun l =>
      { sender := l.sender, receiver := v.val, session := l.session, main := false,
        label := (role l.sender, role v.val) }

/-- What a link carries of the sender's BGP routes stays in the receiver's interface. -/
def keepTable : LinkTable (Nat × Nat) where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := bgpLinkSpecs
  Pre lab r := IfaceBgp lab.1 r
  Post lab _ o := ∀ z, o = some z → IfaceBgp lab.2 z
  Err _ _ := True

set_option crush.timeout 60 in
link_classes keepVc : keepTable unfolding [Iface, IfaceBgp, down]


/-- The links of `edge0_0`, for the main-RIB routes it would export directly (its connected
route for the destination, which has no BGP attributes). -/
def mainLinkSpecs : List (LinkSpec (Nat × Nat)) :=
  (bgpLinkSpecs.filter (·.sender == 12)).map fun l => { l with main := true }

def mainTable : LinkTable (Nat × Nat) where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := mainLinkSpecs
  Pre _ r := r.bgp = none ∧ r.generated = false
  Post lab _ o := ∀ z, o = some z → IfaceBgp lab.2 z
  Err _ _ := True

set_option crush.timeout 60 in
link_classes mainVc : mainTable unfolding [Iface, IfaceBgp, down]

/-- The links of the CB-graph's edges. -/
def deliverLinkSpecs : List (LinkSpec (Nat × Nat)) :=
  bgpLinkSpecs.filter fun l => upDown l.label.1 l.label.2

/-- Over a link of the CB-graph, the sender's routes get through, with the sender's address as
next hop. -/
def deliverTable : LinkTable (Nat × Nat) where
  net := some FatTree.dst
  cfg := configAt snapshot
  links := deliverLinkSpecs
  Pre lab r := IfaceBgp lab.1 r
  Post _ ip o := ∃ z, o = some z ∧ z.nextHop = .ip ip
  Err _ _ := False

set_option crush.timeout 60 in
link_classes deliverVc : deliverTable unfolding [Iface, IfaceBgp, down]

end FatTree.Open.K4.Trial
