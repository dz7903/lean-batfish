import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import experiments.fattree.runs.trial.AttrFrame

/-!
# Facts about the fat tree, checked by computation

Tables (distances to `edge0_0`, tiers, tier sequences of shortest paths, chains of links) and
Boolean checks on the network, proved by `native_decide`.
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model

/-- The index of `edge0_0`. -/
def o : Nat := 108

/-- Router `i`. -/
def R (i : Nat) : Router := network.routers[i]!

def links (i : Nat) : Array BgpLink := (R i).bgpLinks

/-- The AS of router `j`. -/
def asn (j : Nat) : Nat := ((R j).bgpLinks[0]!).session.localAs

def nR : Nat := network.size

def distStep (d : Array Nat) : Array Nat :=
  (List.range nR).toArray.map fun i =>
    (links i).foldl (fun m l => min m (d[l.sender]! + 1)) d[i]!

/-- Distances to `edge0_0` in the session graph. -/
def distTab : Array Nat :=
  Nat.repeat distStep 12 ((List.range nR).toArray.map fun i => if i == o then 0 else 1000)

def dist (i : Nat) : Nat := distTab[i]!

def tierTab : Array Nat := (List.range nR).toArray.map fun i => (tier (R i).config.hostname).getD 9

def tierv (i : Nat) : Nat := tierTab[i]!

/-- The predecessors of `i` on shortest paths. -/
def preds (i : Nat) : List Nat :=
  (links i).toList.filterMap fun l => if dist l.sender + 1 == dist i then some l.sender else none

def seqStep (s : Array (List Nat)) : Array (List Nat) :=
  (List.range nR).toArray.map fun i =>
    if i == o then [] else
    match preds i with
    | j :: _ => s[j]! ++ [tierv j]
    | [] => []

/-- The tiers of a shortest path from `edge0_0` to `i`, without `i`. -/
def seqTab : Array (List Nat) := Nat.repeat seqStep 12 ((List.range nR).toArray.map fun _ => [])

def seqT (i : Nat) : List Nat := seqTab[i]!

def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

/-! ## Chains -/

def pathFrom : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, v => if v == o then [o] else
    match preds v with
    | j :: _ => pathFrom fuel j ++ [v]
    | [] => []

def chainsFor (e : Nat) : List (List Nat) :=
  if e == o then List.replicate 6 [o] else (preds e).map fun j => pathFrom 10 j ++ [e]

/-- Consecutive routers of a chain are linked, the later one reading the earlier, and the
distance grows by one. -/
def chainOK : List Nat → Bool
  | u :: v :: rest =>
    (links v).any (fun l => l.sender == u) && dist u + 1 == dist v && chainOK (v :: rest)
  | _ => true

def pairs : List Nat → List (Nat × Nat)
  | u :: v :: rest => (u, v) :: pairs (v :: rest)
  | _ => []

def sameLink (a b : Nat × Nat) : Bool := (a.1 == b.1 && a.2 == b.2) || (a.1 == b.2 && a.2 == b.1)

def disjointB (c d : List Nat) : Bool := (pairs c).all fun a => (pairs d).all fun b => !sameLink a b

def pairwiseDisjointB : List (List Nat) → Bool
  | [] => true
  | c :: cs => cs.all (disjointB c) && pairwiseDisjointB cs

def chainsCheck (e : Nat) : Bool :=
  let cs := chainsFor e
  decide (6 ≤ cs.length) && pairwiseDisjointB cs &&
    cs.all fun c => c.head? == some o && c.getLast? == some e && chainOK c

/-! ## Checks -/

def dstB (n : Prefix) : Bool := n == FatTree.dst

def baseZero (r : Router) (c : Route) : Bool :=
  c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding

/-- Router `i` has a base route of key `(0, 0)` covering `ip`. -/
def coversB (r : Router) (ip : Ip) : Bool :=
  r.base.any fun c => baseZero r c && (List.range 33).any fun len =>
    if h : len < 33 then c.network == Prefix.make ip ⟨len, h⟩ else false

/-- The export policy of `c` for session `s` accepts everything and changes nothing. -/
def exportShape (c : Configuration) (s : Bgp.Session) : Bool :=
  match c.routingPolicies.find? s.localEnd.af.exportPolicy with
  | some P =>
    match P.statements.toList with
    | [.ifThen (.call n) ts fs] =>
      (match ts.toList, fs.toList with
        | [.static .exitAccept], [.static .exitReject] => true
        | _, _ => false) &&
      (match c.routingPolicies.find? n with
        | some Q => match Q.statements.toList with
          | [.static .returnTrue] => true
          | _ => false
        | none => false)
    | _ => false
  | none => false

def linkCheck (i : Nat) (l : BgpLink) : Bool :=
  let s := l.session
  let s' := s.reverse
  let caps := s'.localEnd.af.capabilities
  decide (l.sender < nR) && l.sender != i && s.localAs == asn i && s.remoteAs == asn l.sender &&
  s.isEbgp && s.localEnd.af.importPolicy.isNone &&
  decide (dist i ≤ dist l.sender + 1) &&
  (dist l.sender + 1 != dist i || seqT i == seqT l.sender ++ [tierv l.sender]) &&
  exportShape (R l.sender).config s' && !caps.sendCommunity && !caps.sendExtendedCommunity &&
  s'.advertiseInactive && caps.allowRemoteAsOut == .always && !s'.additionalPaths &&
  s'.localEnd.peer.generatedRoutes.isEmpty && coversB (R i) s.remoteIp &&
  (links i).all fun l' => l'.session.remoteIp != s.remoteIp || l'.sender == l.sender

/-- The redistribution policy of `c` accepts no route for the destination. -/
def noDstRedist (c : Configuration) (p : BgpProcess) : Bool :=
  match p.redistributionPolicy.bind c.routingPolicies.find? with
  | some P =>
    let a := Policy.accCall c policyFuel P
    a.safe && match a.accepted with
      | some rs => rs.all fun r => !r.mem FatTree.dst
      | none => false
  | none => true

def routerCheck (i : Nat) : Bool :=
  let r := R i
  r.index == i && r.bgpLinks.size > 0 && r.config.exportBgpFromBgpRib && r.config.keepsAttr &&
  r.announcements.isEmpty && r.externalPeers.isEmpty && r.addPathSessions.isEmpty &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospf.isNone && r.isis.isNone &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !p.multipathEbgp && !p.multipathIbgp &&
        p.independentNetworkPolicy.isNone && (i == o || noDstRedist r.config p)
    | none => false) &&
  (i == o || r.base.all fun c => !dstB c.network) &&
  tier r.config.hostname == some (tierv i) &&
  (i != o || (seqT i == [] && dist i == 0)) &&
  (tierv i != 0 || (upThenDownB (seqT i ++ [0]) && chainsCheck i)) &&
  r.bgpLinks.all (linkCheck i)

def allRouters : Bool := (List.range nR).all routerCheck

def asnInjective : Bool :=
  (List.range nR).all fun i => (List.range nR).all fun j => asn i != asn j || i == j

def tierOfAsCheck : Bool :=
  (List.finRange network.size).all fun i => FatTree.tierOfAs network (asn i.val) == some (tierv i.val)

/-- `edge0_0` redistributes its server subnet: its base route for the destination, of key
`(0, 0)`, passes its redistribution policy. -/
def originCheckAt (r : Router) : Bool :=
  match r.bgp with
  | some p =>
    match p.redistributionPolicy.bind r.config.routingPolicies.find? with
    | some P => r.base.any fun c => dstB c.network && baseZero r c &&
        match Bgp.redistribute r.config p P .redistribute c with
        | .ok (some _) => true
        | _ => false
    | none => false
  | none => false

def originCheck : Bool := originCheckAt (R o)

end FatTree.Plain.K12.Sol
