import experiments.fattree.runs.trial.Compute
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures

/-!
# Checks computed on the fat tree

Boolean checks on the network and on the computed route sets `Ucomp`, each of which a lemma in
`Proof.lean` turns into a fact. `allChecks` gathers them so that `Ucomp` is computed once.
-/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model

/-- The index of `edge0_0`, which originates the destination. -/
def e00 : Nat := 300

/-- The routes of `U` as a function of the router's index. -/
def Uof (U : Array (Array Route)) (i : Nat) : Array Route := U.getD i #[]

/-! ## The block is closed -/

def cBlock (U : Nat → Array Route) : Bool :=
  N.routers.all fun r => N.blockRouterCheck blk U (fun _ _ => #[]) r

def cIndex : Bool := (List.range N.size).all fun i => N.routers[i]!.index == i

/-- The import policy of an external session starts by refusing a prefix list that has the
destination. -/
def wanRejectsB (c : Configuration) (s : Bgp.Session) : Bool :=
  match s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
  | some P =>
    match P.statements.toList with
    | [.ifThen (.matchPrefixSet (.named n)) ts _] =>
      match ts.toList with
      | [.traceable inner] =>
        match inner.toList with
        | [.static .returnFalse] =>
          match c.routeFilterLists.find? n with
          | some l => l.permits FatTree.dst
          | none => false
        | _ => false
      | _ => false
    | _ => false
  | none => false

def cWan : Bool := N.routers.all fun r => r.externalPeers.all fun e => wanRejectsB r.config e.2

/-! ## The routers are simple -/

def simpleB (r : Router) : Bool :=
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospf.isNone && r.isis.isNone

def adminB (r : Router) : Bool :=
  r.config.keepsAdmin && r.announcements.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.externalPeers.all (fun e => decide (1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2))) &&
  r.bgpLinks.all (fun l => decide (1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)))

def linksB (r : Router) : Bool :=
  r.bgpLinks.all fun l => l.sender != r.index && !l.session.reverse.additionalPaths &&
    decide (l.sender < N.size)

def cRouters : Bool :=
  N.routers.all fun r => simpleB r && adminB r && r.base.all (!·.nonForwarding) && linksB r

/-! ## Valley-free routes -/

def upDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin N.size) (r : Route) : Bool :=
  match FatTree.pathTiers N i r with
  | some l => upDownB l
  | none => false

def cVF (U : Nat → Array Route) : Bool :=
  (List.finRange N.size).all fun i => (U i).all fun r => !blk r.network || vfB i r

/-! ## Routes for the destination elsewhere than at `edge0_0` -/

def cNR (U : Nat → Array Route) : Bool :=
  (List.range N.size).all fun i => i == e00 ||
    ((U i).all (fun r => !blk r.network || !r.nonRouting) &&
      N.routers[i]!.base.all (fun y => !blk y.network))

/-! ## `edge0_0` -/

def bgpProtoB (x : Route) : Bool := x.protocol == .bgp || x.protocol == .ibgp

def origB (r : Router) (C : Route) : Bool :=
  match r.bgp with
  | some p => (bgpOrigination r.config p).any fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol =>
      match Bgp.redistribute r.config p pol mech C with
      | .ok (some o) => blk o.network
      | _ => false
    | none => false
  | none => false

def cE00 (U : Nat → Array Route) : Bool :=
  let r := N.routers[e00]!
  decide (e00 < N.size) && r.config.exportBgpFromBgpRib &&
  (U e00).all (fun x => !blk x.network || !bgpProtoB x || x.bgp.map (·.receivedFrom) == some .self) &&
  match (r.base.filter (blk ·.network)).toList with
  | [C] => C.admin == 0 && C.metric == 0 && !C.nonRouting && origB r C
  | _ => false

/-! ## Spreading over sessions -/

def resolvesB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate || r.base.any fun C =>
      C.admin == 0 && C.metric == 0 && !C.nonRouting && C.network == Prefix.make nh C.network.len
  | _ => true

def sendOKB (U : Nat → Array Route) (v : Nat) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | some k => (U l.sender).all fun x => !blk x.network || !bgpProtoB x ||
    match Bgp.exportRoute k.config l.session.reverse x with
    | .ok (some e) =>
      match Bgp.importRoute N.routers[v]!.config l.session e with
      | .ok (some z) => resolvesB N.routers[v]! z
      | _ => false
    | _ => false
  | none => false

def linkOKB (U : Nat → Array Route) (u v : Nat) : Bool :=
  decide (v < N.size) && v != e00 && N.routers[v]!.bgpLinks.any fun l => l.sender == u && sendOKB U v l

/-- The links of a path, given by its routers: each router sends to the next. -/
def pathLinks : List Nat → List (Nat × Nat)
  | u :: v :: rest => (u, v) :: pathLinks (v :: rest)
  | _ => []

def disjB (P Q : List Nat) : Bool :=
  (pathLinks P).all fun (a, b) => (pathLinks Q).all fun (c, d) => !((a == c && b == d) || (a == d && b == c))

/-- The index of the router with hostname `h`, or the number of routers if there is none. -/
def idx (h : String) : Nat := ((N.find? h).map (·.val)).getD N.size

/-- Ten link-disjoint paths from `edge0_0` to the edge router `j`. -/
def pathsOf (j : Nat) : List (List Nat) :=
  let h := (N.routers[j]!).config.hostname
  match ((h.drop 4).toString.splitOn "_").map String.toNat? with
  | [some p, some x] =>
    (List.range 10).map fun g =>
      if p == 0 then [e00, idx s!"aggr0_{g}", idx s!"edge0_{x}"]
      else [e00, idx s!"aggr0_{g}", idx s!"core{10 * g}", idx s!"aggr{p}_{g}", idx s!"edge{p}_{x}"]
  | _ => []

def isEdgeB (j : Fin N.size) : Bool := FatTree.tier (FatTree.hostOf N j) == some 0

def pathOKB (U : Nat → Array Route) (j : Nat) (P : List Nat) : Bool :=
  P.head? == some e00 && P.getLast? == some j && P.all (· < N.size) &&
    (pathLinks P).all fun (u, v) => linkOKB U u v

def cPaths (U : Nat → Array Route) : Bool :=
  (List.finRange N.size).all fun j => !isEdgeB j || j.val == e00 ||
    (let ps := pathsOf j.val
     ps.length == 10 && ps.all (pathOKB U j.val) && decide (ps.Pairwise fun P Q => disjB P Q))

/-! ## All checks -/

def allChecksOf (U : Nat → Array Route) : Bool :=
  N.stepCheck && cIndex && cWan && cRouters && cBlock U && cVF U && cNR U && cE00 U && cPaths U

def allChecks (U : Array (Array Route)) : Bool := allChecksOf (Uof U)

/-- All the checks pass (computed by the interpreter). -/
theorem allChecks_ok : allChecks Ucomp = true := by native_decide

end FatTree.Open.K20.Trial
