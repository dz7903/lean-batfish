import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Wan

/-!
# Computed facts about the fat tree with 4 pods under `open`

The routes any router may hold for the destination (`U`, a closure computed by iteration), and
the checks the proof evaluates.
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree

abbrev N : Network := FatTree.Open.K4.network

/-- The block of the destination. -/
def blk (p : Prefix) : Bool := p == dst

def optR : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

/-- The generated-route attribute policy, as `sendFitsB` uses it. -/
def attrPol (k : Router) (g : Route) : Option RoutingPolicy :=
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- One round of the closure. -/
def roundU (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.mapIdx fun i r =>
  let Ui := (U.getD i #[]).filter (blk ·.network)
  let base := r.base.filter (blk ·.network)
  let redist := match r.bgp with
    | some p => (bgpOrigination r.config p).foldl
        (fun (acc : Array Route) (nm : Option String × OriginMechanism) =>
          match nm.1.bind r.config.routingPolicies.find? with
          | some pol => acc ++ Ui.flatMap (fun x => optR (Bgp.redistribute r.config p pol nm.2 x))
          | none => acc) #[]
    | none => #[]
  let recv := r.bgpLinks.foldl (fun acc l => match N.routers[l.sender]? with
    | some k =>
      let s := l.session.reverse
      acc ++ ((U.getD l.sender #[]).filter (blk ·.network)).flatMap (fun x =>
        (optR (Bgp.exportRoute k.config s x) ++
          (if x.isBgpRoute then #[] else optR (Bgp.exportMainRibRoute k.config s x (attrPol k)))).flatMap
          fun e => optR (Bgp.importRoute r.config l.session e))
    | none => acc) #[]
  dedup (U.getD i #[] ++ base ++ redist.filter (blk ·.network) ++ recv)

def iterU : Nat → Array (Array Route)
  | 0 => N.routers.map fun _ => #[]
  | n + 1 => roundU (iterU n)

def UA : Array (Array Route) := iterU 7

/-- The routes router `i` may hold for the destination. -/
def U (i : Nat) : Array Route := UA.getD i #[]

/-- The routes router `i` may hold for the destination that are BGP routes. -/
def W (i : Nat) : Array Route := (U i).filter (·.bgp.isSome)

/-! ## Checks -/

def e00 : Nat := 12

def indexCheck : Bool := (List.finRange N.size).all fun i => N.routers[i].index == i.val

def linkCheck : Bool := (List.finRange N.size).all fun i => N.routers[i].bgp.isSome &&
  N.routers[i].bgpLinks.all fun l => l.sender < N.size && l.sender != i.val

def blockCheck : Bool := N.routers.all (N.blockRouterCheck blk U (fun _ _ => #[]))

def fwdCheck : Bool := N.routers.all fwdRouterB

def wanCheck : Bool := N.routers.all fun r => r.externalPeers.all fun e =>
  match e.2.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
  | some pol => firstDenies r.config pol dst
  | none => false

def multipathCheck : Bool := N.routers.all fun r => match r.bgp with
  | some p => !(Bgp.ribSettings p).multipath
  | none => true

/-- Every BGP neighbor's address is on a connected subnet of the router. -/
def postCheck : Bool := N.routers.all fun r => r.bgpLinks.all fun l => r.base.any fun b =>
  !b.nonRouting && b.network == Prefix.make l.session.remoteIp b.network.len

/-- Every route the sender may hold for the destination, exported over the link, is imported
by the receiver, for the destination and with the sender as next hop. -/
def hopCheck (r : Router) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | some k =>
    k.bgp.isSome && !l.session.reverse.additionalPaths &&
    (W l.sender).all fun x => !blk x.network ||
      match Bgp.exportRoute k.config l.session.reverse x with
      | .ok (some e) => match Bgp.importRoute r.config l.session e with
        | .ok (some z) => z.network == dst && z.nextHop == .ip l.session.remoteIp
        | _ => false
      | _ => false
  | none => false

/-- Routers other than `edge0_0`: no base route for the destination, and every route they
may hold for it is a routing route. -/
def otherCheck : Bool := (List.finRange N.size).all fun i => i.val == e00 ||
  (N.routers[i].base.all (fun b => !blk b.network) && (U i).all fun x => !blk x.network || (!x.nonRouting && x.bgp.isSome))

/-! ## Valley-free routes -/

def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin N.size) (r : Route) : Bool :=
  match pathTiers N i r with
  | some l => upThenDownB l
  | none => false

def vfCheck : Bool := (List.finRange N.size).all fun i => (U i).all fun r => !blk r.network || vfB i r

/-! ## Reach -/

def isEdgeB (i : Fin N.size) : Bool := tier (hostOf N i) == some 0

def reachStep (F : List (Fin N.size × Fin N.size)) (R : List (Fin N.size)) : List (Fin N.size) :=
  (List.finRange N.size).filter fun i => R.contains i ||
    (i.val != e00 && N.routers[i].bgpLinks.any fun l =>
      R.any (fun k => k.val == l.sender && !(bothWays N F).contains (k, i)) && hopCheck N.routers[i] l)

def reach (F : List (Fin N.size × Fin N.size)) : Nat → List (Fin N.size)
  | 0 => (List.finRange N.size).filter (·.val == e00)
  | n + 1 => reachStep F (reach F n)

def reachOK (F : List (Fin N.size × Fin N.size)) : Bool :=
  (List.finRange N.size).all fun i => !isEdgeB i || (reach F 4).contains i

def reachCheck : Bool := reachOK [] &&
  (List.finRange N.size).all fun u => (List.finRange N.size).all fun v => u == v || reachOK [(u, v)]

end FatTree.Open.K4.Trial

namespace FatTree.Open.K4.Trial
open LeanBatfish LeanBatfish.Model FatTree

def r00 : Router := N.routers.getD e00 default

/-- `edge0_0`: it has a routing base route for the destination; every routing route it may
hold for the destination is redistributed by its network statements; what it may select for
the destination is among `W e00`, and is advertised from the BGP RIB. -/
def rootCheck : Bool :=
  r00.index == e00 && r00.externalPeers.isEmpty && r00.announcements.isEmpty &&
  r00.base.any (fun b => blk b.network && !b.nonRouting) &&
  (match r00.bgp with
   | some p => p.aggregates.isEmpty &&
     (U e00).all (fun y => !blk y.network || y.nonRouting ||
       (bgpOrigination r00.config p).any fun (name, mech) =>
         match name.bind r00.config.routingPolicies.find? with
         | some pol => match Bgp.redistribute r00.config p pol mech y with
           | .ok (some z) => z.network == dst
           | _ => false
         | none => false) &&
     (bgpOrigination r00.config p).all (fun (name, mech) =>
       match name.bind r00.config.routingPolicies.find? with
       | some pol => inU blk (U e00) fun x => fitsOpt blk (W e00) (Bgp.redistribute r00.config p pol mech x)
       | none => true)
   | none => false) &&
  r00.bgpLinks.all (fun l => match N.routers[l.sender]? with
    | some k => !l.session.reverse.additionalPaths &&
        l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
        inU blk (U l.sender) (sendFitsB blk (W e00) k l.session.reverse r00.config l.session)
    | none => true) &&
  (W e00).all (fun x => !blk x.network || (r00.config.exportBgpFromBgpRib && x.bgp.map (·.receivedFrom) == some .self))

end FatTree.Open.K4.Trial

namespace FatTree.Open.K4.Trial

def allChecks : Bool :=
  N.stepCheck && indexCheck && linkCheck && blockCheck && fwdCheck && wanCheck && multipathCheck &&
    postCheck && otherCheck && vfCheck && rootCheck && reachCheck

end FatTree.Open.K4.Trial
