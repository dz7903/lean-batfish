import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ValleyFree
import LeanBatfishLib
import experiments.fattree.runs.trial.Generic

/-!
# Computed data for the CB-graph proof of `valley_free` (4 pods, policy `irregular`)

The routes each router may ever hold for the destination (`U`), the routes it selects once
converged (`G`), and the CB-graph's roots and edges, computed on the network.
-/

namespace FatTree.Irregular.K4.Sol

open LeanBatfish LeanBatfish.Model

/-- The block of the destination. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

def pushNew (acc : Array Route) (z : Route) : Array Route :=
  if acc.contains z then acc else acc.push z

def addOpt (acc : Array Route) : EvalM (Option Route) → Array Route
  | .ok (some z) => if blk z.network then pushNew acc z else acc
  | _ => acc

/-- What router `r` may get from `x`, a route its neighbor `k` holds, over link `l`. -/
def recvOne (r k : Router) (l : BgpLink) (acc : Array Route) (x : Route) : Array Route :=
  let s := l.session.reverse
  let imp (e : EvalM (Option Route)) (acc : Array Route) : Array Route := match e with
    | .ok (some y) => addOpt acc (Bgp.importRoute r.config l.session y)
    | _ => acc
  let acc := imp (Bgp.exportRoute k.config s x) acc
  if x.isBgpRoute then acc else
    imp (Bgp.exportMainRibRoute k.config s x fun g =>
      (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
        gr.attributePolicy.bind k.config.routingPolicies.find?) acc

/-- One round of the closure at router `r`. -/
def grow1 (U : Nat → Array Route) (r : Router) : Array Route := Id.run do
  let mut acc := U r.index
  for x in r.base do
    if blk x.network then acc := pushNew acc x
  if let some p := r.bgp then
    for (name, mech) in bgpOrigination r.config p do
      if let some pol := name.bind r.config.routingPolicies.find? then
        for x in U r.index do
          if blk x.network then acc := addOpt acc (Bgp.redistribute r.config p pol mech x)
  for l in r.bgpLinks do
    if let some k := network.routers[l.sender]? then
      for x in U l.sender do
        if blk x.network then acc := recvOne r k l acc x
  return acc

def roundU (U : Array (Array Route)) : Array (Array Route) :=
  network.routers.map fun r => grow1 (fun i => U.getD i #[]) r

def iterU : Nat → Array (Array Route)
  | 0 => Array.replicate network.size #[]
  | n + 1 => roundU (iterU n)

/-- The routes each router may hold for the destination. -/
def U1arr : Array (Array Route) := iterU 8

def U1 (i : Nat) : Array Route := U1arr.getD i #[]

/-- The link subnets: networks of the connected routes with a length of 31. -/
def linkNets : Array Prefix :=
  network.routers.foldl (init := #[]) fun acc r =>
    r.base.foldl (init := acc) fun acc x =>
      if x.protocol == .connected && x.network.len.val == 31 && !acc.contains x.network then
        acc.push x.network else acc

def blk2 (p : Prefix) : Bool := linkNets.contains p

def addOpt2 (acc : Array Route) : EvalM (Option Route) → Array Route
  | .ok (some z) => if blk2 z.network then pushNew acc z else acc
  | _ => acc

def recvOne2 (r k : Router) (l : BgpLink) (acc : Array Route) (x : Route) : Array Route :=
  let s := l.session.reverse
  let imp (e : EvalM (Option Route)) (acc : Array Route) : Array Route := match e with
    | .ok (some y) => addOpt2 acc (Bgp.importRoute r.config l.session y)
    | _ => acc
  let acc := imp (Bgp.exportRoute k.config s x) acc
  if x.isBgpRoute then acc else
    imp (Bgp.exportMainRibRoute k.config s x fun g =>
      (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
        gr.attributePolicy.bind k.config.routingPolicies.find?) acc

def grow2 (U : Nat → Array Route) (r : Router) : Array Route := Id.run do
  let mut acc := U r.index
  for x in r.base do
    if blk2 x.network then acc := pushNew acc x
  if let some p := r.bgp then
    for (name, mech) in bgpOrigination r.config p do
      if let some pol := name.bind r.config.routingPolicies.find? then
        for x in U r.index do
          if blk2 x.network then acc := addOpt2 acc (Bgp.redistribute r.config p pol mech x)
  for l in r.bgpLinks do
    if let some k := network.routers[l.sender]? then
      for x in U l.sender do
        if blk2 x.network then acc := recvOne2 r k l acc x
  return acc

def iterU2 : Nat → Array (Array Route)
  | 0 => Array.replicate network.size #[]
  | n + 1 => let U := iterU2 n; network.routers.map fun r => grow2 (fun i => U.getD i #[]) r

def U2arr : Array (Array Route) := iterU2 8

def U2 (i : Nat) : Array Route := U2arr.getD i #[]

/-- Comparison on weight, local preference, aggregates and AS-path length. -/
def classCmp (a b : Route) : Int :=
  let la := a.bgp.getD {}
  let ra := b.bgp.getD {}
  ([Bgp.cmpHigher la.weight ra.weight, Bgp.cmpHigher la.localPreference ra.localPreference,
    Bgp.cmpHigher (Bgp.aggregatePreference a.protocol) (Bgp.aggregatePreference b.protocol),
    Bgp.cmpLower la.asPath.length ra.asPath.length].find? (· != 0)).getD 0

/-- The routes for the destination that a converged router selects among. -/
def Garr : Array (Array Route) :=
  U1arr.map fun us =>
    let ds := us.filter (·.network == FatTree.dst)
    ds.filter fun s => ds.all fun c => !(classCmp c s > 0)

def G (i : Nat) : Array Route := Garr.getD i #[]

/-! ## Checks on the computed data -/

/-- The index of `edge0_0`, the origin. -/
def origin : Nat := 12

def len31 : Fin 33 := ⟨31, by decide⟩

/-- The connected route of router `v` for the link subnet of `nh`. -/
def conn31 (v : Nat) (nh : Ip) : Option Route :=
  (network.routers.getD v default).base.find? fun cr =>
    cr.network == Prefix.make nh len31 && !cr.nonRouting && blk2 cr.network

/-- The neighbor addresses whose link subnet router `v` has a connected route for. -/
def connIps (v : Nat) : Array Ip :=
  (network.routers.getD v default).bgpLinks.filterMap fun l =>
    if (conn31 v l.session.remoteIp).isSome then some l.session.remoteIp else none

/-- What `y` resolves to: as `resolvedIn`, with the addresses of `connIps`. -/
def nhOk (v : Nat) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => (connIps v).contains nh
  | _ => true

/-- The CB-edge over link `l` into router `v` holds: whatever `l.sender` selects in `G`, `v`
receives a route whose source only gives routes of `G v`, with a next hop it resolves. -/
def edgeB (v : Nat) (l : BgpLink) : Bool :=
  match network.routers[l.sender]? with
  | none => false
  | some k => (G l.sender).all fun x =>
    match Bgp.exportRoute k.config l.session.reverse x with
    | .ok (some y) =>
      match Bgp.importRoute (network.routers.getD v default).config l.session y with
      | .ok (some z) => z.network == FatTree.dst && nhOk v z && (U1 v).all fun y' => sourceKey y' != sourceKey z || (G v).contains y'
      | _ => false
    | _ => false

/-- `comparePreference` is `prefCmp` on `a` and `b`. -/
def hlocB (st : Bgp.RibSettings) (a b : Route) : Bool :=
  !(st.localOriginationTieBreaker != .noPreference &&
      (a.bgp.getD {}).originMechanism != (b.bgp.getD {}).originMechanism &&
      (a.bgp.getD {}).isTrackableLocal && (b.bgp.getD {}).isTrackableLocal)

/-- The routes of `G v` beat the other routes of `U1 v` for the destination. -/
def domB (v : Nat) : Bool :=
  match (network.routers.getD v default).bgp with
  | none => false
  | some p =>
    let st := Bgp.ribSettings p
    (U1 v).all fun c => c.network != FatTree.dst || (G v).contains c ||
      (G v).all fun s => decide (Bgp.prefCmp c s < 0) && decide (Bgp.prefCmp s c > 0) &&
        hlocB st c s && hlocB st s c

inductive Idx where
  | conn | conn0 | sel
  deriving DecidableEq, Repr

open LeanBatfish.Theory.IndexedCBGraph in
def roots : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
  (if h : origin < network.size then
    [{ router := ⟨origin, h⟩, concl := .conn0 }, { router := ⟨origin, h⟩, own := [.conn0], concl := .sel }]
   else [])

open LeanBatfish.Theory.IndexedCBGraph in
def edges : List (Edge network.size Idx) :=
  (List.finRange network.size).flatMap fun v =>
    if v.val = origin then [] else
    (network.routers[v].bgpLinks.toList.filter (edgeB v ·)).filterMap fun l =>
      if h : l.sender < network.size then
        some { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
      else none

/-! ## The origin -/

/-- The connected route of `edge0_0` for the destination. -/
def c0 : Route := ((network.routers.getD origin default).base.find? (·.network == FatTree.dst)).getD default

/-- `edge0_0` redistributes `c0` through one of its origination policies. -/
def originB : Bool :=
  let r := network.routers.getD origin default
  match r.bgp with
  | none => false
  | some p => (bgpOrigination r.config p).any fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol => match Bgp.redistribute r.config p pol mech c0 with
      | .ok (some _) => true
      | _ => false
    | none => false

/-- What `edge0_0` originates from a route of `U1` for the destination has a source whose routes
in `U1` are all in `G`. -/
def origSrcB : Bool :=
  let r := network.routers.getD origin default
  match r.bgp with
  | none => false
  | some p => (U1 origin).all fun x => x.network != FatTree.dst ||
    (bgpOrigination r.config p).all fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => match Bgp.redistribute r.config p pol mech x with
        | .ok (some y0) => (U1 origin).all fun y => sourceKey y != sourceKey y0 || (G origin).contains y
        | _ => true
      | none => true

/-- Facts about `edge0_0` and `c0`. -/
def originFactsB : Bool :=
  (network.routers.getD origin default).base.contains c0 && c0.network == FatTree.dst &&
    !c0.nonRouting &&
    (U1 origin).all (fun m => m.network != FatTree.dst || m.nonRouting || m == c0) &&
    (G origin).all (fun r => r.bgp.map (·.receivedFrom) == some .self) && originB && origSrcB

/-- Facts about every router. -/
def routerFactsB : Bool :=
  (List.range network.size).all fun v =>
    let r := network.routers.getD v default
    r.index == v && r.bgp.isSome && r.config.exportBgpFromBgpRib &&
    (r.bgp.all fun p => !(Bgp.ribSettings p).multipath) &&
    r.bgpLinks.all (fun l => !l.session.reverse.additionalPaths && decide (l.sender < network.size)) &&
    (U2 v).all (fun m => !m.nonForwarding) && domB v &&
    (v == origin || (r.base.all (outsideB blk ·.network) && (G v).all (fun m => !m.nonRouting)))

/-- Every route of `U1` for the destination is valley-free. -/
def valleyAllB : Bool :=
  (List.finRange network.size).all fun i => (U1 i.val).all fun r => r.network != FatTree.dst ||
    match FatTree.pathTiers network i r with
    | some l => FatTree.upThenDownB l
    | none => false

end FatTree.Irregular.K4.Sol
