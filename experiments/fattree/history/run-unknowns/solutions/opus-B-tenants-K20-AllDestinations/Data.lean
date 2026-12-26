import experiments.fattree.spec.tenants.k20.Model
import experiments.fattree.spec.Properties.Reach
import LeanBatfishLib
import experiments.fattree.runs.trial.Basic

/-!
# Computed data for one destination

For the server subnet `d` of an edge router, the routes each router may hold for `d`
(`routesFor`), computed as the closure of what the block checks of `Blocks.lean` require.
-/

namespace FatTree.Tenants.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

/-- The test on prefixes for destination `d`. -/
def blk (d : Prefix) (q : Prefix) : Bool := q == d

/-- For each router, the links on which other routers receive from it. -/
def outLinks (N : Network) : Array (Array (Nat × BgpLink)) := Id.run do
  let mut outs : Array (Array (Nat × BgpLink)) := Array.replicate N.size #[]
  for r in N.routers do
    for l in r.bgpLinks do
      outs := outs.modify l.sender (·.push (r.index, l))
  return outs

/-- The routes that route `x` held by router `k` gives router `r` over link `l`. -/
def sendsOver (N : Network) (k r : Router) (l : BgpLink) (x : Route) : Array Route := Id.run do
  let s := l.session.reverse
  let mut out := #[]
  match Bgp.exportRoute k.config s x with
  | .ok (some y) => match Bgp.importRoute r.config l.session y with
    | .ok (some z) => out := out.push z
    | _ => pure ()
  | _ => pure ()
  if !x.isBgpRoute then
    match Bgp.exportMainRibRoute k.config s x (fun g =>
        (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
          gr.attributePolicy.bind k.config.routingPolicies.find?) with
    | .ok (some y) => match Bgp.importRoute r.config l.session y with
      | .ok (some z) => out := out.push z
      | _ => pure ()
    | _ => pure ()
  return out

/-- The routes router `r` originates from route `x` of its main RIB. -/
def originates (r : Router) (x : Route) : Array Route := Id.run do
  let mut out := #[]
  match r.bgp with
  | some p =>
    for (name, mech) in bgpOrigination r.config p do
      match name.bind r.config.routingPolicies.find? with
      | some pol => match Bgp.redistribute r.config p pol mech x with
        | .ok (some y) => out := out.push y
        | _ => pure ()
      | none => pure ()
  | none => pure ()
  return out

/-- The closure, by a worklist. -/
def closure (N : Network) (d : Prefix) (fuel : Nat := 1000000) : Array (Array Route) := Id.run do
  let outs := outLinks N
  let mut U : Array (Array Route) := N.routers.map fun r => r.base.filter (blk d ·.network)
  let mut work : Array (Nat × Route) := #[]
  for r in N.routers do
    for x in U[r.index]! do work := work.push (r.index, x)
  let mut i := 0
  for _ in [0:fuel] do
    if work.size ≤ i then break
    let (k, x) := work[i]!
    i := i + 1
    let kr := N.routers[k]!
    let mut news : Array (Nat × Route) := (originates kr x).map (k, ·)
    for (ri, l) in outs[k]! do
      for z in sendsOver N kr N.routers[ri]! l x do news := news.push (ri, z)
    for (j, z) in news do
      if blk d z.network && !U[j]!.contains z then
        U := U.modify j (·.push z)
        work := work.push (j, z)
  return U


attribute [local irreducible] FatTree.Tenants.K20.network

/-- The data of one destination. -/
structure Dest where
  d : Prefix
  o : Nat
  conn : Route
  U : Array (Array Route)
  edges : List (IndexedCBGraph.Edge network.size Nat)

def Dest.Uf (D : Dest) (i : Nat) : Array Route := D.U.getD i #[]

/-- The predicates: 0, a best route for `d` that the router sends; 1, the router's main RIB
resolves its BGP neighbors; 2 (the origin), its connected route for `d` is in its main RIB. -/
def Dest.roots (D : Dest) : List (IndexedCBGraph.Root network.size Nat) :=
  (List.finRange network.size).map (fun v => { router := v, concl := 1 }) ++
    (if h : D.o < network.size then
      [{ router := ⟨D.o, h⟩, concl := 2 }, { router := ⟨D.o, h⟩, own := [2], concl := 0 }] else [])

def liveB (D : Dest) (k r : Router) (l : BgpLink) : Bool :=
  (D.Uf k.index).all fun x => !blk D.d x.network || !x.bgp.isSome ||
    match Bgp.exportRoute k.config l.session.reverse x with
    | .ok (some e) => match Bgp.importRoute r.config l.session e with
      | .ok (some z) => (match z.nextHop with | .ip nh => nh == l.session.remoteIp | _ => true)
      | _ => false
    | _ => false

def edgeOkB (D : Dest) (e : IndexedCBGraph.Edge network.size Nat) : Bool :=
  e.prem == 0 && e.concl == 0 && e.own == [1] && e.src != e.dst && e.dst.val != D.o &&
  (network.routers[e.dst.val]'e.dst.isLt).bgpLinks.any fun l =>
    l.sender == e.src.val &&
      liveB D (network.routers[e.src.val]'e.src.isLt) (network.routers[e.dst.val]'e.dst.isLt) l

def Dest.U' (D : Dest) : Array Route := (D.Uf D.o).filter (· != D.conn)

def originB (D : Dest) : Bool :=
  if hlt : D.o < network.size then
  let r := network.routers[D.o]'hlt
  let b := blk D.d
  r.base.contains D.conn && D.conn.network == D.d && !D.conn.nonRouting &&
  r.base.all (fun y => y.network != D.d || y == D.conn) &&
  (D.Uf D.o).all (fun x => !b x.network || x == D.conn ||
    (x.nonRouting && x.bgp.map (·.receivedFrom) == some .self)) &&
  (match r.bgp with
    | some p =>
      (bgpOrigination r.config p).all (fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => inU b (D.Uf D.o) fun x => fitsOpt b D.U' (Bgp.redistribute r.config p pol mech x)
        | none => true) &&
      (bgpOrigination r.config p).any (fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech D.conn with
          | .ok (some _) => true
          | _ => false
        | none => false)
    | none => false) &&
  r.bgpLinks.all fun l => match network.routers[l.sender]? with
    | some k => inU b (D.Uf l.sender) (sendFitsB b D.U' k l.session.reverse r.config l.session)
    | none => false
  else false

def othersB (D : Dest) : Bool :=
  (List.finRange network.size).all fun v => v.val == D.o || (
    let u := D.Uf v.val
    (network.routers[v.val]'v.isLt).base.all (outsideB (blk D.d) ·.network) &&
    u.all fun x => !blk D.d x.network ||
      (x.bgp.isSome && !x.nonRouting && Rib.mainPreference x == Rib.mainPreference u[0]!))

def isEdgeB (i : Fin network.size) : Bool := tier (hostOf network i) == some 0

def targets : List (Fin network.size) := (List.finRange network.size).filter isEdgeB

def Dest.ok (D : Dest) : Bool :=
  (network.routers.all fun r => network.blockRouterCheck (blk D.d) D.Uf (fun _ _ => #[]) r) &&
  originB D && othersB D && D.edges.all (edgeOkB D) &&
  let S := IndexedCBGraph.Search.make D.roots D.edges
  targets.all fun v => IndexedCBGraph.chainsOk D.roots D.edges 0 v 0 (S.findChains 1 v 0)

/-! ## Computing the data -/

def mkEdge (a b : Nat) : Option (IndexedCBGraph.Edge network.size Nat) :=
  if h : a < network.size ∧ b < network.size then
    some { src := ⟨a, h.1⟩, prem := 0, dst := ⟨b, h.2⟩, own := [1], concl := 0 }
  else none

/-- A tree of CB-edges from the origin, along links that pass `liveB`. -/
def treeEdges (D : Dest) : List (IndexedCBGraph.Edge network.size Nat) := Id.run do
  let outs := outLinks network
  let mut reached : Array Bool := (Array.replicate network.size false).set! D.o true
  let mut queue : Array Nat := #[D.o]
  let mut out : Array (IndexedCBGraph.Edge network.size Nat) := #[]
  let mut i := 0
  for _ in [0:network.size + 1] do
    if queue.size ≤ i then break
    let k := queue[i]!
    i := i + 1
    for (ri, l) in outs[k]! do
      if !reached[ri]! && ri != D.o && liveB D network.routers[k]! network.routers[ri]! l then
        match mkEdge k ri with
        | some e => out := out.push e; reached := reached.set! ri true; queue := queue.push ri
        | none => pure ()
  return out.toList

def originOf (p x : Nat) : Nat :=
  match network.find? s!"edge{p}_{x}" with
  | some i => i.val
  | none => 0

def mkDest (p x : Nat) : Dest :=
  let d := serverSubnet p x
  let o := originOf p x
  let conn := ((network.routers[o]?.bind fun r => r.base.find? (·.network == d))).getD default
  let D0 : Dest := { d, o, conn, U := closure network d, edges := [] }
  { D0 with edges := treeEdges D0 }

end FatTree.Tenants.K20.Trial
