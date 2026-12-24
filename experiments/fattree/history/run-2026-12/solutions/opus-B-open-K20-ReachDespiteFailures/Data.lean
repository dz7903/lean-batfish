import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures
import LeanBatfishLib

/-!
# Computed data for the proof

* `blk`: the block of networks, the destination only.
* `Utab`: for each router, the routes for the destination it may ever hold, computed as the
  closure of what it originates and imports (the routes `Network.blockRouterCheck` asks for).
  Nothing here is trusted: `allOk` checks what the proof needs of it.
* the CB-graph's roots and edges, and the checks the proof needs (`allOk`).
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- Router `i` of `N`. -/
def rt (N : Network) (i : Fin N.size) : Router := N.routers[i]

/-- The policy's statements are `if <prefix list name> then [return false] else ...`. -/
def rejectFirstB (name : String) (P : RoutingPolicy) : Bool :=
  match P.statements.toList with
  | [.ifThen (.matchPrefixSet (.named n)) ts _] =>
    n == name && match ts.toList with
      | [.traceable inner] => match inner.toList with
        | [.static .returnFalse] => true
        | _ => false
      | _ => false
  | _ => false

/-- The block: the destination. -/
def blk (n : Prefix) : Bool := n == dst

/-- The attribute policy of a generated route, as `sendFitsB` uses it. -/
def attrPol (k : Router) (g : Route) : Option RoutingPolicy :=
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- The route a step may produce, as an array. -/
def outOf : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

/-- What router `r` imports over link `l` of a route `x` its sender may hold. -/
def recvOf (r : Router) (l : BgpLink) (x : Route) : Array Route :=
  match network.routers[l.sender]? with
  | none => #[]
  | some k =>
    let s := l.session.reverse
    let imp (e : EvalM (Option Route)) : Array Route := match e with
      | .ok (some y) => outOf (Bgp.importRoute r.config l.session y)
      | _ => #[]
    imp (Bgp.exportRoute k.config s x) ++
      (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x (attrPol k)))

/-- What router `r` originates from the routes `xs` of its main RIB. -/
def origOf (r : Router) (xs : Array Route) : Array Route :=
  match r.bgp with
  | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => xs.foldl (init := acc) fun acc x =>
          if blk x.network then acc ++ outOf (Bgp.redistribute r.config p pol mech x) else acc
      | none => acc
  | none => #[]

/-- The routes in the block router `r` must allow because of the routes `F` (by router). -/
def genFrom (F : Array (Array Route)) (r : Router) : Array Route :=
  let orig := origOf r (F.getD r.index #[])
  let recv := r.bgpLinks.foldl (init := #[]) fun acc l =>
    (F.getD l.sender #[]).foldl (init := acc) fun acc x =>
      if blk x.network then acc ++ recvOf r l x else acc
  (orig ++ recv).filter (blk ·.network)

/-- The routes of `new` not in `cur`. -/
def fresh (cur new : Array Route) : Array Route :=
  new.foldl (init := #[]) fun acc y => if cur.contains y || acc.contains y then acc else acc.push y

/-- Semi-naive closure: `U` so far, `F` the routes added last. -/
def closeU : Nat → Array (Array Route) → Array (Array Route) → Array (Array Route)
  | 0, U, _ => U
  | n + 1, U, F =>
    let G := network.routers.map fun r => fresh (U.getD r.index #[]) (genFrom F r)
    if G.all (·.isEmpty) then U
    else closeU n (network.routers.map fun r => U.getD r.index #[] ++ G.getD r.index #[]) G

def U0 : Array (Array Route) :=
  network.routers.map fun r => dedup (r.base.filter (blk ·.network))

/-- The table. -/
def Utab : Array (Array Route) := closeU 40 U0 U0

def U (i : Nat) : Array Route := Utab.getD i #[]

/-! ## The CB-graph -/

inductive Idx
  | conn
  | has
  deriving DecidableEq, Hashable, Repr

/-- Index of `edge0_0`. -/
def e00 : Nat := 300

/-- The export over link `l` of router `v` of every route for the destination its sender may
hold is imported by `v`, with the sender's address as next hop. -/
def edgeOkB (v : Router) (l : BgpLink) : Bool :=
  match network.routers[l.sender]? with
  | none => false
  | some k =>
    (U l.sender).all fun x => !blk x.network || x.protocol == .connected ||
      match Bgp.exportRoute k.config l.session.reverse x with
      | .ok (some e) => match Bgp.importRoute v.config l.session e with
        | .ok (some z) => z.nextHop == .ip l.session.remoteIp && z.network == dst
        | _ => false
      | _ => false

def edgesOf (v : Router) : List (Edge network.size Idx) :=
  v.bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size ∧ v.index < network.size then
      if edgeOkB v l then
        some { src := ⟨l.sender, h.1⟩, prem := .has, dst := ⟨v.index, h.2⟩, own := [.conn],
               concl := .has }
      else none
    else none

def cbEdges : List (Edge network.size Idx) := network.routers.toList.flatMap edgesOf

def cbRoots : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := .conn }) ++
    (if h : e00 < network.size then [{ router := ⟨e00, h⟩, own := [.conn], concl := .has }]
     else [])

def isEdgeB (i : Fin network.size) : Bool := tier (hostOf network i) == some 0

def targets : List (Fin network.size × Idx) :=
  ((List.finRange network.size).filter isEdgeB).map (·, .has)

def cert (f : Fin network.size × Idx) : List Chain := findChains cbRoots cbEdges 10 f.1 f.2

/-! ## Checks -/

def fromOriginB (r : Route) : Bool :=
  r.asPath.render == "" ||
    match Regex.parse "(^| )4200000200$" with
    | .ok re => re.find r.asPath.render
    | .error _ => false

/-- The peers outside the network reject every route for the destination. -/
def wanOkB (r : Router) : Bool :=
  r.externalPeers.all fun e =>
    match e.2.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
    | some P => rejectFirstB "INTERNAL" P &&
        match r.config.routeFilterLists.find? "INTERNAL" with
        | some L => L.permits dst
        | none => false
    | none => false

/-- The connected routes resolve the router's BGP neighbors; its routes for the destination
have distance and metric 0. -/
def connOkB (r : Router) : Bool :=
  r.bgpLinks.all (fun l => r.base.any fun b => !b.nonRouting && !b.nonForwarding &&
    b.admin == 0 && b.metric == 0 && b.network == Prefix.make l.session.remoteIp b.network.len) &&
  r.base.all fun b => b.network != dst || (b.admin == 0 && b.metric == 0 && !b.nonRouting)

/-- The sessions of the router. -/
def sessOkB (i : Nat) (r : Router) : Bool :=
  r.index == i && r.announcements.isEmpty &&
  (match r.bgp with | some p => p.aggregates.isEmpty | none => false) &&
  r.bgpLinks.all fun l => l.sender != i && l.sender < network.size &&
    !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive

/-- `edge0_0` originates a route for the destination from its connected route. -/
def origOkB (r : Router) : Bool :=
  match r.bgp with
  | some p => r.base.any fun b => b.network == dst &&
      (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech b with
          | .ok (some z) => z.network == dst
          | _ => false
        | none => false
  | none => false

def ok1 : Bool := network.stepCheck
def ok2 : Bool := (List.finRange network.size).all (fun i => sessOkB i.val (rt network i))
def ok3 : Bool := network.routers.all (fun r => connOkB r && wanOkB r)
def ok4 : Bool := match network.routers[e00]? with | some r => origOkB r | none => false
def ok5 : Bool := network.routers.all (network.blockRouterCheck blk U (fun _ _ => #[]))
def ok6 : Bool := Utab.all (fun us => us.all fun x => !blk x.network || fromOriginB x)
def ok7 : Bool := targets.all (fun f => chainsOk cbRoots cbEdges 9 f.1 f.2 (cert f))

def allOk : Bool := ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7

end FatTree.Open.K20.Sol
