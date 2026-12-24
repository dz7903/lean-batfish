import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.Reach
import LeanBatfishLib

/-!
# Computed objects and checks for the CB-graph of `reach`

* `UD v`: the routes for the destination router `v` may hold, a closure computed over the BGP
  links (origination from the router's own routes, export then import from each neighbor);
* the predicates' indices (`Idx`), the CB-roots and CB-edges;
* Boolean checks on the network, proved once by `native_decide` in `Solution.lean`.
-/

namespace FatTree.Irregular.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The block: the destination prefix only. -/
def blockD (p : Prefix) : Bool := p == dst

/-! ## The routes for the destination each router may hold -/

def addNew (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if a.contains y then a else a.push y) acc

def optR : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def attrPol (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- One round of the closure. -/
def stepU (U : Array (Array Route)) : Array (Array Route) :=
  network.routers.map fun r =>
    let cur := U.getD r.index #[]
    let base := r.base.filter (blockD ·.network)
    let orig : Array Route := match r.bgp with
      | none => #[]
      | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => cur.foldl (init := acc) fun a x =>
            if blockD x.network then a ++ optR (Bgp.redistribute r.config p pol mech x) else a
        | none => acc
    let recv : Array Route := r.bgpLinks.foldl (init := #[]) fun acc l =>
      match network.routers[l.sender]? with
      | none => acc
      | some k => (U.getD l.sender #[]).foldl (init := acc) fun a x =>
        if !blockD x.network then a else
        let s := l.session.reverse
        let imp : EvalM (Option Route) → Array Route := fun e => match e with
          | .ok (some y) => optR (Bgp.importRoute r.config l.session y)
          | _ => #[]
        a ++ imp (Bgp.exportRoute k.config s x) ++
          (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x (attrPol k)))
    addNew cur (base ++ orig ++ recv)

def iterU : Nat → Array (Array Route)
  | 0 => network.routers.map fun _ => #[]
  | n + 1 => stepU (iterU n)

/-- The closure (it is stable after 6 rounds). -/
def UDarr : Array (Array Route) := iterU 8

def UD (i : Nat) : Array Route := UDarr.getD i #[]

/-- Nothing comes from outside. -/
def menu : Nat → Ip → Array Route := fun _ _ => #[]

/-! ## The CB-graph -/

inductive Idx
  | conn
  | dst
  deriving DecidableEq, Repr

/-- `edge0_0`, the origin of the destination. -/
def e00 : Nat := 108

/-- The router at `v`. -/
def rtOf (N : Network) (v : Fin N.size) : Router := N.routers[v]

abbrev rt (v : Fin network.size) : Router := rtOf network v

/-- The next hops of the routes a router learns: its sessions' remote addresses. -/
def nhs (v : Fin network.size) : Array Ip :=
  (rt v).bgpLinks.map (·.session.remoteIp)

/-- The router's own routes for the destination. -/
def origs (v : Fin network.size) : Array Route :=
  (rt v).base.filter (blockD ·.network)

/-- The CB-edge check on the link `l` of `v`, from `u`: every BGP route of `UD u` for the
destination, sent to `v` and imported, gives a route for the destination whose next hop is one of
`nhs v`. -/
def edgeOk (u v : Fin network.size) (l : BgpLink) : Bool :=
  l.sender == u.val && !l.session.reverse.additionalPaths && (rt u).bgp.isSome &&
  (UD u).all fun x => (x.network != dst || x.bgp.isNone) ||
    (match Bgp.exportRoute (rt u).config l.session.reverse x with
     | .ok (some e) => match Bgp.importRoute (rt v).config l.session e with
        | .ok (some z) => z.network == dst && (match z.nextHop with
          | .ip nh => (nhs v).contains nh
          | _ => false)
        | _ => false
     | _ => false)

def mkEdge (u v : Fin network.size) : Edge network.size Idx :=
  { src := u, prem := .dst, dst := v, own := [.conn], concl := .dst }

@[irreducible] def edges : List (Edge network.size Idx) :=
  (List.finRange network.size).flatMap fun v =>
    if v.val = e00 then [] else
    (rt v).bgpLinks.toList.filterMap fun l =>
      if h : l.sender < network.size then
        if edgeOk ⟨l.sender, h⟩ v l then some (mkEdge ⟨l.sender, h⟩ v) else none
      else none

@[irreducible] def roots (o : Fin network.size) : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := .conn }) ++
    [{ router := o, own := [.conn], concl := .dst }]

/-! ## Checks -/

/-- Checks on every router. -/
def routerOk (v : Fin network.size) : Bool :=
  let r := (rt v)
  r.index == v.val &&
  network.blockRouterCheck blockD UD menu r && fwdRouterB r &&
  r.bgpLinks.all (·.sender < network.size) &&
  -- `conn` roots
  (nhs v).all (fun nh => r.base.any fun b => !b.nonRouting && b.network == Prefix.make nh b.network.len) &&
  (origs v).all (fun c => !c.nonRouting && (UD v).all fun y =>
    !(y.network == c.network && !Rib.morePreferred (Rib.mainPreference c) (Rib.mainPreference y)) ||
      decide (y = c))

/-- Checks on the routers that do not originate the destination. -/
def relayOk (v : Fin network.size) : Bool :=
  let r := (rt v)
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.base.all (outsideB blockD ·.network) &&
  (UD v).all fun x => x.network != dst || (x.bgp.isSome && !x.nonRouting)

/-- Checks on `edge0_0`. -/
def originOk (o : Fin network.size) : Bool :=
  let r := (rt o)
  r.config.exportBgpFromBgpRib &&
  (match r.bgp with
    | none => false
    | some p =>
      -- what it originates for the destination is a BGP route
      (bgpOrigination r.config p).all (fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => (UD o).all fun x => x.network != dst ||
            (match Bgp.redistribute r.config p pol mech x with
              | .ok (some y) => y.bgp.isSome
              | _ => true)
        | none => true) &&
      -- it originates one from its connected route
      (origs o).any (fun c => (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => (match Bgp.redistribute r.config p pol mech c with
              | .ok (some y) => y.network == dst
              | _ => false)
        | none => false) &&
      -- BGP routes beat the others
      (UD o).all (fun a => a.network != dst || a.bgp.isSome || (UD o).all fun b =>
        b.network != dst || b.bgp.isNone ||
          (!(((Bgp.ribSettings p).localOriginationTieBreaker != .noPreference &&
              (a.bgp.getD {}).originMechanism != (b.bgp.getD {}).originMechanism &&
              (a.bgp.getD {}).isTrackableLocal && (b.bgp.getD {}).isTrackableLocal)) &&
           !(((Bgp.ribSettings p).localOriginationTieBreaker != .noPreference &&
              (b.bgp.getD {}).originMechanism != (a.bgp.getD {}).originMechanism &&
              (b.bgp.getD {}).isTrackableLocal && (a.bgp.getD {}).isTrackableLocal)) &&
           decide (Bgp.prefCmp a b < 0) && decide (Bgp.prefCmp b a > 0))) &&
      -- its BGP routes for the destination are its own
      (UD o).all (fun x => x.network != dst || x.bgp.isNone ||
        x.bgp.map (·.receivedFrom) == some .self))

def edgesOk : Bool :=
  edges.all fun e => e.src != e.dst && e.dst.val != e00 && e.prem == .dst && e.own == [.conn] &&
    e.concl == .dst && (rt e.dst).bgpLinks.any (edgeOk e.src e.dst)

def connOk (o : Fin network.size) : Bool :=
  let c := closure (roots o) edges 8
  (List.finRange network.size).all fun v => c.contains (v, .dst)

/-- All the checks. -/
def allOk : Bool :=
  network.stepCheck &&
  (List.finRange network.size).all (fun v => routerOk v && (v.val == e00 || relayOk v)) &&
  (if h : e00 < network.size then originOk ⟨e00, h⟩ && connOk ⟨e00, h⟩ else false) &&
  edgesOk

end FatTree.Irregular.K12.Trial
