import experiments.fattree.spec.guarded.k40.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import LeanBatfishLib
import Std.Data.HashSet

/-!
# The routes for the destination each router may hold

`table`: for each router, every route for `dst` that it can ever hold (the closure of its
base routes, redistribution, and what its neighbors may send).
-/

namespace FatTree.Guarded.K40.Trial

open LeanBatfish LeanBatfish.Model

/-- The block: the destination prefix only. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

def okSome : EvalM (Option Route) → Option Route
  | .ok (some y) => some y
  | _ => none

def addOpt (acc : Array Route) : Option Route → Array Route
  | some y => acc.push y
  | none => acc

def attrOf (k : Router) (g : Route) : Option RoutingPolicy :=
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

def dedupH (rs : Array Route) : Array Route :=
  (rs.foldl (init := ((∅ : Std.HashSet Route), (#[] : Array Route))) fun (s, acc) r =>
    if s.contains r then (s, acc) else (s.insert r, acc.push r)).2

/-- What router `r` may get, given the current tables `U`. -/
def grow (N : Network) (U : Array (Array Route)) (r : Router) : Array Route :=
  let mine := U[r.index]!
  let cur := r.base.foldl (fun acc y => if blk y.network then acc.push y else acc) mine
  let cur := match r.bgp with
    | none => cur
    | some p => (bgpOrigination r.config p).foldl (fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | none => acc
        | some pol => mine.foldl (fun acc x =>
            if blk x.network then addOpt acc (okSome (Bgp.redistribute r.config p pol mech x))
            else acc) acc) cur
  dedupH <| r.bgpLinks.foldl (fun acc l =>
    match N.routers[l.sender]? with
    | none => acc
    | some k => (U[l.sender]!).foldl (fun acc x =>
        if !blk x.network then acc else
        let s := l.session.reverse
        let acc := match okSome (Bgp.exportRoute k.config s x) with
          | some e => addOpt acc (okSome (Bgp.importRoute r.config l.session e))
          | none => acc
        if x.isBgpRoute then acc else
        match okSome (Bgp.exportMainRibRoute k.config s x (attrOf k)) with
          | some e => addOpt acc (okSome (Bgp.importRoute r.config l.session e))
          | none => acc) acc) cur

/-- What router `r` gets from the new routes `D` (and, for redistribution, its own new
routes). -/
def growD (N : Network) (D : Array (Array Route)) (r : Router) : Array Route :=
  let mine := D[r.index]!
  let cur := match r.bgp with
    | none => #[]
    | some p => (bgpOrigination r.config p).foldl (fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | none => acc
        | some pol => mine.foldl (fun acc x =>
            if blk x.network then addOpt acc (okSome (Bgp.redistribute r.config p pol mech x))
            else acc) acc) #[]
  r.bgpLinks.foldl (fun acc l =>
    match N.routers[l.sender]? with
    | none => acc
    | some k => (D[l.sender]!).foldl (fun acc x =>
        if !blk x.network then acc else
        let s := l.session.reverse
        let acc := match okSome (Bgp.exportRoute k.config s x) with
          | some e => addOpt acc (okSome (Bgp.importRoute r.config l.session e))
          | none => acc
        if x.isBgpRoute then acc else
        match okSome (Bgp.exportMainRibRoute k.config s x (attrOf k)) with
          | some e => addOpt acc (okSome (Bgp.importRoute r.config l.session e))
          | none => acc) acc) cur

/-- Semi-naive iteration: `U` the routes so far, `D` the new ones. -/
def iterD (N : Network) : Nat → Array (Array Route) → Array (Array Route) → Array (Array Route)
  | 0, U, _ => U
  | n + 1, U, D =>
    let G := N.routers.map (growD N D)
    let D' := (U.zip G).map fun (u, g) =>
      let s : Std.HashSet Route := u.foldl (fun s r => s.insert r) ∅
      (dedupH g).filter (!s.contains ·)
    let U' := (U.zip D').map fun (u, d) => u ++ d
    if D'.all (·.isEmpty) then U' else iterD N n U' D'

def base0 : Array (Array Route) :=
  network.routers.map fun r => dedupH (r.base.filter (blk ·.network))

/-- The tables. -/
def table : Array (Array Route) := iterD network 12 base0 base0

end FatTree.Guarded.K40.Trial
