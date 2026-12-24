import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.ValleyFree
import LeanBatfishLib

/-!
# Definitions for the proof of `valley_free` (20 pods, policy `irregular`)

The block of the destination, and the routes each router may hold for it (`U`), computed as
the closure of what the routers originate under export and import.
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model FatTree

/-- The block: the destination only. -/
def blk (p : Prefix) : Bool := p == dst

def addAll (acc : Array Route) (xs : Array Route) : Array Route :=
  xs.foldl (fun a x => if a.contains x then a else a.push x) acc

def optR : EvalM (Option Route) → Array Route
  | .ok (some y) => if blk y.network then #[y] else #[]
  | _ => #[]

/-- What router `r` may hold in the block, given what each router may hold (`U`). -/
def roundAt (net : Array Router) (U : Array (Array Route)) (r : Router) : Array Route :=
  let own := U.getD r.index #[]
  let base := r.base.filter (blk ·.network)
  let orig : Array Route := match r.bgp with
    | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => own.foldl (fun a x => a ++ optR (Bgp.redistribute r.config p pol mech x)) acc
        | none => acc
    | none => #[]
  let recv : Array Route := r.bgpLinks.foldl (init := #[]) fun acc l =>
    match net[l.sender]? with
    | some k => (U.getD l.sender #[]).foldl (init := acc) fun a x =>
        if !blk x.network then a else
        let e1 := match Bgp.exportRoute k.config l.session.reverse x with
          | .ok (some y) => optR (Bgp.importRoute r.config l.session y)
          | _ => #[]
        let e2 := if x.isBgpRoute then #[] else
          match Bgp.exportMainRibRoute k.config l.session.reverse x (fun g =>
            (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
              gr.attributePolicy.bind k.config.routingPolicies.find?) with
          | .ok (some y) => optR (Bgp.importRoute r.config l.session y)
          | _ => #[]
        a ++ e1 ++ e2
    | none => acc
  addAll (addAll (addAll own base) orig) recv

def roundU (net : Array Router) (U : Array (Array Route)) : Array (Array Route) :=
  net.map (roundAt net U)

def iterU (net : Array Router) : Nat → Array (Array Route)
  | 0 => Array.replicate net.size #[]
  | n + 1 => roundU net (iterU net n)

end FatTree.Irregular.K20.Sol

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model FatTree

/-- The routes each router may hold for the destination. -/
def UA : Array (Array Route) := iterU network.routers 6

def U (k : Nat) : Array Route := UA.getD k #[]

def menu0 : Nat → Ip → Array Route := fun _ _ => #[]

/-- A list of tiers that first climbs and then descends, by computation. -/
def utdB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (N : Network) (i : Fin N.size) (r : Route) : Bool :=
  match pathTiers N i r with
  | some l => utdB l
  | none => false

def isOrigin (r : Router) : Bool := r.config.hostname == "edge0_0"

/-- The next hop of a route of `U` resolves through a connected route of the router. -/
def nhOk (r : Router) (x : Route) : Bool :=
  match x.nextHop with
  | .ip nh => x.protocol == .aggregate ||
      r.base.any fun b => !b.nonRouting && b.network == Prefix.make nh b.network.len
  | _ => true

/-- The checks on every router. -/
def routerCheck (N : Network) (U : Nat → Array Route) (i : Fin N.size) : Bool :=
  let r := N.routers[i]
  r.index == i.val &&
  N.blockRouterCheck blk U menu0 r &&
  fwdRouterB r &&
  N.routerOkB r &&
  (U i).all (fun x => !blk x.network || vfB N i x) &&
  (U i).all (nhOk r) &&
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath
    | none => false) &&
  (if isOrigin r then
    r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospf.isNone &&
    r.isis.isNone && r.config.exportBgpFromBgpRib && r.config.keepsAdmin &&
    r.announcements.isEmpty && r.externalPeers.isEmpty &&
    (r.base.filter (blk ·.network)).size == 1 &&
    (match r.bgp with
      | some p => p.aggregates.isEmpty &&
        r.bgpLinks.all (fun l => decide (20 ≤ Bgp.adminCost l.session.localEnd.process
          (if l.session.isEbgp then .bgp else .ibgp))) &&
        -- the connected route of the destination is redistributed
        (r.base.filter (blk ·.network)).all (fun c => !c.nonRouting && c.admin < 20 &&
          (bgpOrigination r.config p).any fun (name, mech) =>
            match name.bind r.config.routingPolicies.find? with
            | some pol => match Bgp.redistribute r.config p pol mech c with
              | .ok (some y) => blk y.network
              | _ => false
            | none => false)
      | none => false) &&
    (U i).all (fun y => !blk y.network ||
      ((y.nonRouting == false && y.admin < 20 && r.base.contains y) ||
       (y.nonRouting && y.bgp.isSome && y.bgp.map (·.receivedFrom) == some .self)))
  else
    r.base.all (outsideB blk ·.network) &&
    (U i).all (fun y => !blk y.network || (!y.nonRouting && y.bgp.isSome)))

/-- What router `v` receives over its session `l` with `u`, of the routes of `U u` with BGP
attributes: some route of `U v` for the destination. -/
def linkOk (U : Nat → Array Route) (u v : Router) (l : BgpLink) : Bool :=
  !l.session.reverse.additionalPaths &&
  (U u.index).all fun x => !blk x.network || !x.bgp.isSome ||
    match Bgp.exportRoute u.config l.session.reverse x with
    | .ok (some y) => match Bgp.importRoute v.config l.session y with
      | .ok (some z) => blk z.network && (U v.index).contains z
      | _ => false
    | _ => false

inductive Idx | conn | orig | sel
  deriving DecidableEq, Repr

open LeanBatfish.Theory IndexedCBGraph

def rootsOf (N : Network) : List (Root N.size Idx) :=
  (List.finRange N.size).flatMap fun v =>
    if isOrigin N.routers[v] then
      [{ router := v, concl := .conn }, { router := v, concl := .orig },
       { router := v, own := [.orig], concl := .sel }]
    else [{ router := v, concl := .conn }]

def edgesOf (N : Network) (U : Nat → Array Route) : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap fun v =>
    let r := N.routers[v]
    if isOrigin r then [] else
    r.bgpLinks.toList.filterMap fun l =>
      if h : l.sender < N.size then
        if l.sender != v.val && linkOk U N.routers[l.sender] r l then
          some { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
        else none
      else none

end FatTree.Irregular.K20.Sol
