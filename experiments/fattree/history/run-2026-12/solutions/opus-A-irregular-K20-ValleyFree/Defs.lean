import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.spec.Properties.ValleyFree
import LeanBatfishLib

/-!
# Computed data for the proof: the routes each router can hold for the destination
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model

/-- The block of the destination. -/
def blkD (p : Prefix) : Bool := p == FatTree.dst

def addNew (acc : Array Route) (y : Route) : Array Route :=
  if acc.contains y then acc else acc.push y

def addOpt (blk : Prefix → Bool) (acc : Array Route) : EvalM (Option Route) → Array Route
  | .ok (some y) => if blk y.network then addNew acc y else acc
  | _ => acc

/-- One round of the closure for router `r`. -/
def roundRouter (blk : Prefix → Bool) (N : Network) (U : Array (Array Route)) (r : Router) :
    Array Route := Id.run do
  let mut acc := U.getD r.index #[]
  for y in r.base do
    if blk y.network then acc := addNew acc y
  match r.bgp with
  | some p =>
    for (name, mech) in bgpOrigination r.config p do
      match name.bind r.config.routingPolicies.find? with
      | some pol =>
        for x in U.getD r.index #[] do
          if blk x.network then acc := addOpt blk acc (Bgp.redistribute r.config p pol mech x)
      | none => pure ()
  | none => pure ()
  for l in r.bgpLinks do
    match N.routers[l.sender]? with
    | some k =>
      let s := l.session.reverse
      for x in U.getD l.sender #[] do
        if blk x.network then
          match Bgp.exportRoute k.config s x with
          | .ok (some y) => acc := addOpt blk acc (Bgp.importRoute r.config l.session y)
          | _ => pure ()
          if !x.isBgpRoute then
            match Bgp.exportMainRibRoute k.config s x (fun g =>
              (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                gr.attributePolicy.bind k.config.routingPolicies.find?) with
            | .ok (some y) => acc := addOpt blk acc (Bgp.importRoute r.config l.session y)
            | _ => pure ()
    | none => pure ()
  return acc

def round (blk : Prefix → Bool) (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map (roundRouter blk N U)

def closure (blk : Prefix → Bool) (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n + 1, U => closure blk N n (round blk N U)

/-- Semi-naive rounds: only the routes new in the last round (`D`) are propagated. -/
def roundNew (blk : Prefix → Bool) (N : Network) (U D : Array (Array Route)) :
    Array (Array Route) :=
  N.routers.map fun r =>
    let old := U.getD r.index #[]
    (roundRouter blk N D r).filter (!old.contains ·)

def closureSN (blk : Prefix → Bool) (N : Network) :
    Nat → Array (Array Route) → Array (Array Route) → Array (Array Route)
  | 0, U, _ => U
  | n + 1, U, D =>
    let D' := roundNew blk N U D
    closureSN blk N n (U.zipWith (· ++ ·) D') D'

def empties : Array (Array Route) := network.routers.map fun _ => #[]

def UD : Array (Array Route) := closureSN blkD network 7 empties empties

def len31 : Fin 33 := ⟨31, by decide⟩

def UDf (n : Nat) : Array Route := UD.getD n #[]
def noMenu : Nat → Ip → Array Route := fun _ _ => #[]

/-! ## Checks, for a network `N` -/

section
variable (N : Network)

def c_index : Bool := (List.range N.size).all fun i => (N.routers[i]?.map (·.index)) == some i

def c_blockD : Bool := N.routers.all (N.blockRouterCheck blkD UDf noMenu)

def upDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin N.size) (r : Route) : Bool :=
  match FatTree.pathTiers N i r with
  | some l => upDownB l
  | none => false

def c_vf : Bool := (List.finRange N.size).all fun i =>
  (UDf i.val).all fun r => r.network != FatTree.dst || vfB N i r

/-- Routes that may be best paths for the destination. -/
def candB (x : Route) : Bool := x.network == FatTree.dst && (x.nonRouting || 20 ≤ x.admin)

def selfB (x : Route) : Bool := (x.bgp.map (·.receivedFrom)) == some .self

/-- Either every candidate route of the router is originated by it, or its base routes are
outside the destination block and its candidate routes are routing routes. -/
def c_sel : Bool := N.routers.all fun r =>
  (UDf r.index).all (fun x => !candB x || selfB x) ||
  (r.base.all (outsideB blkD ·.network) && (UDf r.index).all fun x => !candB x || !x.nonRouting)

def needIp (r : Router) : Array Ip := r.bgpLinks.map (·.session.remoteIp)

def expImp (r : Router) (l : BgpLink) (x : Route) : Option Route :=
  match N.routers[l.sender]? with
  | some k => match Bgp.exportRoute k.config l.session.reverse x with
    | .ok (some e) => match Bgp.importRoute r.config l.session e with
      | .ok (some z) => some z
      | _ => none
    | _ => none
  | none => none

/-- The rank of a router in the liveness induction. -/
def rank (r : Router) : Nat :=
  if r.config.hostname == "edge0_0" then 0
  else if r.config.hostname.startsWith "aggr0_" then 1
  else if r.config.hostname.startsWith "core" then 2
  else if r.config.hostname.startsWith "edge0_" then 2
  else if r.config.hostname.startsWith "aggr" then 3
  else 4

def rankN (n : Nat) : Nat := match N.routers[n]? with
  | some r => rank r
  | none => 0

def linkOk (r : Router) (l : BgpLink) : Bool :=
  rankN N l.sender < rank r && !l.session.reverse.additionalPaths && l.sender < N.size &&
  (UDf l.sender).all fun x => !candB x ||
    match expImp N r l x with
    | some z => z.network == FatTree.dst &&
      (match z.nextHop with | .ip ip => (needIp r).contains ip | _ => false)
    | none => false

def parLink (r : Router) : Option BgpLink := r.bgpLinks.find? (linkOk N r)

def originIdx : Nat := 300

def c_par : Bool := N.routers.all fun r =>
  r.index == originIdx || (parLink N r).isSome

def c_misc : Bool := N.routers.all fun r =>
  r.config.exportBgpFromBgpRib && r.config.keepsAdmin && r.announcements.isEmpty &&
  r.externalPeers.isEmpty && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  (match r.bgp with
   | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
   | none => false) &&
  r.bgpLinks.all (fun l => 20 ≤ Bgp.adminCost l.session.localEnd.process
    (if l.session.isEbgp then .bgp else .ibgp))

def c_simple : Bool := N.routers.all fun r =>
  r.ospf.isNone && r.isis.isNone && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty && r.addPathSessions.isEmpty

/-- Base routes: no route for the destination except at the origin, and link routes with
distance 0 that forward. -/
def c_base : Bool := N.routers.all fun r =>
  (r.index == originIdx || r.base.all (outsideB blkD ·.network)) &&
  (needIp r).all (fun ip => r.base.any fun y =>
    !y.nonRouting && !y.nonForwarding && y.admin == 0 && y.network == Prefix.make ip len31) &&
  r.base.all (fun y => y.admin != 0 || !y.nonForwarding)

/-- The origin's connected route for the destination. -/
def conn : Route := (UDf originIdx)[0]!

def c_origin : Bool :=
  originIdx < N.size &&
  (UDf originIdx).all (fun y => y.network != FatTree.dst || y.nonRouting || y == conn) &&
  conn.network == FatTree.dst && !conn.nonRouting &&
  (match N.routers[originIdx]? with
   | some r => r.base.contains conn && match r.bgp with
     | some p => (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech conn with
          | .ok (some o) => o.network == FatTree.dst
          | _ => false
        | none => false
     | none => false
   | none => false)

end

end FatTree.Irregular.K20.Sol
