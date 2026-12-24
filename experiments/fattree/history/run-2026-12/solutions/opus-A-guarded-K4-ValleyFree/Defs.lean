import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.ValleyFree
import LeanBatfishLib

/-!
# Computed data and checks for the 4-pod `guarded` fat tree

`UU i`: the routes for the destination that router `i` can ever hold (a fixpoint of
redistribution, export and import). The checks below are evaluated by `native_decide`.
-/

namespace FatTree.Guarded.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree

abbrev N : Network := FatTree.Guarded.K4.network

/-- The block: the destination only. -/
def blk : Prefix → Bool := (· == dst)

def addR (acc : Array Route) (e : EvalM (Option Route)) : Array Route :=
  match e with
  | .ok (some y) => if blk y.network && !acc.contains y then acc.push y else acc
  | _ => acc

def growOne (U : Array (Array Route)) (i : Nat) : Array Route := Id.run do
  let r := N.routers[i]!
  let mut acc := U[i]!
  if let some p := r.bgp then
    for (name, mech) in bgpOrigination r.config p do
      if let some pol := name.bind r.config.routingPolicies.find? then
        for x in U[i]! do acc := addR acc (Bgp.redistribute r.config p pol mech x)
  for l in r.bgpLinks do
    let k := N.routers[l.sender]!
    let s := l.session.reverse
    for x in U[l.sender]! do
      match Bgp.exportRoute k.config s x with
      | .ok (some y) => acc := addR acc (Bgp.importRoute r.config l.session y)
      | _ => pure ()
      if !x.isBgpRoute then
        match Bgp.exportMainRibRoute k.config s x (fun g =>
          (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
            gr.attributePolicy.bind k.config.routingPolicies.find?) with
        | .ok (some y) => acc := addR acc (Bgp.importRoute r.config l.session y)
        | _ => pure ()
  return acc

def U0 : Array (Array Route) := N.routers.map fun r => r.base.filter (blk ·.network)

def grow (U : Array (Array Route)) : Nat → Array (Array Route)
  | 0 => U
  | n + 1 => grow ((List.range U.size).toArray.map (growOne U)) n

def UU : Array (Array Route) := grow U0 10

def Uf (m : Nat) : Array Route := UU.getD m #[]

/-! ## Safety checks -/

def blockOk : Bool := N.routers.all (N.blockRouterCheck blk Uf (fun _ _ => #[]))

/-- A list of tiers climbs then descends. -/
def utdB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfRouteB (i : Fin N.size) (r : Route) : Bool :=
  match pathTiers N i r with
  | some l => utdB l
  | none => false

def vfOk : Bool := (List.finRange N.size).all fun i =>
  (Uf i.val).all fun r => r.network != dst || vfRouteB i r

/-! ## Liveness checks -/

/-- Route `r` might be a best path for the destination. -/
def candB (r : Route) : Bool := r.network == dst && (r.nonRouting || decide (20 ≤ r.admin))

/-- `nh` resolves in a main RIB that holds the base routes of `j`. -/
def resolvesB (j : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate || j.base.any fun c =>
      !c.nonForwarding && (List.finRange 33).any fun len => c.network == Prefix.make nh len
  | _ => true

/-- The link `li` of router `j` carries every candidate of its sender to `j`, resolvable. -/
def linkOkB (j : Fin N.size) (li : Nat) : Bool :=
  match N.routers[j].bgpLinks[li]? with
  | none => false
  | some l =>
    match N.routers[l.sender]? with
    | none => false
    | some k =>
      k.bgp.isSome && !l.session.reverse.additionalPaths && k.config.exportBgpFromBgpRib &&
      (Uf l.sender).all fun r => !candB r ||
        match Bgp.exportRoute k.config l.session.reverse r with
        | .ok (some e) =>
          match Bgp.importRoute N.routers[j].config l.session e with
          | .ok (some z) => resolvesB N.routers[j] z
          | _ => false
        | _ => false

/-- Distance from `edge0_0` along the chosen parents. -/
def depthArr : Array Nat := #[1, 1, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 0, 2, 4, 4, 4, 4, 4, 4]

def depth (j : Nat) : Nat := depthArr.getD j 0

/-- The origin, `edge0_0`. -/
def origin : Nat := 12

def parentOkB (j : Fin N.size) : Bool :=
  (List.range N.routers[j].bgpLinks.size).any fun li =>
    match N.routers[j].bgpLinks[li]? with
    | some l => decide (depth l.sender < depth j) && linkOkB j li
    | none => false

/-- Base routes are active whatever else the main RIB is offered. -/
def baseOkB (r : Router) : Bool :=
  r.base.all fun c => !c.nonRouting && c.admin == 0 && c.metric == 0

/-- Checks on each router. -/
def routerOkB (j : Fin N.size) : Bool :=
  let r := N.routers[j]
  r.index == j.val && baseOkB r &&
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath && p.aggregates.isEmpty
    | none => false) &&
  r.config.keepsAdmin && r.announcements.isEmpty && r.externalPeers.isEmpty &&
  r.bgpLinks.all (fun l => decide (20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))) &&
  (if j.val = origin then
    -- the origin: its candidates for the destination are its own routes
    (Uf j).all (fun x => !candB x || x.bgp.map (·.receivedFrom) == some .self) &&
    r.base.any (fun c => c.network == dst && match r.bgp with
      | some p => (bgpOrigination r.config p).any fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => match Bgp.redistribute r.config p pol mech c with
            | .ok (some _) => true
            | _ => false
          | none => false
      | none => false)
  else
    r.base.all (fun c => c.network != dst) &&
    (Uf j).all (fun x => x.network != dst || (!x.nonRouting && x.admin == 20 && x.metric == 0)) &&
    depth j != 0 && parentOkB j) &&
  decide (depth j < 5)

def allOk : Bool := (List.finRange N.size).all routerOkB

theorem blockOk_true : blockOk = true := by native_decide
theorem vfOk_true : vfOk = true := by native_decide
theorem allOk_true : allOk = true := by native_decide
theorem stepCheck_true : N.stepCheck = true := by native_decide
theorem size_eq : N.size = 20 := by native_decide

end FatTree.Guarded.K4.Trial
