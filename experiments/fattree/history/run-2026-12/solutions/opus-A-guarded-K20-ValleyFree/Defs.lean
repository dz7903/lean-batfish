import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.RLemmas

/-!
# Computed data for the proof: the routes each router may hold for the destination

`blk` is the block of the destination prefix alone. `univ` is, for each router, the closure of
what it may originate or learn for the destination (`Ucl`), computed by iterating exports and
imports over every session until nothing changes.
-/

namespace FatTree.Guarded.K20.Sol

open LeanBatfish LeanBatfish.Model

/-- The block: the destination prefix. -/
def blk (n : Prefix) : Bool := n == FatTree.dst

def addNew (acc : Array Route) (y : Route) : Array Route :=
  if acc.contains y then acc else acc.push y

def addOpt (acc : Array Route) : EvalM (Option Route) → Array Route
  | .ok (some y) => if blk y.network then addNew acc y else acc
  | _ => acc

def genAttr (k : Router) (g : Route) : Option RoutingPolicy :=
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- The routes router `r` gets in the block from what each router holds in `U`. -/
def grow (N : Network) (U : Array (Array Route)) (r : Router) : Array Route := Id.run do
  let mut acc := U.getD r.index #[]
  -- redistribution of its own routes
  if let some p := r.bgp then
    for (name, mech) in bgpOrigination r.config p do
      if let some pol := name.bind r.config.routingPolicies.find? then
        for x in U.getD r.index #[] do
          if blk x.network then acc := addOpt acc (Bgp.redistribute r.config p pol mech x)
  for l in r.bgpLinks do
    let some k := N.routers[l.sender]? | continue
    let s := l.session.reverse
    for x in U.getD l.sender #[] do
      if !blk x.network then continue
      match Bgp.exportRoute k.config s x with
      | .ok (some y) => acc := addOpt acc (Bgp.importRoute r.config l.session y)
      | _ => pure ()
      if !x.isBgpRoute then
        match Bgp.exportMainRibRoute k.config s x (genAttr k) with
        | .ok (some y) => acc := addOpt acc (Bgp.importRoute r.config l.session y)
        | _ => pure ()
  return acc

def U0 (N : Network) : Array (Array Route) :=
  N.routers.map fun r => r.base.filter (blk ·.network)

def closure (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | fuel + 1, U =>
    let U' := N.routers.map (grow N U)
    if U'.map (·.size) == U.map (·.size) then U else closure N fuel U'

/-! ## The data -/

abbrev N : Network := network

/-- What each router may hold for the destination. -/
def UU : Array (Array Route) := closure N 30 (U0 N)

def UA (k : Nat) : Array Route := UU.getD k #[]

/-- The index of `edge0_0`, the origin. -/
def e00 : Nat := 300


/-- `x`, sent by `k` over link `l` of `r`, reaches `r` with a next hop it resolves. -/
def passB (k r : Router) (l : BgpLink) (x : Route) : Bool :=
  match Bgp.exportRoute k.config l.session.reverse x with
  | .ok (some e) =>
    match Bgp.importRoute r.config l.session e with
    | .ok (some z) => r.base.any fun c => !c.nonRouting && coverB' c z
    | _ => false
  | _ => false

def linkPass (M : Network) (U : Nat → Array Route) (r : Router) (l : BgpLink) : Bool :=
  !l.session.reverse.additionalPaths &&
  match M.routers[l.sender]? with
  | some k => inU blk (U l.sender) (fun x => !protoB x || passB k r l x)
  | none => false

/-- Distances from the origin along links that pass the destination, and the feeding link. -/
def bfs (U : Nat → Array Route) : Nat → Array Nat × Array Nat → Array Nat × Array Nat
  | 0, df => df
  | fuel + 1, (dist, feed) => Id.run do
    let mut d := dist
    let mut f := feed
    for r in N.routers do
      let i := r.index
      let mut j := 0
      for l in r.bgpLinks do
        let ds := d.getD l.sender 1000000
        if ds + 1 < d.getD i 1000000 then
          if linkPass N U r l then
            d := d.set! i (ds + 1)
            f := f.set! i j
        j := j + 1
    bfs U fuel (d, f)

def DF : Array Nat × Array Nat :=
  bfs UA 8 ((Array.replicate N.size 1000000).set! e00 0, Array.replicate N.size 0)

def dist (i : Nat) : Nat := DF.1.getD i 1000000
def feed (i : Nat) : Nat := DF.2.getD i 0

def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (M : Network) (i : Fin M.size) (y : Route) : Bool :=
  match FatTree.pathTiers M i y with
  | some l => upThenDownB l
  | none => false

def originB (r : Router) (y : Route) : Bool :=
  match r.bgp with
  | some p => (bgpOrigination r.config p).any fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => match Bgp.redistribute r.config p pol mech y with
        | .ok (some _) => true
        | _ => false
      | none => false
  | none => false

section
variable (M : Network) (U : Nat → Array Route) (o : Nat) (d f : Nat → Nat)

def c1 : Bool := M.stepCheck
def c2 : Bool := M.routers.all fwdRouterB
def c3 : Bool := M.routers.all (M.blockRouterCheck blk U (fun _ _ => #[]))
def c4 : Bool := (List.finRange M.size).all fun i => M.routers[i].index == i.val
def c5 : Bool := M.routers.all fun r => match r.bgp with
  | some p => !(Bgp.ribSettings p).multipath
  | none => false
def c6 : Bool := (List.finRange M.size).all fun i => i.val == o ||
  (M.routers[i].base.all (outsideB blk ·.network) && inU blk (U i) (fun y => !y.nonRouting) &&
    inU blk (U i) protoB)
def c7 : Bool := match M.routers[o]? with
  | some r =>
    r.base.any (fun c => blk c.network && !c.nonRouting) &&
    inU blk (U o) (fun y => y.nonRouting || originB r y) &&
    inU blk (U o) (fun y => !protoB y ||
      (r.config.exportBgpFromBgpRib && (y.bgp.map (·.receivedFrom)) == some .self)) &&
    r.announcements.all (outsideB blk ·.network) &&
    (match r.bgp with
      | some p => p.aggregates.all (outsideB blk ·.network)
      | none => false)
  | none => false
def c8 : Bool := (List.finRange M.size).all fun i => i.val == o ||
  match M.routers[i].bgpLinks[f i]? with
  | some l => decide (d l.sender < d i) && linkPass M U M.routers[i] l
  | none => false
def c9 : Bool := (List.finRange M.size).all fun i => inU blk (U i) (vfB M i)

def allChecks : Bool := c1 M && c2 M && c3 M U && c4 M && c5 M && c6 M U o && c7 M U o &&
  c8 M U o d f && c9 M U

end

end FatTree.Guarded.K20.Sol
