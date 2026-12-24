import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.Reach
import LeanBatfishLib

/-!
# Computed data and checks for the proof of `FatTree.Guarded.K12.reach`

* `U i`: every route for the destination that router `i` can ever hold (a fixpoint of what
  routers can originate, send and import);
* `par i`, `lvl i`: a spanning tree of the routers rooted at `edge0_0`, along which the
  destination spreads;
* boolean checks on them, stated for any network and proved for the fat tree by
  `native_decide` in `Checks.lean`.
-/

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model FatTree

/-- The block: the destination only. -/
def blk : Prefix → Bool := fun p => p == dst

def addU (acc : Array Route) (y : Route) : Array Route := if acc.contains y then acc else acc.push y

def optR : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def genAttr (k : Router) (g : Route) : Option RoutingPolicy :=
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- One round of the fixpoint. -/
def stepU (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.mapIdx fun i r => Id.run do
    let mut acc := U.getD i #[]
    for x in r.base do
      if blk x.network then acc := addU acc x
    match r.bgp with
    | some p =>
      for (name, mech) in bgpOrigination r.config p do
        match name.bind r.config.routingPolicies.find? with
        | some pol =>
          for x in U.getD i #[] do
            for y in optR (Bgp.redistribute r.config p pol mech x) do
              if blk y.network then acc := addU acc y
        | none => pure ()
    | none => pure ()
    for l in r.bgpLinks do
      match N.routers[l.sender]? with
      | some k =>
        for x in U.getD l.sender #[] do
          for y in optR (Bgp.exportRoute k.config l.session.reverse x) do
            for z in optR (Bgp.importRoute r.config l.session y) do
              if blk z.network then acc := addU acc z
          if !x.isBgpRoute then
            for y in optR (Bgp.exportMainRibRoute k.config l.session.reverse x (genAttr k)) do
              for z in optR (Bgp.importRoute r.config l.session y) do
                if blk z.network then acc := addU acc z
      | none => pure ()
    return acc

def iterU (N : Network) : Nat → Array (Array Route)
  | 0 => Array.replicate N.size #[]
  | n + 1 => stepU N (iterU N n)

def menu : Nat → Ip → Array Route := fun _ _ => #[]

/-- Route `x` was originated by the router itself. -/
def selfB (x : Route) : Bool := x.bgp.map (·.receivedFrom) == some .self

section
variable (N : Network) (U : Nat → Array Route) (root : Nat)

/-- What router `i` gets of route `x` that router `k` holds, over their first session:
the route it imports, if the export and the import succeed. -/
def passes (i k : Nat) (x : Route) : Option Route :=
  match N.routers[i]? with
  | none => none
  | some r =>
    match r.bgpLinks.find? (·.sender == k), N.routers[k]? with
    | some l, some kr =>
      match Bgp.exportRoute kr.config l.session.reverse x with
      | .ok (some e) =>
        match Bgp.importRoute r.config l.session e with
        | .ok (some z) => some z
        | _ => none
      | _ => none
    | _, _ => none

/-- The next hop `a` resolves through a base route of router `r`. -/
def connB (r : Router) (a : Ip) : Bool :=
  r.base.any fun c => !c.nonRouting && c.network == Prefix.make a c.network.len

/-- Every route for the destination that `k` can hold and select reaches `i`, with a next
hop that a base route of `i` covers. -/
def childB (i k : Nat) : Bool :=
  (U k).all fun x => !blk x.network || (k == root && !selfB x) ||
    match passes N i k x, N.routers[i]? with
    | some z, some r => blk z.network &&
        match z.nextHop with
        | .ip a => connB r a
        | _ => false
    | _, _ => false

/-- Levels by breadth-first search from the root along the edges `childB` accepts. -/
def bfs : Nat → Array (Option (Nat × Nat))
  | 0 => (Array.replicate N.size none).set! root (some (0, root))
  | n + 1 =>
    let prev := bfs n
    (List.range N.size).foldl (init := prev) fun acc i =>
      match acc[i]?.join with
      | some _ => acc
      | none =>
        match N.routers[i]? with
        | none => acc
        | some r =>
          match r.bgpLinks.toList.find? (fun l =>
              (match prev[l.sender]?.join with | some (d, _) => d == n | none => false) &&
              childB N U root i l.sender) with
          | some l => acc.set! i (some (n + 1, l.sender))
          | none => acc

def structB : Bool :=
  (List.range N.size).all fun i =>
    match N.routers[i]? with
    | none => false
    | some r => r.index == i && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
        r.bgpLinks.all (fun l => decide (l.sender < N.size) && !l.session.reverse.additionalPaths) &&
        r.config.exportBgpFromBgpRib &&
        match r.bgp with
        | some p => !(Bgp.ribSettings p).multipath
        | none => false

def blockB : Bool := N.routers.all (N.blockRouterCheck blk U menu)

def fwdB : Bool := N.routers.all fwdRouterB

def treeB (par lvl : Nat → Nat) : Bool :=
  (List.range N.size).all fun i =>
    i == root || (decide (lvl (par i) < lvl i) && decide (par i < N.size) && childB N U root i (par i))

/-- Away from the root, routes for the destination are learned BGP routes, all with the same
distance and metric, and base routes are outside the block. -/
def keyB : Bool :=
  (List.range N.size).all fun i =>
    i == root ||
      ((U i).all (fun x => !blk x.network || (!x.nonRouting && Rib.mainPreference x == (20, 0))) &&
       match N.routers[i]? with
       | some r => r.base.all (outsideB blk ·.network)
       | none => false)

def hlocB (st : Bgp.RibSettings) (a b : Route) : Bool :=
  !(st.localOriginationTieBreaker != .noPreference &&
      (a.bgp.getD {}).originMechanism != (b.bgp.getD {}).originMechanism &&
      (a.bgp.getD {}).isTrackableLocal && (b.bgp.getD {}).isTrackableLocal)

def polsOf (r : Router) (p : BgpProcess) : List (RoutingPolicy × OriginMechanism) :=
  (bgpOrigination r.config p).filterMap fun (name, mech) =>
    (name.bind r.config.routingPolicies.find?).map (·, mech)

def rootB : Bool :=
  decide (root < N.size) &&
  match N.routers[root]? with
  | none => false
  | some r =>
    match r.bgp with
    | none => false
    | some p =>
      let st := Bgp.ribSettings p
      -- domination of the routes the root originates
      ((U root).all fun c => !blk c.network || selfB c ||
        (U root).all fun s => !blk s.network || !selfB s ||
          (hlocB st c s && hlocB st s c && decide (Bgp.prefCmp c s < 0) &&
            decide (Bgp.prefCmp s c > 0))) &&
      -- origination
      ((U root).all fun x => !blk x.network || x.nonRouting ||
        (polsOf r p).any fun (pol, mech) => match Bgp.redistribute r.config p pol mech x with
          | .ok (some y) => selfB y
          | _ => false) &&
      ((U root).all fun x => (polsOf r p).all fun (pol, mech) =>
        match Bgp.redistribute r.config p pol mech x with
          | .ok (some y) => !blk y.network || selfB y
          | _ => true) &&
      r.base.any (fun c => blk c.network && !c.nonRouting)

end

/-! ## The fat tree's data -/

def UArr : Array (Array Route) := iterU network 7

/-- The routes for the destination router `i` can hold. -/
def Uc (i : Nat) : Array Route := UArr.getD i #[]

/-- The root: `edge0_0`. -/
def rootC : Nat := (network.routers.findIdx? (·.config.hostname == "edge0_0")).getD 0

def treeC : Array (Option (Nat × Nat)) := bfs network Uc rootC 6

def lvlC (i : Nat) : Nat := ((treeC[i]?).join.map (·.1)).getD 0
def parC (i : Nat) : Nat := ((treeC[i]?).join.map (·.2)).getD 0

end FatTree.Guarded.K12.Proof
