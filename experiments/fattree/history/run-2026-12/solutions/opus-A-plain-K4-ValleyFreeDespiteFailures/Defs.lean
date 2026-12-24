import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import LeanBatfishLib

/-! Computed data for the proof: the routes for the destination each router can hold. -/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model

/-- The block: the destination prefix only. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

/-- What router `i` gets from the routes `xs` of router `l.sender` over link `l`. -/
def sendOne (i : Router) (l : BgpLink) (x : Route) : Array Route :=
  match network.routers[l.sender]? with
  | none => #[]
  | some k =>
    let s := l.session.reverse
    let imp : EvalM (Option Route) → Array Route := fun e => match e with
      | .ok (some y) => match Bgp.importRoute i.config l.session y with
        | .ok (some z) => #[z]
        | _ => #[]
      | _ => #[]
    imp (Bgp.exportRoute k.config s x) ++
      (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x fun g =>
        (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
          gr.attributePolicy.bind k.config.routingPolicies.find?))

/-- The routes a router originates for the block. -/
def seed (r : Router) : Array Route :=
  let base := r.base.filter (blk ·.network)
  let red := match r.bgp with
    | none => #[]
    | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | none => acc
      | some pol => base.foldl (init := acc) fun acc x =>
        match Bgp.redistribute r.config p pol mech x with
        | .ok (some y) => if blk y.network then acc.push y else acc
        | _ => acc
  base ++ red

/-- One round: from the frontier `F`, the new routes of each router, not in `U`. -/
def round (U F : Array (Array Route)) : Array (Array Route) :=
  network.routers.map fun r =>
    let seen : Std.HashSet Route := Std.HashSet.ofArray (U.getD r.index #[])
    let (_, out) := r.bgpLinks.foldl (init := (seen, (#[] : Array Route))) fun (seen, out) l =>
      (F.getD l.sender #[]).foldl (init := (seen, out)) fun (seen, out) x =>
        if !blk x.network then (seen, out) else
        (sendOne r l x).foldl (init := (seen, out)) fun (seen, out) z =>
          if !blk z.network || seen.contains z then (seen, out) else (seen.insert z, out.push z)
    out

def closure : Nat → Array (Array Route) → Array (Array Route) → Array (Array Route)
  | 0, U, _ => U
  | n + 1, U, F =>
    let N := round U F
    if N.all (·.isEmpty) then U else
    closure n (U.zipWith (· ++ ·) N) N

def U0 : Array (Array Route) := network.routers.map seed

def Uarr : Array (Array Route) := closure 40 U0 U0

def U (i : Nat) : Array Route := Uarr.getD i #[]

end FatTree.Plain.K4.Sol

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model

/-- The AS-path length used in best-path selection. -/
def plen (r : Route) : Nat := (r.bgp.getD {}).asPath.length

/-- Distances from `edge0_0` (index 12) along BGP sessions. -/
def distStep (d : Array Nat) : Array Nat :=
  (Array.range network.size).map fun i =>
    ((network.routers.getD i default).bgpLinks.map fun l => d.getD l.sender 100 + 1).foldl min
      (d.getD i 100)

def distIter : Nat → Array Nat
  | 0 => (Array.range network.size).map fun i => if i = 12 then 0 else 100
  | n + 1 => distStep (distIter n)

def distArr : Array Nat := distIter 25

def dist (i : Nat) : Nat := distArr.getD i 100

/-- The routers that keep a shortest path to `edge0_0` when the links `F` fail. -/
def robStep (F : List (Fin network.size × Fin network.size)) (R : Array Bool) : Array Bool :=
  (Array.range network.size).map fun i =>
    i == 12 || (network.routers.getD i default).bgpLinks.any fun l =>
      R.getD l.sender false && dist l.sender + 1 == dist i &&
        !(FatTree.bothWays network F).any fun (u, v) => u.val == l.sender && v.val == i

def robIter (F : List (Fin network.size × Fin network.size)) : Nat → Array Bool
  | 0 => Array.replicate network.size false
  | n + 1 => robStep F (robIter F n)

def rob (F : List (Fin network.size × Fin network.size)) (i : Nat) : Bool :=
  (robIter F 25).getD i false

def isEdgeB (i : Fin network.size) : Bool := FatTree.tier (FatTree.hostOf network i) == some 0

/-- The check on a set of failed links. -/
def robOk (F : List (Fin network.size × Fin network.size)) : Bool :=
  (List.finRange network.size).all fun i =>
    (!isEdgeB i || rob F i) &&
    (!rob F i || i.val == 12 || network.routers[i].bgpLinks.any fun l =>
      rob F l.sender && dist l.sender + 1 == dist i &&
        !(FatTree.bothWays network F).any fun (u, v) => u.val == l.sender && v.val == i.val)

/-- Tiers that go up then down. -/
def utdB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def valleyFreeB (i : Fin network.size) (r : Route) : Bool :=
  match FatTree.pathTiers network i r with
  | some l => utdB l
  | none => false

/-- Next hops of routes received by router `i` resolve through one of its base routes. -/
def resolvesB (i : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => i.base.any fun b => b.network == Prefix.make nh ⟨31, by decide⟩ && !b.nonRouting
  | _ => true

end FatTree.Plain.K4.Sol

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model

/-- The connected route of `edge0_0` for the destination. -/
def c0 : Route := ((network.routers.getD 12 default).base.filter (blk ·.network)).getD 0 default

/-- What a link carries: routes received over `l` come from `l`'s neighbor, one AS longer. -/
def linkB (i : Fin network.size) (l : BgpLink) : Bool :=
  (U l.sender).all fun x => !blk x.network ||
    (sendOne network.routers[i] l x).all fun z =>
      i.val != 12 && (z.bgp.map (·.receivedFrom)) == some (.ip l.session.remoteIp) &&
        plen z ≤ plen x + 1

/-- A shortest route of the neighbor is exported and imported over `l`, and resolves. -/
def exportB (i : Fin network.size) (l : BgpLink) : Bool :=
  dist l.sender + 1 != dist i ||
    (U l.sender).all fun x => !blk x.network || dist l.sender < plen x || !x.bgp.isSome ||
      match network.routers[l.sender]? with
      | some k => match Bgp.exportRoute k.config l.session.reverse x with
        | .ok (some e) => match Bgp.importRoute network.routers[i].config l.session e with
          | .ok (some z) => resolvesB network.routers[i] z && blk z.network
          | _ => false
        | _ => false
      | none => false

def shortB (i : Fin network.size) (s : Route) : Bool := blk s.network && plen s ≤ dist i

/-- Shorter routes beat longer ones. -/
def domB (i : Fin network.size) : Bool :=
  let S := (U i).filter (shortB i)
  (U i).all fun c => !blk c.network || plen c ≤ dist i || S.all fun s =>
    decide (Bgp.prefCmp c s < 0) && decide (Bgp.prefCmp s c > 0) &&
      !(c.bgp.getD {}).isTrackableLocal && !(s.bgp.getD {}).isTrackableLocal

def learnB (i : Fin network.size) : Bool :=
  let r := network.routers[i]
  r.base.all (outsideB blk ·.network) &&
  (U i).all (fun x => !blk x.network || (x.bgp.isSome && x.isBgpRoute && !x.nonRouting)) &&
  domB i && r.bgpLinks.all (exportB i)

def originB : Bool :=
  let r := network.routers.getD 12 default
  (U 12).all (fun x => !blk x.network || (plen x == 0 && (x.nonRouting || x == c0) &&
    (!x.nonRouting || (x.bgp.isSome && (x.bgp.map (·.receivedFrom)) == some .self)))) &&
  r.base.contains c0 && blk c0.network && !c0.nonRouting &&
  match r.bgp with
  | some p => (bgpOrigination r.config p).any fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => match Bgp.redistribute r.config p pol mech c0 with
        | .ok (some _) => true
        | _ => false
      | none => false
  | none => false

def valleyB (i : Fin network.size) : Bool :=
  !isEdgeB i || (U i).all fun x => !blk x.network || dist i < plen x || valleyFreeB i x

def routerB (i : Fin network.size) : Bool :=
  let r := network.routers[i]
  r.index == i.val && r.bgp.isSome && r.announcements.isEmpty &&
  (r.bgp.map (·.aggregates.isEmpty)).getD false &&
  (r.bgp.map fun p => !(Bgp.ribSettings p).multipath).getD false &&
  r.config.exportBgpFromBgpRib &&
  (r.bgpLinks.all fun l => r.bgpLinks.all fun l' =>
    l.session.remoteIp != l'.session.remoteIp || l.sender == l'.sender) &&
  (r.bgpLinks.all fun l => l.sender < network.size) &&
  r.bgpLinks.all (linkB i) &&
  (i.val == 12 || learnB i) && valleyB i

end FatTree.Plain.K4.Sol
