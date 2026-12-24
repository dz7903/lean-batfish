import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import LeanBatfishLib

/-! Computed data for the proof: the routes each router may hold for the destination. -/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model

/-- The block: the destination prefix only. -/
def blk (n : Prefix) : Bool := n == FatTree.dst

def optRoutes (e : EvalM (Option Route)) : Array Route :=
  match e with
  | .ok (some y) => if blk y.network then #[y] else #[]
  | _ => #[]

def addAll (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun acc y => if acc.contains y then acc else acc.push y) acc

/-- What router `r` may get in the block, given what every router may hold. -/
def grow (N : Network) (U : Array (Array Route)) (r : Router) : Array Route := Id.run do
  let mut acc := (U.getD r.index #[])
  acc := addAll acc (r.base.filter (blk ·.network))
  match r.bgp with
  | some p =>
    for (name, mech) in bgpOrigination r.config p do
      match name.bind r.config.routingPolicies.find? with
      | some pol =>
        for x in U.getD r.index #[] do
          acc := addAll acc (optRoutes (Bgp.redistribute r.config p pol mech x))
      | none => pure ()
  | none => pure ()
  for l in r.bgpLinks do
    match N.routers[l.sender]? with
    | some k =>
      let s := l.session.reverse
      for x in U.getD l.sender #[] do
        let imp : EvalM (Option Route) → Array Route := fun e => match e with
          | .ok (some y) => optRoutes (Bgp.importRoute r.config l.session y)
          | _ => #[]
        acc := addAll acc (imp (Bgp.exportRoute k.config s x))
        if !x.isBgpRoute then
          acc := addAll acc (imp (Bgp.exportMainRibRoute k.config s x fun g =>
            (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
              gr.attributePolicy.bind k.config.routingPolicies.find?))
    | none => pure ()
  return acc

def growAll (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map (grow N U)

def fix (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n + 1, U => let V := growAll N U; if V.map (·.size) == U.map (·.size) then U else fix N n V

end FatTree.Guarded.K12.Trial

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model

/-- The routes each router may hold in the block. -/
def UArr : Array (Array Route) := fix network 20 (network.routers.map fun _ => #[])

def U (i : Nat) : Array Route := UArr.getD i #[]

def menu (_ : Nat) (_ : Ip) : Array Route := #[]

def idx (name : String) : Nat := (network.routers.findIdx? (·.config.hostname == name)).getD 0

def E : Nat := idx "edge0_0"

/-- A list of tiers climbs then descends. -/
def utdB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin network.size) (r : Route) : Bool :=
  match FatTree.pathTiers network i r with
  | some l => utdB l
  | none => false

def valleyCheck : Bool :=
  (List.finRange network.size).all fun i => (U i.val).all fun r => !blk r.network || vfB i r

/-- Facts about each router used by the liveness argument. -/
def routerFacts (r : Router) : Bool :=
  r.config.keepsAdmin && r.announcements.isEmpty && r.externalPeers.isEmpty &&
  (match r.bgp with
   | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
   | none => false) &&
  r.bgpLinks.all (fun l => 20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))

/-- A base route that makes `nh` resolvable. -/
def baseResolves (r : Router) (nh : Ip) : Bool :=
  r.base.any fun c => !c.nonRouting && !c.nonForwarding && c.admin == 0 && c.metric == 0 &&
    c.network == Prefix.make nh c.network.len

/-- Every route of `U k` in the block that may be a best path of `k` gets over session `l` to
router `r` as a candidate. -/
def goodLinkIn (rs : Array Router) (r : Router) (l : BgpLink) : Bool :=
  match rs[l.sender]? with
  | none => false
  | some k =>
    match k.bgp with
    | none => false
    | some p =>
    let s := l.session.reverse
    !s.additionalPaths &&
    (U l.sender).all fun x => !blk x.network || (!x.nonRouting && x.admin < 20) ||
      ((s.advertiseInactive || (k.config.exportBgpFromBgpRib && (x.bgp.map (·.receivedFrom)) == some .self) ||
        Bgp.isReflectable x p.clientToClientReflection s ||
        (k.base.all (outsideB blk ·.network) && !x.nonRouting)) &&
      match Bgp.exportRoute k.config s x with
      | .ok (some y) => match Bgp.importRoute r.config l.session y with
        | .ok (some z) => match z.nextHop with
          | .ip nh => baseResolves r nh
          | _ => false
        | _ => false
      | _ => false)

def goodLink (r : Router) (l : BgpLink) : Bool := goodLinkIn network.routers r l

/-- The hop from `k` to `r` is good. -/
def goodHop (k r : Nat) : Bool :=
  match network.routers[r]? with
  | some rr => rr.bgpLinks.any fun l => l.sender == k && goodLink rr l
  | none => false

def aggr (p i : Nat) : Nat := idx s!"aggr{p}_{i}"
def core (c : Nat) : Nat := idx s!"core{c}"

/-- For an edge router, families of paths from `E`: one family for each aggregation router
of its pod. -/
def families (e : Nat) : List (List (List (Nat × Nat))) :=
  let host := network.routers[e]!.config.hostname
  let pod := ((host.drop 4).takeWhile (· != '_')).toString.toNat!
  if pod == 0 then
    (List.range 6).map fun i => [[(E, aggr 0 i), (aggr 0 i, e)]]
  else
    (List.range 6).map fun i => (List.range 6).map fun j =>
      [(E, aggr 0 i), (aggr 0 i, core (6 * i + j)), (core (6 * i + j), aggr pod i), (aggr pod i, e)]

def chainB : Nat → List (Nat × Nat) → Nat → Bool
  | a, [], b => a == b
  | a, h :: hs, b => h.1 == a && chainB h.2 hs b

/-- The family a link belongs to, in either direction. -/
def optOf (fams : List (List (List (Nat × Nat)))) (u v : Nat) : Option Nat :=
  (List.range fams.length).find? fun j =>
    (fams.getD j []).any fun alt => alt.any fun h => (h.1 == u && h.2 == v) || (h.1 == v && h.2 == u)

def edgeCheck (e : Nat) : Bool :=
  let fams := families e
  fams.length == 6 &&
  (List.range 6).all fun j =>
    let fam := fams.getD j []
    !fam.isEmpty && fam.all fun alt => chainB E alt e && alt.all fun h =>
      goodHop h.1 h.2 && optOf fams h.1 h.2 == some j && optOf fams h.2 h.1 == some j

def isEdgeB (i : Fin network.size) : Bool := FatTree.tier (FatTree.hostOf network i) == some 0

def edgesCheck : Bool :=
  (List.finRange network.size).all fun i => !isEdgeB i || i.val == E || edgeCheck i.val

end FatTree.Guarded.K12.Trial
