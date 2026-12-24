import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Computations for the proof of `reach`

* Leaves: routers whose export policies refuse the destination on every session (the edge
  routers other than `edge0_0`). They send nothing for the destination.
* `C i`: the routes a router that is not a leaf may select for the destination, computed as
  a fixpoint of what it originates and what it imports of what its neighbors may select.
* Ranks: the distance from `edge0_0` along links on which every route of `C` gets through.
* `allChecks`: the conditions the proof needs, evaluated once.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model Policy Reasoning

/-- The block of networks of the proof: the destination only. -/
def blk (n : Prefix) : Bool := n == FatTree.dst

def addNew (acc : Array Route) (y : Route) : Array Route :=
  if acc.contains y then acc else acc.push y

/-- The export policy `name` of `c` refuses every route for the destination. -/
def silentB (c : Configuration) (name : String) : Bool :=
  match c.routingPolicies.find? name with
  | some P => (accCall c policyFuel P).safe &&
    match (accCall c policyFuel P).accepted with
    | some rs => !rs.any (·.mem FatTree.dst)
    | none => false
  | none => false

/-- The routers that send nothing for the destination: every session out of them is silent.
Indexed by router; the root is never a leaf. -/
def computeLeaves (N : Network) (root : Nat) : Array Bool :=
  N.routers.foldl (init := (Array.range N.size).map (· != root)) fun acc r =>
    r.bgpLinks.foldl (init := acc) fun acc l =>
      match N.routers[l.sender]? with
      | some k => if silentB k.config l.session.reverse.localEnd.af.exportPolicy then acc
        else acc.set! l.sender false
      | none => acc

/-- What router `r` imports over link `l` from `k` of the routes `xs` that `k` exports. -/
def recv (r : Router) (l : BgpLink) (k : Router) (xs : Array Route) : Array Route :=
  xs.foldl (init := #[]) fun acc x =>
    if !blk x.network then acc else
    match Bgp.exportRoute k.config l.session.reverse x with
    | .ok (some y) => match Bgp.importRoute r.config l.session y with
      | .ok (some z) => if blk z.network then addNew acc z else acc
      | _ => acc
    | _ => acc

/-- What router `r` may originate from the routes `xs` of its main RIB. -/
def orig (r : Router) (xs : Array Route) : Array Route :=
  match r.bgp with
  | none => #[]
  | some p =>
    (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | none => acc
      | some pol => xs.foldl (init := acc) fun acc x =>
        if !blk x.network then acc else
        match Bgp.redistribute r.config p pol mech x with
        | .ok (some y) => if blk y.network then addNew acc y else acc
        | _ => acc

/-- The routes for the destination among the base routes of `r`. -/
def baseIn (r : Router) : Array Route := r.base.filter (blk ·.network)

/-- One round of the fixpoint of `C`. -/
def roundC (N : Network) (leaf : Array Bool) (C : Array (Array Route)) : Array (Array Route) :=
  N.routers.mapIdx fun i r =>
    if leaf.getD i true then #[] else
    let own := C.getD i #[]
    let acc := (orig r (baseIn r ++ own)).foldl addNew own
    r.bgpLinks.foldl (init := acc) fun acc l =>
      if leaf.getD l.sender true then acc else
      match N.routers[l.sender]? with
      | some k => (recv r l k (C.getD l.sender #[])).foldl addNew acc
      | none => acc

def fixC (N : Network) (leaf : Array Bool) : Nat → Array (Array Route) → Array (Array Route)
  | 0, C => C
  | fuel + 1, C =>
    let C' := roundC N leaf C
    if C'.map (·.size) == C.map (·.size) then C else fixC N leaf fuel C'

def computeC (N : Network) (leaf : Array Bool) : Array (Array Route) :=
  fixC N leaf 30 (N.routers.map fun _ => #[])

/-! ## Checks -/

/-- Route `y` for the destination is among `Ci`. -/
def fitsC (Ci : Array Route) (y : Route) : Bool := !blk y.network || Ci.contains y

/-- The candidates of a router that is not a leaf for the destination are among `C`. -/
def candOK (N : Network) (leaf : Nat → Bool) (C : Nat → Array Route) (i : Nat) (r : Router) :
    Bool :=
  r.announcements.isEmpty &&
  (match r.bgp with
    | some p =>
      p.aggregates.isEmpty &&
      (bgpOrigination r.config p).all fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => (baseIn r ++ C i).all fun x => !blk x.network ||
            match Bgp.redistribute r.config p pol mech x with
            | .ok (some y) => fitsC (C i) y
            | _ => true
        | none => true
    | none => false) &&
  r.bgpLinks.all fun l =>
    match N.routers[l.sender]? with
    | some k =>
      if leaf l.sender then silentB k.config l.session.reverse.localEnd.af.exportPolicy else
      (C l.sender).all fun u => !blk u.network ||
        match Bgp.exportRoute k.config l.session.reverse u with
        | .ok (some e) => match Bgp.importRoute r.config l.session e with
          | .ok (some z) => fitsC (C i) z
          | _ => true
        | _ => true
    | none => false

/-- The checks on every router: the parts of the model the proof does not deal with are
absent. -/
def shapeOK (N : Network) (r : Router) : Bool :=
  r.ospf.isNone && r.isis.isNone && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty && r.config.exportBgpFromBgpRib &&
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.bgpLinks.all fun l => decide (l.sender < N.size) && !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty

/-- The next hop of `z` resolves in a main RIB that has routes for the prefixes of the base
routes of `r`. -/
def resolvesBase (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate || r.base.any fun b =>
      !b.nonRouting && b.network == Prefix.make nh b.network.len
  | _ => true

/-- Every route of `C k` for the destination reaches `r` over `l` from `k`. -/
def linkOK (N : Network) (C : Nat → Array Route) (r : Router) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | some k =>
    (C l.sender).all fun u => !blk u.network ||
      match Bgp.exportRoute k.config l.session.reverse u with
      | .ok (some e) => match Bgp.importRoute r.config l.session e with
        | .ok (some z) => blk z.network && resolvesBase r z
        | _ => false
      | _ => false
  | none => false

/-- Whatever route of `Ci` the router selects for the destination, it sends it on. -/
def keepOK (r : Router) (Ci : Array Route) : Bool :=
  Ci.all fun u => !blk u.network ||
    (r.config.exportBgpFromBgpRib && u.bgp.map (·.receivedFrom) == some .self) ||
    (!u.nonRouting && r.base.all (!blk ·.network) &&
      Ci.all fun v => !blk v.network || v.nonRouting ||
        !Rib.morePreferred (Rib.mainPreference v) (Rib.mainPreference u))

/-- The router originates the destination from a base route. -/
def rootOK (r : Router) : Bool :=
  match r.bgp with
  | none => false
  | some p => (bgpOrigination r.config p).any fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | none => false
    | some pol => r.base.any fun b =>
      blk b.network && !b.nonRouting && b.admin == 0 && b.metric == 0 &&
        match Bgp.redistribute r.config p pol mech b with
        | .ok (some y) => blk y.network
        | _ => false

def infRank : Nat := 1000000

/-- One round of ranks: a router is one more than the best neighbor, not a leaf, it hears
from. -/
def rankRound (N : Network) (leaf : Array Bool) (C : Nat → Array Route) (rk : Array Nat) :
    Array Nat :=
  N.routers.mapIdx fun i r =>
    r.bgpLinks.foldl (init := rk.getD i infRank) fun m l =>
      let s := rk.getD l.sender infRank
      if s + 1 < m && !leaf.getD l.sender true && linkOK N C r l then s + 1 else m

def ranks (N : Network) (leaf : Array Bool) (C : Nat → Array Route) (root : Nat) :
    Nat → Array Nat
  | 0 => (Array.range N.size).map fun i => if i == root then 0 else infRank
  | n + 1 => rankRound N leaf C (ranks N leaf C root n)

/-- The router has a parent of lower rank, not a leaf, from which it hears. -/
def parentOK (N : Network) (leaf : Nat → Bool) (C : Nat → Array Route) (rk : Nat → Nat)
    (i : Nat) (r : Router) : Bool :=
  r.bgpLinks.any fun l => decide (rk l.sender < rk i) && !leaf l.sender && linkOK N C r l

/-- All the checks of the proof. -/
def allChecks (N : Network) (leaf : Nat → Bool) (C : Nat → Array Route) (rk : Nat → Nat)
    (root : Nat) : Bool :=
  N.stepCheck && N.routers.all fwdRouterB &&
  (List.range N.size).all (fun i => (N.routers.getD i default).index == i) &&
  N.routers.all (shapeOK N) &&
  (List.range N.size).all (fun i => leaf i || candOK N leaf C i (N.routers.getD i default)) &&
  (List.range N.size).all (fun i => leaf i || keepOK (N.routers.getD i default) (C i)) &&
  decide (root < N.size) && !leaf root && rootOK (N.routers.getD root default) &&
  (List.range N.size).all (fun i => i == root || parentOK N leaf C rk i (N.routers.getD i default))

end FatTree.Trial
