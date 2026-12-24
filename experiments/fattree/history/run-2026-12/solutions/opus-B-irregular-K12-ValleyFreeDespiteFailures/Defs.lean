import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import LeanBatfishLib

/-!
# Computed objects for the 12-pod `irregular` fat tree

* `blk`: the block of the destination prefix.
* `Ufin`: for each router, the routes for the destination it may ever hold, computed as a
  closure of what routers originate and pass on (checked afterwards by `blockRouterCheck`).
-/

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model FatTree

/-- The block: the destination prefix only. -/
def blk (p : Prefix) : Bool := p == dst

/-- The result of a step, if it gives a route. -/
def okSome : EvalM (Option Route) → Option Route
  | .ok (some y) => some y
  | _ => none

/-- What router `k` sends of `x` over `s`, imported over `s'` by configuration `c`. -/
def sendImp (k : Router) (s : Bgp.Session) (c : Configuration) (s' : Bgp.Session) (x : Route) :
    Array Route :=
  let imp (e : EvalM (Option Route)) : Array Route := match okSome e with
    | some y => (okSome (Bgp.importRoute c s' y)).toArray
    | none => #[]
  imp (Bgp.exportRoute k.config s x) ++
    (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x fun g =>
      (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
        gr.attributePolicy.bind k.config.routingPolicies.find?))

def addAll (acc xs : Array Route) : Array Route :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc.push x) acc

/-- One round of the closure for router `r`. -/
def growAt (U : Array (Array Route)) (r : Router) : Array Route :=
  let cur := U.getD r.index #[]
  let inb := cur.filter (blk ·.network)
  let base := r.base.filter (blk ·.network)
  let redis := match r.bgp with
    | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => acc ++ inb.filterMap fun x => okSome (Bgp.redistribute r.config p pol mech x)
        | none => acc
    | none => #[]
  let recv := r.bgpLinks.foldl (init := #[]) fun acc l =>
    match network.routers[l.sender]? with
    | some k => acc ++ ((U.getD l.sender #[]).filter (blk ·.network)).flatMap
        (sendImp k l.session.reverse r.config l.session)
    | none => acc
  addAll cur (base ++ redis ++ recv)

def growAll (U : Array (Array Route)) : Array (Array Route) := network.routers.map (growAt U)

def iter : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n + 1, U => iter n (growAll U)

/-- The routes for the destination each router may hold. -/
def Ufin : Array (Array Route) := iter 12 (network.routers.map fun _ => #[])

def U (i : Nat) : Array Route := Ufin.getD i #[]

/-- No announcements from outside. -/
def menu (_ : Nat) (_ : Ip) : Array Route := #[]

end FatTree.Irregular.K12.Sol
namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model FatTree LeanBatfish.Theory IndexedCBGraph

/-- The converged predicates: the router's connected routes resolve next hops (`conn`), the
origin's connected route to the destination is in its main RIB (`orig`), the router selects a
BGP route for the destination (`has`). -/
inductive Idx | conn | orig | has
  deriving DecidableEq, Hashable, Repr

/-- The next hop of `z` is covered by a connected route of `r`. -/
def nhOk (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => r.base.any fun b => !b.nonRouting && b.network == Prefix.make nh b.network.len
  | _ => false

/-- What `k` sends of `x` over the link `l` of `r` arrives as a route for the destination
whose next hop resolves once `r`'s connected routes are in. -/
def routeOk (k r : Router) (l : BgpLink) (x : Route) : Bool :=
  match okSome (Bgp.exportRoute k.config l.session.reverse x) with
  | some e => match okSome (Bgp.importRoute r.config l.session e) with
    | some z => z.network == dst && nhOk r z
    | none => false
  | none => false

section
variable (N : Network) (U : Nat → Array Route)

/-- The session over link `l` from `u` to `v` passes every route for the destination `u` may
select. -/
def linkOk (u v : Fin N.size) (l : BgpLink) : Bool :=
  l.sender == u.val && N.routers[u].bgp.isSome && !l.session.reverse.additionalPaths &&
    l.session.reverse.advertiseInactive &&
    (U u).all fun x => !blk x.network || x.admin == 0 || routeOk N.routers[u] N.routers[v] l x

def edgeOk (u v : Fin N.size) : Bool := N.routers[v].bgpLinks.any (linkOk N U u v)

def rootsN (o : Fin N.size) : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, concl := .conn }) ++
    [{ router := o, concl := .orig }, { router := o, own := [.orig], concl := .has }]

def edgesN : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap fun v => (N.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size then
      if l.sender ≠ v.val && edgeOk N U ⟨l.sender, h⟩ v then
        some { src := ⟨l.sender, h⟩, prem := .has, dst := v, own := [.conn], concl := .has }
      else none
    else none)

def targetsN : List (Fin N.size × Idx) :=
  ((List.finRange N.size).filter fun i => tier (hostOf N i) == some 0).map (·, .has)

end

theorem size_eq : network.size = 180 := by native_decide

/-- The origin `edge0_0`. -/
def o : Fin network.size := ⟨108, by rw [size_eq]; decide⟩

/-- Its connected route to the destination. -/
def c0 : Route := (U 108)[0]!

def roots := rootsN network o
def edges := edgesN network U
def targets := targetsN network

def cert (f : Fin network.size × Idx) : List Chain := findChains roots edges 6 f.1 f.2

end FatTree.Irregular.K12.Sol
