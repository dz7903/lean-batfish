import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Wan
import experiments.fattree.runs.trial.Live

/-!
# The planes of the fat tree, and the checks computed on the network

Every link of the fat tree has an aggregation router at one end; its *plane* is the index `i`
of that router `aggr<p>_<i>`. The 10 planes partition the links, so with at most 9 failed links
one plane has none. In plane `j`, every edge router is reached from `edge0_0` along a tree:
`edge0_0 → aggr0_j → core<10j> → aggr<p>_j → edge<p>_x`, and `aggr0_j → edge0_x`.
-/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model



def host (net : Network) (v : Nat) : String := (net.routers[v]?.map (·.config.hostname)).getD ""

/-- The index `i` of `aggr<p>_<i>`. -/
def aggrIdx (h : String) : Option Nat :=
  if h.startsWith "aggr" then ((h.splitOn "_")[1]?).bind String.toNat? else none

/-- The pod `p` of `aggr<p>_<i>` or `edge<p>_<x>`. -/
def podOf (h : String) : Option Nat := (((h.drop 4).toString.splitOn "_")[0]?).bind String.toNat?

def coreNum (h : String) : Option Nat :=
  if h.startsWith "core" then (h.drop 4).toString.toNat? else none

/-- The plane of the link between routers `u` and `v`. -/
def planeOf (net : Network) (u v : Nat) : Nat := ((aggrIdx (host net u)).orElse fun _ => aggrIdx (host net v)).getD 100

/-- The parent of a router in the tree of plane `j`, by hostname. -/
def parentName (j : Nat) (h : String) : Option String :=
  if h == "edge0_0" then none
  else if h.startsWith "edge" then (podOf h).map fun p => s!"aggr{p}_{j}"
  else if h.startsWith "aggr" then
    if aggrIdx h == some j then
      if podOf h == some 0 then some "edge0_0" else some s!"core{10 * j}"
    else none
  else if h.startsWith "core" then
    if (coreNum h).map (· / 10) == some j then some s!"aggr0_{j}" else none
  else none

/-- The rank of a router in the trees: the length of its path from `edge0_0`. -/
def rankOf (h : String) : Nat :=
  if h == "edge0_0" then 0
  else if h.startsWith "edge" then (if podOf h == some 0 then 2 else 4)
  else if h.startsWith "aggr" then (if podOf h == some 0 then 1 else 3)
  else 2

def rank (net : Network) (v : Nat) : Nat := rankOf (host net v)

def parent (net : Network) (j v : Nat) : Option Nat :=
  (parentName j (host net v)).bind fun h => (net.find? h).map (·.val)

def parentLink (net : Network) (j v : Nat) : Option BgpLink :=
  (parent net j v).bind fun u => (net.routers[v]?).bind fun r => r.bgpLinks.find? (·.sender == u)

def root : Nat := 300

/-- A route learned with this next hop resolves at router `r` (once its main RIB has its
connected routes). -/
def resolvedB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate || connCovers r nh
  | _ => true

/-- Every route for the destination with BGP attributes that `k` may hold, sent over link `l`
to `r`, is imported by `r` with a next hop that resolves. -/
def hopB (U : Nat → Array Route) (r k : Router) (l : BgpLink) : Bool :=
  (U l.sender).all fun x => !dstB x.network || (!x.bgp.isSome ||
    match Bgp.exportRoute k.config l.session.reverse x with
    | .ok (some y) => match Bgp.importRoute r.config l.session y with
      | .ok (some z) => dstB z.network && resolvedB r z
      | _ => false
    | _ => false)

/-- What a router that is not the origin needs: no base route for the destination, no
multipath, and every route for the destination it may hold is a routing BGP route. -/
def childB (U : Nat → Array Route) (v : Nat) (r : Router) : Bool :=
  r.base.all (fun b => !dstB b.network) &&
  (match r.bgp with
   | some p => !(Bgp.ribSettings p).multipath
   | none => false) &&
  (U v).all fun x => !dstB x.network || (!x.nonRouting && x.bgp.isSome)

/-- The check of router `v` in the tree of plane `j`. -/
def parentOk (net : Network) (U : Nat → Array Route) (j v : Nat) : Bool :=
  match parent net j v, parentLink net j v, net.routers[v]? with
  | some u, some l, some r =>
    match net.routers[u]? with
    | some k =>
      l.sender == u && rank net u < rank net v &&
      (u == root || (parent net j u).isSome) && planeOf net u v == j && planeOf net v u == j &&
      k.bgp.isSome && !l.session.reverse.additionalPaths && hopB U r k l && childB U v r && v != root
    | none => false
  | _, _, _ => false

end FatTree.Open.K20.Trial
