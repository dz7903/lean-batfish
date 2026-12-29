import experiments.fattree.runs.trial.K4Checks

/-!
# The predicates for the network with 4 regions

`goodB t i r`: what a route for the announced prefix looks like at router `i` when the WAN
announces it with AS paths of class `t`: a BGP route, marked external (`65003:1`), of class
`t` only, without `NO_EXPORT`/`NO_ADVERTISE`, marked as gone down (`65000:1`) unless `i` is a
gateway, and with an AS path made of ASes of routers of higher tiers followed by a path the WAN
may announce (`64500` then ASes outside the network).

`choice t i`: for each router that is not a gateway, the index of one of its BGP links from a
router of the tier above that is open to class `t`.
-/

namespace Trial.K4

open LeanBatfish LeanBatfish.Model Company

/-- 0 for gateways, 1 for hubs, 2 for distribution routers, 3 for branch routers. -/
def rankOf (i : Fin N.size) : Nat := 3 - (tier (hostOf N i)).getD 0

/-- The AS of router `i`, as its sessions see it. -/
def asOf (i : Fin N.size) : Nat := (N.routers[i].bgpLinks[0]?.map (·.session.localAs)).getD 0

/-- The ASes of the routers of higher tiers than `i`. -/
def higherAs (i : Fin N.size) : List Nat :=
  ((List.finRange N.size).filter fun k => rankOf k < rankOf i).map asOf

def pathShapeB (i : Fin N.size) (path : AsPath) : Bool :=
  let l := path.toList
  l.all (fun s => s.asns.size == 1) &&
  (let ns := l.map (fun s => s.asns[0]!)
   (ns.takeWhile (· ≥ 4200000000)).all (higherAs i).contains &&
   match ns.dropWhile (· ≥ 4200000000) with
   | 64500 :: asns => asns.all fun a => 0 < a && a < 4200000000
   | _ => false)

def classB (t : Nat) (r : Route) : Bool :=
  (List.range' 1 6).all fun u => match regexFind (classRegex u) r.asPath.render with
    | .ok b => b == (u == t)
    | .error _ => false

def goodB (t : Nat) (i : Fin N.size) (r : Route) : Bool :=
  r.isBgpRoute && (communitiesOf r).contains externalTag && classB t r &&
  !(communitiesOf r).contains Bgp.noExport && !(communitiesOf r).contains Bgp.noAdvertise &&
  (rankOf i == 0 || (communitiesOf r).contains downTag) && pathShapeB i r.asPath

end Trial.K4
