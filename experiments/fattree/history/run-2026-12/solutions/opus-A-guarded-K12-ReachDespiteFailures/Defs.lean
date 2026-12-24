import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import LeanBatfishLib

/-!
# Computed data for the proof

* `U`: for each router, the routes for the destination it can ever hold (a fixpoint of
  origination, export and import), checked closed by `Network.blockRouterCheck`.
* `grp`: the group of a link, the index of its aggregation router. The groups partition the
  links of the fabric.
* `certB`: a session on which every route of `U` of the sender for the destination is
  exported, imported, and resolves through a connected route of the receiver.
* `reachL`: the routers reached from `edge0_0` by certified links of one group.
-/

namespace FatTree.Guarded.K12.Sol

open LeanBatfish LeanBatfish.Model FatTree

/-- The block of the destination. -/
def blk (p : Prefix) : Bool := p == dst

def okSome : EvalM (Option Route) → Option Route
  | .ok (some y) => some y
  | _ => none

def addNew (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if a.contains y then a else a.push y) acc

/-- The routes in the block router `r` can get from the tables `V`. -/
def gain (V : Array (Array Route)) (r : Router) : Array Route := Id.run do
  let mut out := r.base.filter (blk ·.network)
  if let some p := r.bgp then
    for (name, mech) in bgpOrigination r.config p do
      if let some pol := name.bind r.config.routingPolicies.find? then
        for x in V[r.index]! do
          if blk x.network then
            if let some y := okSome (Bgp.redistribute r.config p pol mech x) then out := out.push y
  for l in r.bgpLinks do
    let k := network.routers[l.sender]!
    let s := l.session.reverse
    for x in V[l.sender]! do
      if blk x.network then
        if let some e := okSome (Bgp.exportRoute k.config s x) then
          if let some z := okSome (Bgp.importRoute r.config l.session e) then out := out.push z
        if !x.isBgpRoute then
          if let some e := okSome (Bgp.exportMainRibRoute k.config s x fun g =>
              (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                gr.attributePolicy.bind k.config.routingPolicies.find?) then
            if let some z := okSome (Bgp.importRoute r.config l.session e) then out := out.push z
  return out

def iter (V : Array (Array Route)) : Array (Array Route) :=
  network.routers.map fun r => addNew V[r.index]! (gain V r)

def fix : Nat → Array (Array Route) → Array (Array Route)
  | 0, V => V
  | n+1, V => let W := iter V; if W.map (·.size) == V.map (·.size) then V else fix n W

def U0 : Array (Array Route) := fix 20 (Array.replicate network.size #[])

def U (i : Nat) : Array Route := U0.getD i #[]

def menu (_ : Nat) (_ : Ip) : Array Route := #[]

/-- The index of `edge0_0`. -/
def e00 : Nat := match network.find? "edge0_0" with
  | some i => i.val
  | none => 0

/-- The group of the link from `u` to `v`: the index of its aggregation router. -/
def grpOf (h : String) : Nat := h.back.toNat - '0'.toNat

def grp (u v : Nat) : Nat :=
  let hu := (network.routers.getD u default).config.hostname
  let hv := (network.routers.getD v default).config.hostname
  if hu.startsWith "aggr" then grpOf hu else if hv.startsWith "aggr" then grpOf hv else 100

/-- Route `z` resolves through a connected route of router `r`. -/
def resolvesB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => r.base.any fun c => !c.nonRouting && c.network == Prefix.make nh c.network.len
  | _ => false

/-- A route that may be a BGP candidate: not routing, or of distance at least 20. -/
def candB (x : Route) : Bool := x.nonRouting || decide (20 ≤ x.admin)

/-- The session `l` of router `j` passes every route of the sender's `U` in the block. -/
def certB (j : Nat) (l : BgpLink) : Bool :=
  let r := network.routers.getD j default
  match network.routers[l.sender]? with
  | none => false
  | some k => (U l.sender).all fun x => !blk x.network || !candB x ||
      match Bgp.exportRoute k.config l.session.reverse x with
      | .ok (some e) => match Bgp.importRoute r.config l.session e with
        | .ok (some z) => z.network == dst && resolvesB r z
        | _ => false
      | _ => false

def reachL (g : Nat) : Nat → List Nat
  | 0 => [e00]
  | f+1 =>
    let R := reachL g f
    (List.range network.size).filter fun j => R.contains j ||
      ((network.routers.getD j default).bgpLinks.any fun l =>
        R.contains l.sender && grp l.sender j == g && grp j l.sender == g && certB j l)

end FatTree.Guarded.K12.Sol
