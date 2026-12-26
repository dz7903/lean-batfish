import experiments.fattree.runs.trial.Sound

/-!
# Computing a certificate for a destination

`computeU` computes the block invariant by propagation (with the over-approximations the
checks of `blockRouterCheck` make: main-RIB exports and redistribution of every route of the
block); `computeTree` grows the tree of links from the origin, breadth first, along links that
pass `edgeB`. `destCheck` checks the result with `certB`.
-/

namespace Trial

open LeanBatfish LeanBatfish.Model

/-- For each sender, the links on which it sends: (receiver, index of the link). -/
def outLinks (N : Network) : Array (Array (Nat × Nat)) := Id.run do
  let mut outs : Array (Array (Nat × Nat)) := Array.replicate N.size #[]
  for i in [0:N.size] do
    let r := N.routers[i]!
    for j in [0:r.bgpLinks.size] do
      let l := r.bgpLinks[j]!
      outs := outs.modify l.sender (·.push (i, j))
  return outs

def addRoute (U : Array (Array Route)) (work : Array (Nat × Route)) (i : Nat) (y : Route) :
    Array (Array Route) × Array (Nat × Route) :=
  if (U.getD i #[]).contains y then (U, work) else (U.modify i (·.push y), work.push (i, y))

/-- The routes for `d` that router `i`, holding `x`, gives itself by redistribution. -/
def originated (r : Router) (x : Route) : Array Route := Id.run do
  let some p := r.bgp | return #[]
  let mut out := #[]
  for (name, mech) in bgpOrigination r.config p do
    match name.bind r.config.routingPolicies.find? with
    | some pol =>
      match Bgp.redistribute r.config p pol mech x with
      | .ok (some y) => out := out.push y
      | _ => pure ()
    | none => pure ()
  return out

def attrPol (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- The routes router `k` holding `x` sends over link `l` of router `r`, as `r` imports them. -/
def sent (k r : Router) (l : BgpLink) (x : Route) : Array Route := Id.run do
  let mut out := #[]
  match Bgp.exportRoute k.config l.session.reverse x with
  | .ok (some e) => match Bgp.importRoute r.config l.session e with
    | .ok (some z) => out := out.push z
    | _ => pure ()
  | _ => pure ()
  if !x.isBgpRoute then
    match Bgp.exportMainRibRoute k.config l.session.reverse x (attrPol k) with
    | .ok (some e) => match Bgp.importRoute r.config l.session e with
      | .ok (some z) => out := out.push z
      | _ => pure ()
    | _ => pure ()
  return out

/-- The block invariant for `d`, by propagation (at most `fuel` routes processed). -/
def computeU (N : Network) (outs : Array (Array (Nat × Nat))) (d : Prefix) (fuel : Nat) :
    Array (Array Route) := Id.run do
  let mut U : Array (Array Route) := Array.replicate N.size #[]
  let mut work : Array (Nat × Route) := #[]
  for i in [0:N.size] do
    for b in N.routers[i]!.base do
      if b.network == d then
        (U, work) := addRoute U work i b
  let mut pos := 0
  for _ in [0:fuel] do
    if h : pos < work.size then
      let (k, x) := work[pos]
      pos := pos + 1
      let kr := N.routers[k]!
      for y in originated kr x do
        if y.network == d then (U, work) := addRoute U work k y
      for (i, j) in outs.getD k #[] do
        let r := N.routers[i]!
        let l := r.bgpLinks[j]!
        for z in sent kr r l x do
          if z.network == d then (U, work) := addRoute U work i z
    else break
  return U

/-- The tree of links from the origin, breadth first. -/
def computeTree (N : Network) (outs : Array (Array (Nat × Nat))) (d : Prefix)
    (U : Nat → Array Route) (o : Nat) : Array (Option Nat) × Array Nat := Id.run do
  let mut par : Array (Option Nat) := Array.replicate N.size none
  let mut rank : Array Nat := Array.replicate N.size 0
  let mut inTree : Array Bool := (Array.replicate N.size false).set! o true
  let mut frontier : Array Nat := #[o]
  for depth in [1:N.size + 1] do
    if frontier.isEmpty then break
    let mut next := #[]
    for k in frontier do
      for (i, j) in outs.getD k #[] do
        if inTree.getD i true then continue
        if edgeB N d U N.routers[i]! j then
          par := par.set! i (some j)
          rank := rank.set! i depth
          inTree := inTree.set! i true
          next := next.push i
    frontier := next
  return (par, rank)

def findOrigin (N : Network) (d : Prefix) : Nat :=
  (N.routers.findIdx? fun r => r.base.any (·.network == d)).getD 0

def destCheck (N : Network) (outs : Array (Array (Nat × Nat))) (d : Prefix) : Bool :=
  let o := findOrigin N d
  let U := computeU N outs d 10000000
  let Uf := fun i => U.getD i #[]
  let t := computeTree N outs d Uf o
  certB N d Uf (fun i => t.1.getD i none) (fun i => t.2.getD i 0) o

theorem of_destCheck {N : Network} (hgl : globalB N = true) {outs : Array (Array (Nat × Nat))}
    {d : Prefix} (h : destCheck N outs d = true) :
    N.system.EventuallyStable (FatTree.Quiet N) N.init (FatTree.Reach.Requirement N d) := by
  unfold destCheck at h
  exact sound N hgl d _ _ _ _ h

end Trial
