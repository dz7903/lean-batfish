import experiments.fattree.spec.irregular.k20.Model
import experiments.fattree.runs.trial.Checks

/-!
# Computed data for the fat tree with 20 pods, policy `irregular`

The routes for the destination each router can ever hold (`U`), computed by closure, and the
paths from edge0_0 to every edge router.
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model FatTree.Sol

def optRoute : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def addAll (acc : Array Route) (xs : Array Route) : Array Route :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc.push x) acc

/-- What router `r` gets in the block from `U` (its own and its neighbors'). -/
def gain (N : Network) (U : Array (Array Route)) (r : Router) : Array Route :=
  let own := U.getD r.index #[]
  let red : Array Route := match r.bgp with
    | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => own.foldl (init := acc) fun acc x =>
            if blk x.network then acc ++ optRoute (Bgp.redistribute r.config p pol mech x) else acc
        | none => acc
    | none => #[]
  let recv : Array Route := r.bgpLinks.foldl (init := #[]) fun acc l =>
    match N.routers[l.sender]? with
    | some k =>
      let s := l.session.reverse
      (U.getD l.sender #[]).foldl (init := acc) fun acc x =>
        if !blk x.network then acc else
        let imp : EvalM (Option Route) → Array Route := fun e => match e with
          | .ok (some y) => optRoute (Bgp.importRoute r.config l.session y)
          | _ => #[]
        let a := imp (Bgp.exportRoute k.config s x)
        let b := if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x fun g =>
          (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
            gr.attributePolicy.bind k.config.routingPolicies.find?)
        acc ++ a ++ b
    | none => acc
  addAll own (red ++ recv)

def stepU (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map (gain N U)

def initU (N : Network) : Array (Array Route) :=
  N.routers.map fun r => r.base.filter (blk ·.network)

def iterU (N : Network) : Nat → Array (Array Route)
  | 0 => initU N
  | n + 1 => stepU N (iterU N n)

/-- The routes for the destination each router can hold. -/
def Utab : Array (Array Route) := iterU network 5

def U (i : Nat) : Array Route := Utab.getD i #[]

def e00 : Nat := 300

def nbrs (i : Nat) : Array Nat :=
  ((network.routers[i]?).map fun r => r.bgpLinks.map (·.sender)).getD #[]

abbrev linkB' := linkB network U e00
abbrev targetB' := targetB network U e00

/-- Ten paths from edge0_0 to edge router `e`. -/
def pathsFor (e : Nat) : List (List Nat) :=
  (nbrs e).toList.filterMap fun a =>
    if (nbrs e00).contains a then
      (if linkB' e00 a && linkB' a e && targetB' a && targetB' e then some [e00, a, e] else none)
    else (nbrs a).toList.findSome? fun c => (nbrs c).toList.findSome? fun a0 =>
      if (nbrs e00).contains a0 && linkB' e00 a0 && linkB' a0 c && linkB' c a && linkB' a e &&
        targetB' a0 && targetB' c && targetB' a && targetB' e then
        some [e00, a0, c, a, e] else none

def pathOkB (e : Nat) (p : List Nat) : Bool :=
  p.head? == some e00 && lastD p == e && chainB network U e00 p

/-- Edge router `e` has ten disjoint working paths from edge0_0. -/
def edgeOkB (e : Nat) : Bool :=
  let P := pathsFor e
  10 ≤ P.length && P.all (pathOkB e) && pairwiseB (P.map edgesOf)

def isEdgeB (i : Nat) : Bool :=
  match network.routers[i]? with
  | some r => FatTree.tier r.config.hostname == some 0
  | none => false

def edgesB : Bool := (List.range network.size).all fun i => !isEdgeB i || i == e00 || edgeOkB i

/-- Everything checked by computation. -/
def allB : Bool :=
  network.stepCheck && indexB network && blockB network U && originB network U e00 && edgesB

end FatTree.Irregular.K20.Sol
