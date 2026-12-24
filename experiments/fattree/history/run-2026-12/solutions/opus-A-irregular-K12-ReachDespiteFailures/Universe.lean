import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import LeanBatfishLib

/-!
# The routes each router may ever hold for the block

The block: the destination. `univ` is a fixpoint, computed from the
routers' base routes by redistribution and by export and import over every session.
-/

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model

/-- The block: the destination. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

def optArr : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

/-- What router `k` may send over `s` of route `x`, imported with `c` over `s'`. -/
def sendOf (k : Router) (s : Bgp.Session) (c : Configuration) (s' : Bgp.Session) (x : Route) :
    Array Route :=
  let imp : EvalM (Option Route) → Array Route := fun e => match e with
    | .ok (some y) => optArr (Bgp.importRoute c s' y)
    | _ => #[]
  imp (Bgp.exportRoute k.config s x) ++
    (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x fun g =>
      (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
        gr.attributePolicy.bind k.config.routingPolicies.find?))

def addNew (acc ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if blk y.network && !a.contains y then a.push y else a) acc

def newOf (N : Network) (U : Array (Array Route)) (r : Router) : Array Route :=
  let cur := U.getD r.index #[]
  let red : Array Route := match r.bgp with
    | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => cur.foldl (init := acc) fun acc x =>
            if blk x.network then acc ++ optArr (Bgp.redistribute r.config p pol mech x) else acc
        | none => acc
    | none => #[]
  let recv : Array Route := r.bgpLinks.foldl (init := #[]) fun acc l =>
    match N.routers[l.sender]? with
    | some k => (U.getD l.sender #[]).foldl (init := acc) fun acc x =>
        if blk x.network then acc ++ sendOf k l.session.reverse r.config l.session x else acc
    | none => acc
  addNew cur (red ++ recv)

def stepU (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map fun r => newOf N U r

def fixU (N : Network) (U : Array (Array Route)) : Nat → Array (Array Route)
  | 0 => U
  | fuel + 1 =>
    let V := stepU N U
    if (V.map (·.size)) == (U.map (·.size)) then U else fixU N V fuel

def initU (N : Network) : Array (Array Route) :=
  N.routers.map fun r => addNew #[] r.base

def univArr : Array (Array Route) := fixU network (initU network) 50

def U (k : Nat) : Array Route := univArr.getD k #[]

end FatTree.Irregular.K12.Proof
