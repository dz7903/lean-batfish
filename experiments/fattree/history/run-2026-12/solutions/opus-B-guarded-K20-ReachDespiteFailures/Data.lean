import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.runs.trial.Graph

/-!
# The data of the CB-graph for the fat tree with 20 pods, policy `guarded`

`Uarr`: for each router, the routes for the destination it may ever hold, computed as the
least set closed under what the block checks (`Network.blockRouterCheck`) ask: the router's
own routes in the block, what it redistributes of them, and what every neighbor sends of its
set over their session (from its BGP RIB or its main RIB), imported. Not trusted: the checks
are computed on the result.
-/

namespace FatTree.Trial.K20

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory.IndexedCBGraph FatTree.Guarded.K20

/-- What the import of an exported route gives. -/
def impOpt (c : Configuration) (s : Bgp.Session) : EvalM (Option Route) → Array Route
  | .ok (some y) => match Bgp.importRoute c s y with
    | .ok (some z) => #[z]
    | _ => #[]
  | _ => #[]

def addNew (acc : Array Route) (xs : Array Route) : Array Route :=
  xs.foldl (fun a x => if a.contains x then a else a.push x) acc

/-- One round of the closure at router `r` (index `i`). -/
def roundAt (N : Network) (U : Array (Array Route)) (i : Nat) (r : Router) : Array Route :=
  let mine := U.getD i #[]
  let base := r.base.filter (blk ·.network)
  let orig : Array Route := match r.bgp with
    | some p => (bgpOrigination r.config p).foldl (fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => mine.foldl (fun acc x => if blk x.network then
            match Bgp.redistribute r.config p pol mech x with
            | .ok (some y) => acc.push y
            | _ => acc else acc) acc
        | none => acc) #[]
    | none => #[]
  let recv := r.bgpLinks.foldl (fun acc l =>
    match N.routers[l.sender]? with
    | some k =>
      let s := l.session.reverse
      (U.getD l.sender #[]).foldl (fun acc x => if blk x.network then
        let a1 := impOpt r.config l.session (Bgp.exportRoute k.config s x)
        let a2 := if x.isBgpRoute then #[] else
          impOpt r.config l.session (Bgp.exportMainRibRoute k.config s x fun g =>
            (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
              gr.attributePolicy.bind k.config.routingPolicies.find?)
        acc ++ a1 ++ a2 else acc) acc
    | none => acc) #[]
  addNew mine (base ++ orig ++ recv)

def round (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.mapIdx fun i r => roundAt N U i r

def fix (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n + 1, U => let V := round N U; if V.map (·.size) == U.map (·.size) then U else fix N n V

/-- The routes for the destination each router may hold. -/
def Uarr : Array (Array Route) := fix network 20 (Array.replicate network.size #[])

def U (k : Nat) : Array Route := Uarr.getD k #[]

/-- The origin, `edge0_0`. -/
def origin (h : 300 < network.size) : Fin network.size := ⟨300, h⟩


end FatTree.Trial.K20
