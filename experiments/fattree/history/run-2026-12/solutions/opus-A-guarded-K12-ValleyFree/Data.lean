import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.ValleyFree
import LeanBatfishLib

/-!
# Computed data for the proof: the routes each router may hold for the destination
-/

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model

/-- The block: the destination prefix only. -/
def block (p : Prefix) : Bool := p == dst

def optRoute : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def pushNew (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if a.contains y then a else a.push y) acc

/-- The routes in the block router `r` may produce from the current lists `U`. -/
def produce (U : Array (Array Route)) (r : Router) : Array Route :=
  let mine := U.getD r.index #[]
  let base := r.base.filter (block ·.network)
  let redist := match r.bgp with
    | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => mine.foldl (init := acc) fun acc x =>
            if block x.network then acc ++ optRoute (Bgp.redistribute r.config p pol mech x) else acc
        | none => acc
    | none => #[]
  let recv := r.bgpLinks.foldl (init := #[]) fun acc l =>
    match network.routers[l.sender]? with
    | some k =>
      let s := l.session.reverse
      (U.getD l.sender #[]).foldl (init := acc) fun acc x =>
        if !block x.network then acc else
        let ex := optRoute (Bgp.exportRoute k.config s x) ++
          (if x.isBgpRoute then #[] else optRoute (Bgp.exportMainRibRoute k.config s x fun g =>
            (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
              gr.attributePolicy.bind k.config.routingPolicies.find?))
        ex.foldl (init := acc) fun acc y => acc ++ optRoute (Bgp.importRoute r.config l.session y)
    | none => acc
  pushNew mine (base ++ redist ++ recv)

def round (U : Array (Array Route)) : Array (Array Route) :=
  network.routers.map (produce U)

def iter : Nat → Array (Array Route)
  | 0 => Array.replicate network.size #[]
  | n + 1 => round (iter n)

/-- The closure, reached after a few rounds. -/
def table : Array (Array Route) := iter 8

def U (i : Nat) : Array Route := table.getD i #[]

end FatTree.Guarded.K12.Proof
