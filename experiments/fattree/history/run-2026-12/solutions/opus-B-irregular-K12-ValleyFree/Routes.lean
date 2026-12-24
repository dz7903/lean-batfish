import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.runs.trial.Generic

/-!
# The routes each router can hold for the destination

`tab` is computed by closing what routers originate for the destination under what they do with
it (redistribution, export and import); `blockRouterCheck` then checks it (`Hyps.block`).
`R` is what each router imports for the destination.
-/

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model FatTree

def opt : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def addNew (acc rs : Array Route) : Array Route :=
  rs.foldl (fun a r => if a.contains r then a else a.push r) acc

/-- What router `r` can get in the block, given the tables `U`. -/
def gain (U : Array (Array Route)) (r : Router) : Array Route :=
  let own := (U.getD r.index #[]).filter (blk ·.network)
  let base := r.base.filter (blk ·.network)
  let redis := match r.bgp with
    | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => own.flatMap fun x => opt (Bgp.redistribute r.config p pol mech x)
        | none => #[]
    | none => #[]
  let recv := r.bgpLinks.flatMap fun l =>
    match network.routers[l.sender]? with
    | some k =>
      let s := l.session.reverse
      ((U.getD l.sender #[]).filter (blk ·.network)).flatMap fun x =>
        let imp : EvalM (Option Route) → Array Route := fun e => match e with
          | .ok (some y) => opt (Bgp.importRoute r.config l.session y)
          | _ => #[]
        imp (Bgp.exportRoute k.config s x) ++
          (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x fun g =>
            (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
              gr.attributePolicy.bind k.config.routingPolicies.find?))
    | none => #[]
  addNew (U.getD r.index #[]) (base ++ redis ++ recv)

def stepT (U : Array (Array Route)) : Array (Array Route) := network.routers.map (gain U)

def iter : Nat → Array (Array Route)
  | 0 => network.routers.map fun _ => #[]
  | n + 1 => stepT (iter n)

/-- The routes each router can hold for the destination. -/
def tab : Array (Array Route) := iter 7

def U (i : Nat) : Array Route := tab.getD i #[]

/-- The routes router `r` imports over its sessions, given the tables `Ut`. -/
def recv (Ut : Array (Array Route)) (r : Router) : Array Route :=
  r.bgpLinks.flatMap fun l =>
    match network.routers[l.sender]? with
    | some k =>
      let s := l.session.reverse
      ((Ut.getD l.sender #[]).filter (blk ·.network)).flatMap fun x =>
        match Bgp.exportRoute k.config s x with
        | .ok (some y) => opt (Bgp.importRoute r.config l.session y)
        | _ => #[]
    | none => #[]

def Rtab : Array (Array Route) := network.routers.map (recv tab)

/-- The routes router `v` imports in the block. -/
def R (v : Nat) : Array Route := Rtab.getD v #[]

end FatTree.Irregular.K12.Sol
