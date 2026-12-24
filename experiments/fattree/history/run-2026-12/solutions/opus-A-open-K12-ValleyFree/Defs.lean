import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ValleyFree
import LeanBatfishLib

/-!
# Definitions for the proof: the block of the destination, the routes each router may hold
for it.

Everything is stated for any network `M` and table `T` of routes, so that elaboration never
has to compute with the concrete network; the checks are then run on `network` by
`native_decide`.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model

/-- The block: the destination only. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

/-- The routes router `i` may hold in the block. -/
def U (T : Array (Array Route)) (i : Nat) : Array Route := T.getD i #[]

def optList (e : EvalM (Option Route)) : Array Route :=
  match e with
  | .ok (some y) => #[y]
  | _ => #[]

def attrPolicyOf (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- What router `r` may get in the block, from the routes `T` of all routers. -/
def genAt (M : Network) (T : Array (Array Route)) (r : Router) : Array Route :=
  let inb := fun (y : Route) => blk y.network
  let own := (U T r.index).filter inb
  let base := r.base.filter inb
  let redist := match r.bgp with
    | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => acc ++ own.flatMap fun x => optList (Bgp.redistribute r.config p pol mech x)
        | none => acc
    | none => #[]
  let recv := r.bgpLinks.flatMap fun l => match M.routers[l.sender]? with
    | some k => ((U T l.sender).filter inb).flatMap fun x =>
        let viaE := match Bgp.exportRoute k.config l.session.reverse x with
          | .ok (some y) => optList (Bgp.importRoute r.config l.session y)
          | _ => #[]
        let viaM := if x.isBgpRoute then #[] else
          match Bgp.exportMainRibRoute k.config l.session.reverse x (attrPolicyOf k) with
          | .ok (some y) => optList (Bgp.importRoute r.config l.session y)
          | _ => #[]
        viaE ++ viaM
    | none => #[]
  dedup (own ++ base ++ (redist ++ recv).filter inb)

def genAll (M : Network) (T : Array (Array Route)) : Array (Array Route) := M.routers.map (genAt M T)

def closure (M : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, T => T
  | fuel + 1, T => let V := genAll M T; if V == T then T else closure M fuel V

/-- The table for the fat tree. -/
def Utab : Array (Array Route) :=
  closure FatTree.Open.K12.network 20 (FatTree.Open.K12.network.routers.map fun _ => #[])

end FatTree.Trial
