import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import LeanBatfishLib

/-!
# Computed data for the proof

`blk`: the block of the destination prefix. `U i`: the routes for the destination that router
`i` may ever hold, computed as the closure of what the routers originate under export and
import (`iter`).
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model

def blk (p : Prefix) : Bool := p == FatTree.dst

def optR : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def attrP (k : Router) := fun (g : Route) =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
      gr.attributePolicy.bind k.config.routingPolicies.find?

def newFor (N : Network) (U : Array (Array Route)) (r : Router) : Array Route :=
  let base := r.base.filter (blk ·.network)
  let redist := match r.bgp with
    | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => (U.getD r.index #[]).flatMap fun x =>
            if blk x.network then optR (Bgp.redistribute r.config p pol mech x) else #[]
        | none => #[]
    | none => #[]
  let recv := r.bgpLinks.flatMap fun l =>
    match N.routers[l.sender]? with
    | some k => (U.getD l.sender #[]).flatMap fun x =>
        if !blk x.network then #[] else
        let s := l.session.reverse
        let e1 := (optR (Bgp.exportRoute k.config s x)).flatMap fun y =>
          optR (Bgp.importRoute r.config l.session y)
        let e2 := if x.isBgpRoute then #[] else
          (optR (Bgp.exportMainRibRoute k.config s x (attrP k))).flatMap fun y =>
            optR (Bgp.importRoute r.config l.session y)
        e1 ++ e2
    | none => #[]
  base ++ redist ++ recv

def grow (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map fun r => (U.getD r.index #[] ++ newFor N U r).foldl
    (fun acc x => if acc.contains x then acc else acc.push x) #[]

def iter (N : Network) : Nat → Array (Array Route)
  | 0 => Array.replicate N.size #[]
  | n+1 => grow N (iter N n)

def UU : Array (Array Route) := iter network 7

def U (i : Nat) : Array Route := UU.getD i #[]

/-- A list of tiers that climbs and then descends, decided. -/
def upDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin network.size) (r : Route) : Bool :=
  match FatTree.pathTiers network i r with
  | some l => upDownB l
  | none => false

def vfCheck : Bool :=
  (List.range network.size).all fun i =>
    if h : i < network.size then (U i).all fun r => !blk r.network || vfB ⟨i, h⟩ r else true

def blockCheck : Bool :=
  network.routers.all fun r => network.blockRouterCheck blk U (fun _ _ => #[]) r

def indexCheck : Bool :=
  (List.range network.size).all fun i => network.routers[i]!.index == i

end FatTree.Irregular.K4.Trial
