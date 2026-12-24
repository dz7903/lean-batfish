import experiments.fattree.spec.guarded.k12.Model
import experiments.fattree.spec.Properties.Reach
import LeanBatfishLib

/-!
# The routes for the destination that each router can ever hold

`uTable` is a finite closure: the routes for `dst` that a router's base routes, its
redistribution and what it imports from its neighbors' routes can give. `blockRouterCheck`
(checked by computation) shows that every update keeps a router's routes for `dst` among them.
-/

namespace FatTree.Guarded.K12

open LeanBatfish LeanBatfish.Model

/-- The block of networks: the destination only. -/
def dstBlock (n : Prefix) : Bool := n == dst

def addNew (acc : Array Route) (xs : Array Route) : Array Route :=
  xs.foldl (fun a x => if a.contains x then a else a.push x) acc

def optRoute : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

/-- The routes for `dst` router `r` can get in one update, from the tables `T`. -/
def grow1 (N : Network) (T : Array (Array Route)) (r : Router) : Array Route :=
  let mine := T[r.index]?.getD #[]
  let base := r.base.filter (dstBlock ·.network)
  let orig : Array Route := match r.bgp with
    | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => (mine.filter (dstBlock ·.network)).flatMap fun x =>
            optRoute (Bgp.redistribute r.config p pol mech x)
        | none => #[]
    | none => #[]
  let recv : Array Route := r.bgpLinks.flatMap fun l =>
    match N.routers[l.sender]? with
    | some k =>
      let s := l.session.reverse
      ((T[l.sender]?.getD #[]).filter (dstBlock ·.network)).flatMap fun x =>
        let imp (e : EvalM (Option Route)) : Array Route :=
          (optRoute e).flatMap fun y => optRoute (Bgp.importRoute r.config l.session y)
        imp (Bgp.exportRoute k.config s x) ++
          (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x fun g =>
            (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
              gr.attributePolicy.bind k.config.routingPolicies.find?))
    | none => #[]
  addNew mine (base ++ orig ++ recv)

def growAll (N : Network) (T : Array (Array Route)) : Array (Array Route) :=
  N.routers.map (grow1 N T)

def closureU (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, T => T
  | k + 1, T => let T' := growAll N T; if T' == T then T else closureU N k T'

def uTable : Array (Array Route) := closureU network 30 (network.routers.map fun _ => #[])

def U (i : Nat) : Array Route := uTable[i]?.getD #[]

/-- The origin of the destination, `edge0_0`. -/
def e00 : Nat := (network.find? "edge0_0").map (·.val) |>.getD 0

end FatTree.Guarded.K12
