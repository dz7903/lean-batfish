import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import experiments.fattree.runs.trial.Generic

/-!
# The CB-graph of `Solution`: menus, roots, edges and chains

Computed definitions for the fat tree with 4 pods under the policy `irregular`, checked by
`native_decide` in `Solution`:

* the menus: for each router, the routes for the destination it may ever hold, a fixpoint
  of origination, export and import (`menuStep`), checked closed by `blockRouterCheck`;
* the CB-roots and CB-edges, and the link-disjoint chains to each edge router.
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph FatTree

/-! ## Menus -/

def optR : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def addNew (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if a.contains y then a else a.push y) acc

def attrPol (k : Router) (g : Route) : Option RoutingPolicy :=
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- One round of the menus: what each router may originate or import for `L`, given the
menus of its neighbors. -/
def menuStep (N : Network) (L : Prefix) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.mapIdx fun i r =>
    let cur := U[i]!
    let orig : Array Route := match r.bgp with
      | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => acc ++ (cur.filter (blk L ·.network)).flatMap fun x =>
              optR (Bgp.redistribute r.config p pol mech x)
          | none => acc
      | none => #[]
    let recv : Array Route := r.bgpLinks.flatMap fun l =>
      match N.routers[l.sender]? with
      | some k => (U[l.sender]!.filter (blk L ·.network)).flatMap fun x =>
          let e1 := match Bgp.exportRoute k.config l.session.reverse x with
            | .ok (some y) => optR (Bgp.importRoute r.config l.session y)
            | _ => #[]
          let e2 := if x.isBgpRoute then #[] else
            match Bgp.exportMainRibRoute k.config l.session.reverse x (attrPol k) with
            | .ok (some y) => optR (Bgp.importRoute r.config l.session y)
            | _ => #[]
          e1 ++ e2
      | none => #[]
    addNew cur (orig ++ recv)

def menus (N : Network) (L : Prefix) : Nat → Array (Array Route)
  | 0 => N.routers.map fun r => r.base.filter (blk L ·.network)
  | n + 1 => menuStep N L (menus N L n)

/-! ## The network -/

abbrev N : Network := FatTree.Irregular.K4.network

/-- The least BGP distance. -/
abbrev mAdm : Nat := 20

def menuArr : Array (Array Route) := menus N dst 8

def U (i : Nat) : Array Route := menuArr[i]!

/-- The router that originates the destination: `edge0_0`. -/
theorem size_eq : N.size = 20 := by native_decide

def v0 : Fin N.size := ⟨12, by rw [size_eq]; decide⟩

/-! ## The CB-graph -/

inductive Pred where
  | ready
  | conn
  | has
  deriving DecidableEq, Hashable, Repr

def readyRoots : List (Root N.size Pred) :=
  (List.finRange N.size).map fun v => { router := v, concl := .ready }

def roots : List (Root N.size Pred) :=
  readyRoots ++ [{ router := v0, concl := .conn }, { router := v0, own := [.conn], concl := .has }]

def edges : List (Edge N.size Pred) :=
  (List.finRange N.size).flatMap fun v => (List.finRange N.size).filterMap fun u =>
    if edgeOkB N U dst mAdm u v then
      some { src := u, prem := .has, dst := v, own := [.ready], concl := .has }
    else none

/-- The roots with no `own` predicates, for the (untrusted) search for chains, which starts
only from such roots. -/
def searchRoots : List (Root N.size Pred) := roots.map fun r => { r with own := [] }

def targets : List (Fin N.size × Pred) :=
  ((List.finRange N.size).filter fun i => tier (hostOf N i) == some 0).map (·, .has)

def cert (f : Fin N.size × Pred) : List Chain := findChains searchRoots edges 2 f.1 f.2

end FatTreeTrial
