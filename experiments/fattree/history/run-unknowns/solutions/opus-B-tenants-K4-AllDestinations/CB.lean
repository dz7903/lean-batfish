import experiments.fattree.runs.trial.Lemmas
import experiments.fattree.spec.Properties.Reach

/-!
# A CB-graph for one destination

For a network `N` and a destination `d` announced by the router `o` (`Dest`), a
`SystemCBGraph` whose predicates are

* `Q v 0`: the main RIB of `v` is one `mainRib` built, and holds the connected routes of `v`
  (`connR`); a CB-root at every router, needing nothing;
* `Q v 1`: `v` selects a BGP route for `d`; a CB-root at `o`, needing `Q o 0` (it redistributes
  its connected route for `d`), and a CB-edge `j → i` for each pair of `E`, needing `Q i 0`.

The invariant is that every router holds, for `d`, only routes of a computed list `U v`
(`KeepsBlock`, checked by `Network.blockRouterCheck`) and no connected route among its best
paths. A CB-edge `j → i` is valid when every route of `U j` for `d` that is not connected is
exported to `i`, imported by `i`, and has a next hop that a connected route of `i` resolves
(`edgeB`). All the conditions are computed (`checkB`), and `stable` concludes with
`SystemCBGraph.eventuallyStable`.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning LeanBatfish.Theory
open IndexedCBGraph

/-! ## Computed data -/

def blk (d : Prefix) : Prefix → Bool := fun n => n == d

/-- The connected routes of a router that always enter its main RIB. -/
def connR (r : Router) : Array Route :=
  r.base.filter fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding

/-- The next hop of `z` resolves on one of the routes `C`. -/
def resolvedBy (C : Array Route) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate || C.any fun c => c.network == Prefix.make nh c.network.len
  | _ => true

/-- Router `k` exports `x` over link `l` of router `r`, `r` imports it, and its next hop resolves
on a connected route of `r`. -/
def goodEdge (k r : Router) (l : BgpLink) (x : Route) : Bool :=
  match Bgp.exportRoute k.config l.session.reverse x with
  | .ok (some y) => match Bgp.importRoute r.config l.session y with
    | .ok (some z) => resolvedBy (connR r) z
    | _ => false
  | _ => false

def optRoute (e : EvalM (Option Route)) : Array Route :=
  match e with
  | .ok (some y) => #[y]
  | _ => #[]

/-- One round of the computation of the routes each router may hold in the block: what the
checks of `Network.blockRouterCheck` require of `U`. -/
def stepU (N : Network) (block : Prefix → Bool) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map fun r =>
    let cur := U.getD r.index #[]
    let base := r.base.filter (block ·.network)
    let orig := match r.bgp with
      | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => cur.flatMap fun x =>
              if block x.network then optRoute (Bgp.redistribute r.config p pol mech x) else #[]
          | none => #[]
      | none => #[]
    let recv := r.bgpLinks.flatMap fun l => match N.routers[l.sender]? with
      | some k => (U.getD l.sender #[]).flatMap fun x =>
          if !block x.network then #[] else
          let a := (optRoute (Bgp.exportRoute k.config l.session.reverse x)).flatMap fun y =>
            optRoute (Bgp.importRoute r.config l.session y)
          let b := if x.isBgpRoute then #[] else
            (optRoute (Bgp.exportMainRibRoute k.config l.session.reverse x fun g =>
              (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                gr.attributePolicy.bind k.config.routingPolicies.find?)).flatMap fun y =>
              optRoute (Bgp.importRoute r.config l.session y)
          a ++ b
      | none => #[]
    dedup (cur ++ base ++ orig ++ recv)

def iterU (N : Network) (block : Prefix → Bool) : Nat → Array (Array Route)
  | 0 => Array.replicate N.size #[]
  | n + 1 => stepU N block (iterU N block n)

/-- The candidate CB-edges `j → i`: those whose condition `edgeB` holds (computed below). -/
def candEdges (N : Network) (d : Prefix) (U : Array (Array Route)) : List (Nat × Nat) :=
  N.routers.toList.flatMap fun r => r.bgpLinks.toList.filterMap fun l =>
    match N.routers[l.sender]? with
    | some k =>
      if (U.getD l.sender #[]).all (fun x => !blk d x.network || x.protocol == .connected ||
          goodEdge k r l x) then some (l.sender, r.index) else none
    | none => none

/-- A destination: its prefix, the router announcing it, the routes each router may hold for it
and the CB-edges. -/
structure Dest (N : Network) where
  d : Prefix
  o : Nat
  U : Array (Array Route)
  E : List (Nat × Nat)

def Dest.make (N : Network) (d : Prefix) (o : Nat) (fuel : Nat := 10) : Dest N :=
  let U := iterU N (blk d) fuel
  { d, o, U, E := candEdges N d U }

variable {N : Network} (D : Dest N)

def Dest.Ux (i : Nat) : Array Route := D.U.getD i #[]

/-! ## The CB-graph -/

def Inv (v : Fin N.size) (s : RouterState) : Prop :=
  KeepsBlock (blk D.d) (D.Ux v.val) s ∧ ∀ y ∈ s.bgpBest, y.protocol ≠ .connected

def Q (v : Fin N.size) : Nat → RouterState → Prop
  | 0, s => (∃ rs, s.main = mainRib rs) ∧ ∀ c ∈ connR N.routers[v], c ∈ s.main
  | _ + 1, s => ∃ r ∈ s.bgpBest, r.network = D.d

def roots : List (Root N.size Nat) :=
  (List.finRange N.size).map (fun v => { router := v, concl := 0 }) ++
    (if h : D.o < N.size then [{ router := ⟨D.o, h⟩, own := [0], concl := 1 }] else [])

def finEdges : List (Fin N.size × Fin N.size) :=
  D.E.filterMap fun (j, i) => if h : j < N.size ∧ i < N.size then some (⟨j, h.1⟩, ⟨i, h.2⟩) else none

def edges : List (Edge N.size Nat) :=
  (finEdges D).map fun (j, i) => { src := j, prem := 1, dst := i, own := [0], concl := 1 }

def targets (N : Network) : List (Fin N.size × Nat) :=
  ((List.finRange N.size).filter fun i => tier (hostOf N i) == some 0).map (·, 1)

/-! ## The checks -/

def routerB (v : Fin N.size) : Bool :=
  let r := N.routers[v]
  r.index == v.val && r.announcements.isEmpty &&
    (match r.bgp with | some p => p.aggregates.isEmpty | none => true) &&
    N.blockRouterCheck (blk D.d) D.Ux (fun _ _ => #[]) r

def originB : Bool :=
  if h : D.o < N.size then
    let r := N.routers[D.o]
    match r.bgp with
    | some p => (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => (connR r).any fun c => c.network == D.d &&
            (match Bgp.redistribute r.config p pol mech c with | .ok (some _) => true | _ => false)
        | none => false
    | none => false
  else false

def edgeB (j i : Fin N.size) : Bool :=
  let r := N.routers[i]
  let k := N.routers[j]
  j != i && r.bgp.isSome && k.bgp.isSome && r.bgpLinks.any fun l =>
    l.sender == j.val && l.session.reverse.advertiseInactive &&
      !l.session.reverse.additionalPaths &&
      (D.Ux j).all fun x => !blk D.d x.network || x.protocol == .connected || goodEdge k r l x

def connB : Bool :=
  (targets N).all fun t =>
    chainsOk (roots D) (edges D) 0 t.1 t.2 (findChains (roots D) (edges D) 1 t.1 t.2)

def checkB : Bool :=
  N.stepCheckT && (List.finRange N.size).all (routerB D) && originB D &&
    (finEdges D).all (fun e => edgeB D e.1 e.2) && connB D

end FatTree.Trial
