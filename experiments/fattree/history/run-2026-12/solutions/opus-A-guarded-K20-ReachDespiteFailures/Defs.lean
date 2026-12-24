import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import LeanBatfishLib

/-!
# Computed data for the proof

* `U i`: a finite over-approximation of the routes for `dst` that router `i` may ever hold
  (closure of origination, export and import from the empty state).
* `hopOK i k`: every route of `U k` for `dst`, exported by `k` to `i`, is imported by `i`, for
  `dst`, with a next hop on a connected subnet of `i`.
* `paths e`: ten link-disjoint paths from `edge0_0` to each edge router `e`.
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model FatTree

def blk (p : Prefix) : Bool := p == dst

def opt (e : EvalM (Option Route)) : Array Route := match e with
  | .ok (some y) => #[y] | _ => #[]

def addAll (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if blk y.network && !a.contains y then a.push y else a) acc

def attrOf (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- `edge0_0`. -/
def e00 : Nat := 300

def grow (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.mapIdx fun i r =>
    let cur := U.getD i #[]
    let acc := addAll cur (r.base.filter (blk ·.network))
    let acc := match r.bgp with
      | none => acc
      | some p => (bgpOrigination r.config p).foldl (init := acc) fun a (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | none => a
        | some pol => cur.foldl (fun a x =>
            if blk x.network then addAll a (opt (Bgp.redistribute r.config p pol mech x)) else a) a
    r.bgpLinks.foldl (init := acc) fun a l =>
      match N.routers[l.sender]? with
      | none => a
      | some k => (U.getD l.sender #[]).foldl (init := a) fun a x =>
        if !blk x.network then a else
        let s := l.session.reverse
        let ex := opt (Bgp.exportRoute k.config s x) ++
          (if x.isBgpRoute then #[] else opt (Bgp.exportMainRibRoute k.config s x (attrOf k)))
        ex.foldl (fun a e => addAll a (opt (Bgp.importRoute r.config l.session e))) a

def closure (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n+1, U => let V := grow N U; if V.map (·.size) == U.map (·.size) then U else closure N n V

/-- One router's step of `grow`, in place. -/
def growAt (N : Network) (U : Array (Array Route)) (i : Nat) : Array (Array Route) :=
  match N.routers[i]? with
  | none => U
  | some r =>
    let cur := U.getD i #[]
    let acc := addAll cur (r.base.filter (blk ·.network))
    let acc := match r.bgp with
      | none => acc
      | some p => (bgpOrigination r.config p).foldl (init := acc) fun a (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | none => a
        | some pol => acc.foldl (fun a x =>
            if blk x.network then addAll a (opt (Bgp.redistribute r.config p pol mech x)) else a) a
    let acc := r.bgpLinks.foldl (init := acc) fun a l =>
      match N.routers[l.sender]? with
      | none => a
      | some k => (U.getD l.sender #[]).foldl (init := a) fun a x =>
        if !blk x.network then a else
        let s := l.session.reverse
        let ex := opt (Bgp.exportRoute k.config s x) ++
          (if x.isBgpRoute then #[] else opt (Bgp.exportMainRibRoute k.config s x (attrOf k)))
        ex.foldl (fun a e => addAll a (opt (Bgp.importRoute r.config l.session e))) a
    U.set! i acc

/-- The routers by tier, from `edge0_0` up and down again. -/
def order (N : Network) : List Nat :=
  let hs := (List.range N.size).map fun i => (i, (N.routers[i]!).config.hostname)
  let pick (f : String → Bool) := (hs.filter (f ·.2)).map (·.1)
  [e00] ++ pick (·.startsWith "aggr0_") ++ pick (·.startsWith "core") ++
    pick (fun h => h.startsWith "aggr" && !h.startsWith "aggr0_") ++ pick (·.startsWith "edge")

def UU : Array (Array Route) :=
  (order network).foldl (growAt network) (Array.replicate network.size #[])

def U (i : Nat) : Array Route := UU.getD i #[]

def menu : Nat → Ip → Array Route := fun _ _ => #[]

/-- The connected route of `edge0_0` for the destination. -/
def Cdef : Route := (network.routers[e00]!.base.filter (blk ·.network))[0]!

/-- The next hop of `z` is on a connected subnet of `r`. -/
def nhOK (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => r.base.any fun c => !c.nonRouting && !c.nonForwarding &&
      c.network == Prefix.make nh c.network.len
  | _ => true

/-- What `k` sends `i` of each route of `U k` for `dst` is imported with a good next hop. -/
def hopRoute (ri rk : Router) (l : BgpLink) (x : Route) : Bool :=
  match Bgp.exportRoute rk.config l.session.reverse x with
  | .ok (some e) => match Bgp.importRoute ri.config l.session e with
    | .ok (some z) => z.network == dst && nhOK ri z
    | _ => false
  | _ => false

def hopOK (N : Network) (i k : Nat) : Bool :=
  match N.routers[i]?, N.routers[k]? with
  | some ri, some rk =>
    match ri.bgpLinks.find? (·.sender == k) with
    | some l => (U k).all fun x => !blk x.network || x == Cdef || hopRoute ri rk l x
    | none => false
  | _, _ => false

def idx (N : Network) (h : String) : Nat := (N.find? h).map (·.val) |>.getD 0

/-- Ten paths from `edge0_0` to edge router `e`, given by pod and index. -/
def pathsOf (N : Network) (p x : Nat) : List (List Nat) :=
  (List.range 10).map fun i =>
    if p == 0 then [e00, idx N s!"aggr0_{i}", idx N s!"edge0_{x}"]
    else [e00, idx N s!"aggr0_{i}", idx N s!"core{10 * i}", idx N s!"aggr{p}_{i}", idx N s!"edge{p}_{x}"]

/-- The hops of a path, as (sender, receiver). -/
def hops : List Nat → List (Nat × Nat)
  | a :: b :: rest => (a, b) :: hops (b :: rest)
  | _ => []

def sameLink (a b : Nat × Nat) : Bool := (a.1 == b.1 && a.2 == b.2) || (a.1 == b.2 && a.2 == b.1)

def disjoint (P Q : List Nat) : Bool := (hops P).all fun a => (hops Q).all fun b => !sameLink a b

def pairwiseDisjoint : List (List Nat) → Bool
  | [] => true
  | P :: Ps => Ps.all (disjoint P) && pairwiseDisjoint Ps

/-- The paths for router `e`: by its hostname. -/
def pathsFor (N : Network) (e : Nat) : List (List Nat) :=
  match N.routers[e]? with
  | none => []
  | some r =>
    let h := r.config.hostname
    match ((h.drop 4).toString).splitOn "_" with
    | [p, x] => match p.toNat?, x.toNat? with
      | some p, some x => pathsOf N p x
      | _, _ => []
    | _ => []

def pathOK (N : Network) (e : Nat) (P : List Nat) : Bool :=
  P.head? == some e00 && P.getLast? == some e && (hops P).all fun (k, i) => hopOK N i k

def edgeOK (N : Network) (e : Nat) : Bool :=
  e == e00 || (let Ps := pathsFor N e
    Ps.length == 10 && Ps.all (pathOK N e) && pairwiseDisjoint Ps)

end FatTree.Guarded.K20.Trial
