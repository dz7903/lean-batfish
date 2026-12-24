import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures
import LeanBatfishLib
import experiments.fattree.runs.trial.Wan

/-!
# Computed data for the CB-graph of the fat tree with 12 pods, policy `open`

* `Uf i`: the routes for the destination router `i` can ever hold (a closure computed from
  what the routers originate, export and import), the universe of the block `{dst}`;
* the roots and edges of the CB-graph, and the chain certificates;
* the facts about them, checked by `native_decide`.
-/

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

namespace FatTree.Open.K12

/-! ## The routes for the destination -/

/-- The block: the destination alone. -/
def blk (n : Prefix) : Bool := n == FatTree.dst

/-- What an import over `s'` by configuration `c` makes of an export. -/
def imp (c : Configuration) (s' : Bgp.Session) : EvalM (Option Route) → Array Route
  | .ok (some y) => match Bgp.importRoute c s' y with
    | .ok (some z) => #[z]
    | _ => #[]
  | _ => #[]

/-- What router `k` sends over `s` of route `x`, as `sendFitsB` checks it. -/
def sendAll (k : Router) (s : Bgp.Session) (c : Configuration) (s' : Bgp.Session) (x : Route) :
    Array Route :=
  imp c s' (Bgp.exportRoute k.config s x) ++
    (if x.isBgpRoute then #[] else imp c s' (Bgp.exportMainRibRoute k.config s x fun g =>
      (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
        gr.attributePolicy.bind k.config.routingPolicies.find?))

/-- What router `r` redistributes into BGP of the routes `cur`. -/
def redisAll (r : Router) (cur : Array Route) : Array Route :=
  match r.bgp with
  | none => #[]
  | some p => ((bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol => cur.flatMap fun x => match Bgp.redistribute r.config p pol mech x with
      | .ok (some y) => #[y]
      | _ => #[]
    | none => #[])

def stepU (U : Array (Array Route)) : Array (Array Route) :=
  network.routers.mapIdx fun i r =>
    let cur := U.getD i #[]
    let base := r.base.filter (blk ·.network)
    let recv := r.bgpLinks.flatMap fun l => match network.routers[l.sender]? with
      | some k => ((U.getD l.sender #[]).filter (blk ·.network)).flatMap
          (sendAll k l.session.reverse r.config l.session)
      | none => #[]
    dedup (cur ++ base ++ (redisAll r cur).filter (blk ·.network) ++ recv.filter (blk ·.network))

def iterU : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n + 1, U => let V := stepU U; if V == U then U else iterU n V

def Ucomp : Array (Array Route) := iterU 20 (Array.replicate network.size #[])

/-- The routes for the destination router `i` may hold. -/
def Uf (i : Nat) : Array Route := Ucomp.getD i #[]

/-- Nothing from outside is in the block. -/
def menu0 : Nat → Ip → Array Route := fun _ _ => #[]

/-! ## Single facts about routes and routers -/

/-- `FromOrigin`, computed. -/
def fromOriginB (r : Route) : Bool :=
  r.asPath.render == "" ||
    match Regex.parse "(^| )4200000200$" with
    | .ok re => re.find r.asPath.render
    | .error _ => false

/-- The external sessions of `r` import through a policy that rejects the destination first. -/
def wanOk (r : Router) : Bool :=
  r.externalPeers.all fun e =>
    match e.2.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
    | some P => rejectsFirst r.config P FatTree.dst
    | none => false

/-- The next hops of the routes a router learns over its sessions. -/
def nhs (r : Router) : Array Ip := r.bgpLinks.map (·.session.remoteIp)

/-- Router `r` has a connected route for the /31 of `ip`. -/
def connOk (r : Router) (ip : Ip) : Bool :=
  r.base.any fun b => !b.nonRouting && b.network == Prefix.make ip ⟨31, by decide⟩

/-- An imported route whose next hop resolves once the next hops of `nhs` resolve. -/
def resolvesB (v : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate || (nhs v).contains nh
  | _ => true


/-! ## The CB-graph -/

/-- The converged predicates of a router. -/
inductive Idx
  /-- The next hops of its sessions resolve. -/
  | conn
  /-- (`edge0_0`) Its main RIB has its connected route for the destination. -/
  | c0
  /-- It has a best path for the destination that it advertises. -/
  | has
  deriving DecidableEq, Hashable, Repr

section Generic
variable (N : Network) (U : Nat → Array Route) (c0 : Route)

/-- Every route for the destination that router `l.sender` may hold, exported over the session
and imported by `v`, gives a route whose next hop resolves. -/
def edgeOkN (v : Router) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | some k =>
    !l.session.reverse.additionalPaths && k.bgp.isSome &&
    (U l.sender).all fun x => !blk x.network || x == c0 ||
      match Bgp.exportRoute k.config l.session.reverse x with
      | .ok (some e) => match Bgp.importRoute v.config l.session e with
        | .ok (some z) => resolvesB v z
        | _ => false
      | _ => false
  | none => false

def rootsN (o : Fin N.size) : List (Root N.size Idx) :=
  (List.finRange N.size).map (fun v => { router := v, concl := .conn }) ++
    [{ router := o, concl := .c0 }, { router := o, own := [.c0], concl := .has }]

def edgesOfN (o : Fin N.size) (v : Fin N.size) : List (Edge N.size Idx) :=
  if v = o then [] else
    N.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < N.size then
        if l.sender != v.val && edgeOkN N U c0 N.routers[v] l then
          some { src := ⟨l.sender, h⟩, prem := .has, dst := v, own := [.conn], concl := .has }
        else none
      else none

def edgesN (o : Fin N.size) : List (Edge N.size Idx) := (List.finRange N.size).flatMap (edgesOfN N U c0 o)

def targetsN : List (Fin N.size × Idx) :=
  ((List.finRange N.size).filter fun i => FatTree.tier (FatTree.hostOf N i) == some 0).map
    (·, .has)

end Generic

theorem e00_lt : 108 < network.size := by native_decide

/-- `edge0_0`. -/
def e00 : Fin network.size := ⟨108, e00_lt⟩

/-- `edge0_0`'s connected route for the destination. -/
def c0route : Route := ((network.routers[108]!).base.filter (blk ·.network))[0]!

def roots := rootsN network e00
def edges := edgesN network Uf c0route e00
def targets := targetsN network

def cert (f : Fin network.size × Idx) : List Chain := findChains roots edges 6 f.1 f.2

/-! ## Facts, by computation -/

section Generic
variable (N : Network) (U : Nat → Array Route) (c0 : Route) (o : Fin N.size)

def blockOkN : Bool := N.routers.all (N.blockRouterCheck blk U menu0)

def fwdOkN : Bool := N.routers.all fwdRouterB

def wanOkN : Bool := N.routers.all wanOk

def originsOkN : Bool := (List.finRange N.size).all fun i =>
  (U i).all fun x => !blk x.network || fromOriginB x

def routingOkN : Bool := (List.finRange N.size).all fun i => i == o ||
  (U i).all fun x => !blk x.network || (!x.nonRouting && x != c0)

def bgpOkN : Bool := N.routers.all fun r => match r.bgp with
  | some p => !(Bgp.ribSettings p).multipath
  | none => false

def connOkN : Bool := N.routers.all fun r => (nhs r).all (connOk r)

def indexOkN : Bool := (List.finRange N.size).all fun i => N.routers[i].index == i.val

def baseOkN : Bool := (List.finRange N.size).all fun i => i == o ||
    N.routers[i].base.all (outsideB blk ·.network)

def selfLinksOkN : Bool := (List.finRange N.size).all fun i =>
    N.routers[i].bgpLinks.all (·.sender != i.val)

def originOkN : Bool :=
  let r := N.routers[o]
  r.config.exportBgpFromBgpRib && r.announcements.isEmpty && r.externalPeers.isEmpty &&
  r.base.contains c0 && blk c0.network && !c0.nonRouting && c0.protocol == .connected &&
  (match r.bgp with
   | some p => p.aggregates.isEmpty &&
     (match p.redistributionPolicy.bind r.config.routingPolicies.find? with
      | some pol => (match Bgp.redistribute r.config p pol .redistribute c0 with
        | .ok (some _) => true
        | _ => false)
      | none => false)
   | none => false) &&
  (U o).all (fun x => !blk x.network || x == c0 ||
    (x.nonRouting && x.bgp.map (·.receivedFrom) == some .self))

/-- All the checks. -/
structure Checks : Prop where
  block : blockOkN N U = true
  step : N.stepCheck = true
  fwd : fwdOkN N = true
  wan : wanOkN N = true
  origins : originsOkN N U = true
  routing : routingOkN N U c0 o = true
  bgp : bgpOkN N = true
  conn : connOkN N = true
  index : indexOkN N = true
  base : baseOkN N o = true
  selfLinks : selfLinksOkN N = true
  origin : originOkN N U c0 o = true

end Generic

theorem chk_block : blockOkN network Uf = true := by native_decide
theorem chk_step : network.stepCheck = true := by native_decide
theorem chk_fwd : fwdOkN network = true := by native_decide
theorem chk_wan : wanOkN network = true := by native_decide
theorem chk_origins : originsOkN network Uf = true := by native_decide
theorem chk_routing : routingOkN network Uf c0route e00 = true := by native_decide
theorem chk_bgp : bgpOkN network = true := by native_decide
theorem chk_conn : connOkN network = true := by native_decide
theorem chk_index : indexOkN network = true := by native_decide
theorem chk_base : baseOkN network e00 = true := by native_decide
theorem chk_selfLinks : selfLinksOkN network = true := by native_decide
theorem chk_origin : originOkN network Uf c0route e00 = true := by native_decide

theorem checks : Checks network Uf c0route e00 :=
  ⟨chk_block, chk_step, chk_fwd, chk_wan, chk_origins, chk_routing, chk_bgp, chk_conn, chk_index,
    chk_base, chk_selfLinks, chk_origin⟩

theorem chk_cert : targets.all (fun f => chainsOk roots edges 5 f.1 f.2 (cert f)) = true := by
  native_decide
