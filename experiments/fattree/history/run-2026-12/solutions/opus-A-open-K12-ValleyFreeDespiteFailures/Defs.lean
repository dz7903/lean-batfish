import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Wan
import experiments.fattree.runs.trial.Block

/-!
# Computed objects and checks for the fat tree with 12 pods, policy `open`

* `U i`: every route router `i` may ever hold for the destination, by a fixpoint over the
  sessions (what neighbors may send of their own `U`, imported).
* the checks the proofs need, all decided by evaluation.
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model

variable (N : Network)

/-- The block: the destination only. -/
def blk (p : Prefix) : Bool := decide (p = FatTree.dst)

def optL : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def addAll (acc xs : Array Route) : Array Route :=
  xs.foldl (fun a x => if a.contains x then a else a.push x) acc

def genPol (k : Router) (g : Route) : Option RoutingPolicy :=
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- What router `r` may hold in the block, given what every router may hold (`U`). -/
def newFor (U : Array (Array Route)) (r : Router) : Array Route := Id.run do
  let mine := U.getD r.index #[]
  let mut acc := mine
  acc := addAll acc (r.base.filter (blk ·.network))
  match r.bgp with
  | some p =>
    for (name, mech) in bgpOrigination r.config p do
      match name.bind r.config.routingPolicies.find? with
      | some pol =>
        for x in mine do
          if blk x.network then acc := addAll acc (optL (Bgp.redistribute r.config p pol mech x))
      | none => pure ()
  | none => pure ()
  for l in r.bgpLinks do
    match N.routers[l.sender]? with
    | some k =>
      for x in U.getD l.sender #[] do
        if blk x.network then
          let s := l.session.reverse
          for e in optL (Bgp.exportRoute k.config s x) do
            acc := addAll acc (optL (Bgp.importRoute r.config l.session e))
          if !x.isBgpRoute then
            for e in optL (Bgp.exportMainRibRoute k.config s x (genPol k)) do
              acc := addAll acc (optL (Bgp.importRoute r.config l.session e))
    | none => pure ()
  return acc

def stepU (U : Array (Array Route)) : Array (Array Route) := N.routers.map (newFor N U)

def fixU : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n+1, U => let V := stepU N U; if V.map (·.size) == U.map (·.size) then U else fixU n V

def U0 : Array (Array Route) := fixU N 20 (N.routers.map fun _ => #[])

variable (UU : Array (Array Route))

def U (i : Nat) : Array Route := UU.getD i #[]

def menu0 : Nat → Ip → Array Route := fun _ _ => #[]

/-! ## Checks -/

/-- Every external session refuses the destination first thing. -/
def extOkB (r : Router) : Bool :=
  r.externalPeers.all fun e =>
    match e.2.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
    | some pol => firstDenies r.config pol FatTree.dst
    | none => false

/-- The shape of the routers: what makes their main RIB simple. -/
def shapeB (i : Nat) (r : Router) : Bool :=
  r.index == i && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospf.isNone &&
  r.isis.isNone && r.announcements.isEmpty && r.addPathSessions.isEmpty &&
  r.config.keepsAdmin &&
  r.bgpLinks.all (fun l => l.sender != i && decide (l.sender < N.size) &&
    !l.session.reverse.additionalPaths &&
    1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) &&
  r.externalPeers.all (fun e => 1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) &&
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath && p.aggregates.isEmpty
    | none => false)

def allChecksB : Bool :=
  N.stepCheck &&
  (N.routers.mapIdx fun i r => shapeB N i r && extOkB r &&
      N.blockRouterCheck blk (U UU) menu0 r).all id

/-- The route `z`, learned by router `r`, resolves on one of `r`'s connected routes. -/
def resolvesB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate || r.base.any fun b =>
      !b.nonForwarding && !b.nonRouting && b.admin == 0 && b.metric == 0 &&
        b.network == Prefix.make nh b.network.len
  | _ => true

/-- Router `j` passes every route it may select for the destination to router `r` over link
`l`. -/
def propB (j : Nat) (r : Router) (l : BgpLink) : Bool :=
  match N.routers[j]? with
  | none => false
  | some k =>
    l.sender == j && (U UU j).all fun x =>
      !blk x.network ||
      ((!x.nonRouting || (k.config.exportBgpFromBgpRib && x.bgp.map (·.receivedFrom) == some .self)) &&
       (x.nonRouting || x.admin == 0 || k.base.all (!blk ·.network)) &&
       (!(x.nonRouting || 1 ≤ x.admin) ||
        match Bgp.exportRoute k.config l.session.reverse x with
        | .ok (some e) => match Bgp.importRoute r.config l.session e with
          | .ok (some z) => resolvesB r z
          | _ => false
        | _ => false))

/-- The origin `edge0_0` originates the destination from its connected route. -/
def originB (r : Router) : Bool :=
  match r.bgp with
  | none => false
  | some p =>
    r.base.any fun b => blk b.network && !b.nonRouting && b.admin == 0 && b.metric == 0 &&
      (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech b with
          | .ok (some _) => true
          | _ => false
        | none => false

/-! ## Valley-free routes -/

def upDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin N.size) (r : Route) : Bool :=
  match FatTree.pathTiers N i r with
  | some l => upDownB l
  | none => false

def vfCheck : Bool :=
  (List.finRange N.size).all fun i => (U UU i.val).all fun r => !blk r.network || vfB N i r

/-! ## Chains from the origin to each edge router -/

def origin? : Option (Fin N.size) := N.find? "edge0_0"

def linksOf {n : Nat} (p : List (Fin n)) : List (Fin n × Fin n) := p.zip p.tail

def mkChains (p x : Nat) (e : Fin N.size) : List (List (Fin N.size)) :=
  if p == 0 && x == 0 then List.replicate 6 [e] else
  (List.range 6).filterMap fun k =>
    let names := if p == 0 then ["edge0_0", s!"aggr0_{k}", s!"edge0_{x}"]
      else ["edge0_0", s!"aggr0_{k}", s!"core{6 * k}", s!"aggr{p}_{k}", s!"edge{p}_{x}"]
    names.mapM fun h => N.find? h

def chainsOf (e : Fin N.size) : List (List (Fin N.size)) :=
  let pos := (List.range 12).flatMap fun p => (List.range 6).filterMap fun x =>
    if FatTree.hostOf N e == s!"edge{p}_{x}" then some (p, x) else none
  match pos.head? with
  | some (p, x) => mkChains N p x e
  | none => []

def pathOkB (p : List (Fin N.size)) : Bool :=
  p.head?.map (·.val) == (origin? N).map (·.val) && (linksOf p).all fun (j, i) =>
    (N.routers[i.val]'i.isLt).bgpLinks.any fun l => propB N UU j.val (N.routers[i.val]'i.isLt) l

def disjB {n : Nat} (p q : List (Fin n)) : Bool :=
  (linksOf p).all fun l => !(linksOf q).contains l && !(linksOf q).contains l.swap

def chainCheck : Bool :=
  (List.finRange N.size).all fun i =>
    FatTree.tier (FatTree.hostOf N i) != some 0 ||
      (let cs := chainsOf N i
       6 ≤ cs.length && cs.all (fun p => pathOkB N UU p && p.getLast?.map (·.val) == some i.val) &&
         decide (cs.Pairwise fun p q => disjB p q = true))

def originCheck : Bool :=
  match origin? N with
  | some o => originB (N.routers[o.val]'o.isLt)
  | none => false

/-- All the checks, with the universe computed once. -/
def fullCheck : Bool :=
  let UU := U0 N
  allChecksB N UU && vfCheck N UU && chainCheck N UU && originCheck N

end FatTreeProof
