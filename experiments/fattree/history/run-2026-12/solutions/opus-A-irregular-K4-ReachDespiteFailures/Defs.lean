import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import LeanBatfishLib

/-!
# Computed facts about the fat tree with 4 pods, policy `irregular`

`U i`: the routes for the destination router `i` can ever hold (a fixpoint of what routers
originate and pass on), and Boolean checks on the network, proved by evaluation in `Solution`.
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model FatTree FatTree.Irregular.K4

/-- The block of networks: the destination only. -/
def blk (p : Prefix) : Bool := p == dst

def addAll (acc : Array Route) (xs : Array Route) : Array Route :=
  xs.foldl (fun a x => if a.contains x then a else a.push x) acc

def okSome : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def growAt (N : Network) (U : Array (Array Route)) (i : Nat) : Array Route :=
  let r := N.routers[i]!
  let cur := U[i]!
  let orig : Array Route := match r.bgp with
    | some p => (bgpOrigination r.config p).foldl (fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => acc ++ (cur.filter (blk ·.network)).flatMap fun x =>
            okSome (Bgp.redistribute r.config p pol mech x)
        | none => acc) #[]
    | none => #[]
  let recv : Array Route := r.bgpLinks.flatMap fun l =>
    let k := N.routers[l.sender]!
    let s := l.session.reverse
    (U[l.sender]!.filter (blk ·.network)).flatMap fun x =>
      let e1 := okSome (Bgp.exportRoute k.config s x)
      let e2 := if x.isBgpRoute then #[] else okSome (Bgp.exportMainRibRoute k.config s x fun g =>
        (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
          gr.attributePolicy.bind k.config.routingPolicies.find?)
      (e1 ++ e2).flatMap fun y => okSome (Bgp.importRoute r.config l.session y)
  addAll cur (orig ++ recv)

def grow (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  (Array.range N.size).map fun i => growAt N U i

def fix (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n+1, U => let U' := grow N U; if U' == U then U else fix N n U'

def U0 (N : Network) : Array (Array Route) := N.routers.map fun r => r.base.filter (blk ·.network)

def Uarr : Array (Array Route) := fix network 50 (U0 network)

/-- The routes for the destination router `i` can hold. -/
def U (i : Nat) : Array Route := Uarr[i]!

/-- No menus: nothing comes from outside. -/
def menu0 : Nat → Ip → Array Route := fun _ _ => #[]

/-- The index of `edge0_0`. -/
def e00 : Nat := 12

/-! ## Checks -/

def checkIndex : Bool :=
  (List.finRange network.size).all fun i => network.routers[i].index == i.val

def checkBlock : Bool := network.routers.all (network.blockRouterCheck blk U menu0)

def checkFwd : Bool := network.routers.all fwdRouterB

def checkNoSelfLink : Bool :=
  (List.finRange network.size).all fun i => network.routers[i].bgpLinks.all (·.sender != i.val)

def checkBgp : Bool :=
  (List.finRange network.size).all fun i => match network.routers[i].bgp with
    | some p => !(Bgp.ribSettings p).multipath
    | none => false

/-- Routers other than `edge0_0`: no base route in the block, and their routes in the block
are routing routes. -/
def checkOthers : Bool :=
  (List.finRange network.size).all fun i => i.val == e00 ||
    (network.routers[i].base.all (outsideB blk ·.network) &&
     (U i.val).all fun u => !blk u.network || (!u.nonRouting && u.bgp.isSome))

/-- The next hop of `z` resolves once the main RIB holds router `r`'s base routes. -/
def resolvesB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => r.base.any fun b => !b.nonRouting && b.network == Prefix.make nh b.network.len
  | _ => true

/-- Every route in the block the sender of `l` may hold reaches router `i` over `l`. -/
def linkOkB (i : Nat) (l : BgpLink) : Bool :=
  match network.routers[l.sender]? with
  | none => false
  | some k => k.bgp.isSome && !l.session.reverse.additionalPaths &&
    (U l.sender).all fun u => !blk u.network || u.bgp.isNone ||
      match Bgp.exportRoute k.config l.session.reverse u with
      | .ok (some e) => match Bgp.importRoute network.routers[i]!.config l.session e with
          | .ok (some z) => resolvesB network.routers[i]! z
          | _ => false
      | _ => false

/-- `edge0_0` originates the destination from a routing main-RIB route in the block. -/
def checkOrig : Bool :=
  match network.routers[e00]!.bgp with
  | none => false
  | some p =>
    let c := network.routers[e00]!.config
    network.routers[e00]!.base.any (fun b => !b.nonRouting && b.network == dst) &&
    (U e00).all fun u => !blk u.network || u.nonRouting ||
      (bgpOrigination c p).any fun (name, mech) => match name.bind c.routingPolicies.find? with
        | some pol => match Bgp.redistribute c p pol mech u with
          | .ok (some _) => true
          | _ => false
        | none => false

/-- `edge0_0` keeps only routes it originated in the block. -/
def checkOwn : Bool :=
  let r := network.routers[e00]!
  match r.bgp with
  | none => false
  | some p =>
    r.config.exportBgpFromBgpRib && r.announcements.isEmpty && p.aggregates.isEmpty &&
    ((U e00).all fun u => !blk u.network ||
      (bgpOrigination r.config p).all fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol mech u with
          | .ok (some y) => y.bgp.map (·.receivedFrom) == some .self
          | _ => true
        | none => true) &&
    r.bgpLinks.all fun l => match network.routers[l.sender]? with
      | some k => !l.session.reverse.additionalPaths &&
          l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
          inU blk (U l.sender) (sendFitsB blk #[] k l.session.reverse r.config l.session)
      | none => false

/-! ## Which routers get a route when a link fails -/

def failed (fail : Nat × Nat) (k i : Nat) : Bool := (k, i) == fail || (i, k) == fail

def reachStep (fail : Nat × Nat) (S : List Nat) : List Nat :=
  S ++ (List.range network.size).filter fun i => !S.contains i && i != e00 &&
    network.routers[i]!.bgpLinks.any fun l =>
      S.contains l.sender && linkOkB i l && !failed fail l.sender i

def reachIter (fail : Nat × Nat) : Nat → List Nat
  | 0 => [e00]
  | n + 1 => reachStep fail (reachIter fail n)

def checkReach : Bool :=
  (List.range 21).all fun a => (List.range 21).all fun b =>
    (List.finRange network.size).all fun i =>
      !(tier (hostOf network i) == some 0) || (reachIter (a, b) 6).contains i.val

end FatTreeTrial
