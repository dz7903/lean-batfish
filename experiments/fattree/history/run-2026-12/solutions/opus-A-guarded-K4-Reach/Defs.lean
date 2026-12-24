import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.Reach
import LeanBatfishLib
import experiments.fattree.runs.trial.Lemmas

/-!
# Definitions and computed checks for `reach` (4 pods, `guarded`)

* `U i`: the routes for the destination that router `i` may ever hold, a closure computed by
  `iterU`; the block checks of `LeanBatfishLib` (`blockRouterCheck`) pass on it.
* `lvl i`: the level of router `i` in the propagation of the destination: `edge0_0` (0), the
  aggregation routers of pod 0 (1), the cores (2), the other aggregation routers (3), the other
  edge routers (4).
* Checks, by computation, that each router other than `edge0_0` has a link from a router of a
  lower level over which every route that router may select for the destination is exported
  and imported (`linkOkB`), and that `edge0_0` originates the destination.
-/

namespace FatTree.Guarded.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree

abbrev N : Network := network

/-- The block: the destination only. -/
def blk (p : Prefix) : Bool := p == dst

def opt : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

/-- One round of the closure: what router `i` may hold for the destination, given `U`. -/
def grow (U : Nat → Array Route) (i : Nat) : Array Route :=
  match N.routers[i]? with
  | none => #[]
  | some r =>
  let own := U i
  let base := r.base.filter (blk ·.network)
  let redist := match r.bgp with
    | none => #[]
    | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => own.flatMap fun x =>
          (opt (Bgp.redistribute r.config p pol mech x)).filter (blk ·.network)
      | none => #[]
  let recv := r.bgpLinks.flatMap fun l => match N.routers[l.sender]? with
    | none => #[]
    | some k => (U l.sender).flatMap fun x =>
       let s := l.session.reverse
       let a := (opt (Bgp.exportRoute k.config s x)).flatMap fun y =>
         opt (Bgp.importRoute r.config l.session y)
       let b := if x.isBgpRoute then #[] else (opt (Bgp.exportMainRibRoute k.config s x fun g =>
        (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
          gr.attributePolicy.bind k.config.routingPolicies.find?)).flatMap fun y =>
            opt (Bgp.importRoute r.config l.session y)
       (a ++ b).filter (blk ·.network)
  (own ++ base ++ redist ++ recv).foldl (fun acc x => if acc.contains x then acc else acc.push x) #[]

def iterU : Nat → Array (Array Route)
  | 0 => Array.replicate N.size #[]
  | n + 1 => let U := iterU n; (Array.range N.size).map fun i => grow (fun j => U.getD j #[]) i

def UArr : Array (Array Route) := iterU 7

def U (i : Nat) : Array Route := UArr.getD i #[]

def menu0 : Nat → Ip → Array Route := fun _ _ => #[]

/-- The level of a router in the propagation of the destination. -/
def lvl (i : Nat) : Nat :=
  if i = 12 then 0
  else if i < 2 then 1
  else if i < 8 then 3
  else if i < 12 then 2
  else 4

/-- The next hop of `z` resolves as soon as router `r`'s main RIB has a route for each prefix
of its base routes. -/
def resolvedB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate ||
      r.base.any fun c => !c.nonRouting && c.network == Prefix.make nh c.network.len
  | _ => true

/-- Over link `l` of router `i`, every route the sender may select for the destination is
exported and imported, for the destination, with a next hop that resolves. -/
def linkOkB (i : Nat) (l : BgpLink) : Bool :=
  match N.routers[i]?, N.routers[l.sender]? with
  | some r, some k => !l.session.reverse.additionalPaths && (U l.sender).all fun u =>
      !blk u.network || NonCand u ||
      match Bgp.exportRoute k.config l.session.reverse u with
      | .ok (some e) => match Bgp.importRoute r.config l.session e with
          | .ok (some z) => z.network == dst && resolvedB r z
          | _ => false
      | _ => false
  | _, _ => false

def indexB : Bool := (List.finRange N.size).all fun i => N.routers[i].index == i.val

def blockB : Bool := N.routers.all (N.blockRouterCheck blk U menu0)

def fwdB : Bool := N.routers.all fwdRouterB

def bgpB : Bool := N.routers.all fun r =>
  r.announcements.isEmpty && r.externalPeers.isEmpty &&
  match r.bgp with
  | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
  | none => false

/-- Routers other than `edge0_0`: no base route for the destination, only routing routes for
it in `U`, and a checked link from a lower level. -/
def otherB : Bool := (List.finRange N.size).all fun i => i.val == 12 ||
  (N.routers[i].base.all (outsideB blk ·.network) &&
   (U i).all (fun u => !blk u.network || !u.nonRouting) &&
   N.routers[i].bgpLinks.any fun l => decide (lvl l.sender < lvl i) && linkOkB i l)

theorem size_eq : N.size = 20 := by native_decide

def edgeIdx : Fin N.size := ⟨12, by rw [size_eq]; decide⟩

/-- `edge0_0`: a base route for the destination; every route of `U` for the destination that
can be a candidate was originated by the router; and a redistribution policy originates the
destination from every routing route for it. -/
def originB : Bool :=
  let r := N.routers[edgeIdx]
  r.base.any (fun c => c.network == dst && !c.nonRouting) &&
  (U 12).all (fun u => !blk u.network || NonCand u ||
    (r.config.exportBgpFromBgpRib && u.bgp.map (·.receivedFrom) == some .self)) &&
  match r.bgp with
  | some p => (bgpOrigination r.config p).any fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => (U 12).all fun u => !blk u.network || u.nonRouting ||
          match Bgp.redistribute r.config p pol mech u with
          | .ok (some w) => w.network == dst
          | _ => false
      | none => false
  | none => false

end FatTree.Guarded.K4.Trial
