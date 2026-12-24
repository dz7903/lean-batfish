import experiments.fattree.spec.irregular.k12.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import LeanBatfishLib

/-!
# Computed facts about the fat tree with 12 pods, policy `irregular`

The routes each router can ever hold for the destination (`Uf`), and the checks the proof
relies on, all computed.
-/

set_option maxRecDepth 100000

namespace FatTree.Irregular.K12.Trial

open LeanBatfish LeanBatfish.Model FatTree

abbrev N := FatTree.Irregular.K12.network

attribute [local irreducible] FatTree.Irregular.K12.network

/-- The block of the destination. -/
def blk (p : Prefix) : Bool := p == dst


def addAll (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if a.contains y then a else a.push y) acc

def opt : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def stepU (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.mapIdx fun i r =>
    let cur := U.getD i #[]
    let base := r.base.filter (blk ·.network)
    let redist : Array Route := match r.bgp with
      | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => cur.foldl (init := acc) fun a x =>
              if blk x.network then a ++ opt (Bgp.redistribute r.config p pol mech x) else a
          | none => acc
      | none => #[]
    let recv : Array Route := r.bgpLinks.foldl (init := #[]) fun acc l =>
      match N.routers[l.sender]? with
      | some k =>
        let s := l.session.reverse
        (U.getD l.sender #[]).foldl (init := acc) fun a x =>
          if !blk x.network then a else
          let e1 := (opt (Bgp.exportRoute k.config s x)).flatMap fun y =>
            opt (Bgp.importRoute r.config l.session y)
          let e2 := if x.isBgpRoute then #[] else
            (opt (Bgp.exportMainRibRoute k.config s x fun g =>
              (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                gr.attributePolicy.bind k.config.routingPolicies.find?)).flatMap fun y =>
                  opt (Bgp.importRoute r.config l.session y)
          a ++ e1 ++ e2
      | none => acc
    addAll cur (base ++ redist ++ recv)

def iter : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n+1, U => let V := stepU U; if V.map (·.size) == U.map (·.size) then U else iter n V

def Ufin : Array (Array Route) := iter 20 (Array.replicate N.size #[])

/-- The routes for the destination router `i` can hold. -/
def Uf (i : Nat) : Array Route := Ufin.getD i #[]


def menu : Nat → Ip → Array Route := fun _ _ => #[]

def upThenDownB (l : List Nat) : Bool := (List.range (l.length + 1)).any fun k =>
  decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin N.size) (r : Route) : Bool := match pathTiers N i r with
  | some l => upThenDownB l
  | none => false

/-- Next hop `nh` resolves at router `j` through one of its connected /31 routes. -/
def nhOK (j : Nat) (nh : Ip) : Bool :=
  match N.routers[j]? with
  | some r => r.base.any (fun c => c.network == Prefix.make nh ⟨31, by decide⟩ && !c.nonRouting)
  | none => false

def resolvedOK (j : Nat) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate || nhOK j nh
  | _ => true

def isBgpProto (x : Route) : Bool := x.protocol == .bgp || x.protocol == .ibgp

/-- Every BGP route router `l.sender` may select for the destination reaches router `j` over `l`. -/
def passB (j : Nat) (l : BgpLink) : Bool :=
  match N.routers[l.sender]?, N.routers[j]? with
  | some k, some r => (Uf l.sender).all fun x => !blk x.network || !isBgpProto x ||
      match Bgp.exportRoute k.config l.session.reverse x with
      | .ok (some e) => match Bgp.importRoute r.config l.session e with
        | .ok (some z) => resolvedOK j z
        | _ => false
      | _ => false
  | _, _ => false

def linkPass (u v : Fin N.size) : Bool :=
  match N.routers[v].bgpLinks.find? (·.sender == u.val) with
  | some l => passB v.val l
  | none => false

theorem e00_lt : 108 < N.size := by native_decide

def e00 : Fin N.size := ⟨108, e00_lt⟩

/-- The neighbors of `v` that send to it. -/
def senders (v : Fin N.size) : List (Fin N.size) :=
  (List.finRange N.size).filter fun u => N.routers[v].bgpLinks.any (·.sender == u.val)

/-- Paths from `e00` to the edge router `e`, one per aggregation router of `e`. -/
def pathsTo (e : Fin N.size) : List (List (Fin N.size × Fin N.size)) :=
  (senders e).filterMap fun a =>
    if !linkPass a e then none
    else if linkPass e00 a then some [(e00, a), (a, e)]
    else
      (senders a).findSome? fun c =>
        if !linkPass c a then none else
        (senders c).findSome? fun a0 =>
          if linkPass a0 c && linkPass e00 a0 then some [(e00, a0), (a0, c), (c, a), (a, e)]
          else none

def isEdgeB (i : Fin N.size) : Bool := tier (hostOf N i) == some 0

/-- `P` is a chain of links from `u` to `e`, each passing. -/
def chainOK (e : Fin N.size) : Fin N.size → List (Fin N.size × Fin N.size) → Bool
  | u, [] => u == e
  | u, (a, b) :: rest => a == u && linkPass a b && chainOK e b rest

def disjB (P Q : List (Fin N.size × Fin N.size)) : Bool :=
  P.all fun (u, v) => !Q.contains (u, v) && !Q.contains (v, u)

/-- The paths to edge router `e` are 6, valid and pairwise link-disjoint. -/
def pathsOK (e : Fin N.size) : Bool :=
  let ps := pathsTo e
  decide (6 ≤ ps.length) && ps.all (chainOK e e00) &&
    decide (ps.Pairwise fun P Q => disjB P Q = true)

def edgesOK : Bool := (List.finRange N.size).all fun e => !isEdgeB e || e == e00 || pathsOK e

def noSelfLinks : Bool := N.routers.all fun r => r.bgpLinks.all fun l => l.sender != r.index

def indexOK : Bool := (List.finRange N.size).all fun i => N.routers[i].index == i.val

/-- `edge0_0` originates the destination: some origination policy turns each routing route of
its `Uf` for the destination into a route. -/
def originOK : Bool :=
  match N.routers[e00].bgp with
  | some p => (bgpOrigination N.routers[e00].config p).any fun (name, mech) =>
      match name.bind N.routers[e00].config.routingPolicies.find? with
      | some pol => (Uf e00.val).all fun x => !blk x.network || x.nonRouting ||
          match Bgp.redistribute N.routers[e00].config p pol mech x with
          | .ok (some _) => true
          | _ => false
      | none => false
  | none => false

def baseOK : Bool := N.routers[e00].base.any fun c => blk c.network && !c.nonRouting

def safetyOK : Bool := N.routers.all (N.blockRouterCheck blk Uf menu)

def vfOK : Bool := (List.finRange N.size).all fun i => (Uf i).all fun r => !blk r.network || vfB i r

def fwdOK : Bool := N.routers.all fwdRouterB

end FatTree.Irregular.K12.Trial

namespace FatTree.Irregular.K12.Trial
open LeanBatfish LeanBatfish.Model FatTree

def bgpAllOK : Bool := N.routers.all fun r => r.bgp.isSome

def advOK : Bool := N.routers.all fun r => r.bgpLinks.all fun l => l.session.reverse.advertiseInactive

end FatTree.Irregular.K12.Trial
