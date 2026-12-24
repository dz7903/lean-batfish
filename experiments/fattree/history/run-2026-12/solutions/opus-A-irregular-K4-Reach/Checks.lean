import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.Reach
import LeanBatfishLib

/-!
# Computed facts about the 4-pod `irregular` fat tree

The routes each router may hold for the destination (`U`), computed by closure, and the checks
the proof of `reach` relies on, all decided by evaluation.
-/

namespace FatTree.Irregular.K4.Proof

open LeanBatfish LeanBatfish.Model FatTree

/-- The block: the destination alone. -/
def blk (p : Prefix) : Bool := p == dst

def okRoute : EvalM (Option Route) → Array Route
  | .ok (some y) => if blk y.network then #[y] else #[]
  | _ => #[]

def addAll (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if a.contains y then a else a.push y) acc

/-- One round of the closure: what each router may hold for the destination. -/
def stepU (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.mapIdx fun i r =>
    let cur := U.getD i #[]
    let base := r.base.filter (blk ·.network)
    let redis : Array Route := match r.bgp with
      | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => cur.foldl (fun a x => a ++ okRoute (Bgp.redistribute r.config p pol mech x)) acc
          | none => acc
      | none => #[]
    let recv : Array Route := r.bgpLinks.foldl (init := #[]) fun acc l =>
      match N.routers[l.sender]? with
      | some k => (U.getD l.sender #[]).foldl (init := acc) fun a x =>
          let s := l.session.reverse
          let a := match Bgp.exportRoute k.config s x with
            | .ok (some y) => a ++ okRoute (Bgp.importRoute r.config l.session y)
            | _ => a
          if x.isBgpRoute then a else
            match Bgp.exportMainRibRoute k.config s x (fun g =>
              (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                gr.attributePolicy.bind k.config.routingPolicies.find?) with
            | .ok (some y) => a ++ okRoute (Bgp.importRoute r.config l.session y)
            | _ => a
      | none => acc
    addAll (addAll (addAll cur base) redis) recv

def iterU (N : Network) : Nat → Array (Array Route)
  | 0 => Array.replicate N.size #[]
  | n + 1 => stepU N (iterU N n)

def Uarr : Array (Array Route) := iterU network 8

/-- The routes router `i` may hold for the destination. -/
def U (i : Nat) : Array Route := Uarr.getD i #[]

def menu : Nat → Ip → Array Route := fun _ _ => #[]

/-- The root of the tree: `edge0_0`. -/
def root : Nat := 12

/-- Next hop `z` resolves through a connected route of `r`'s base routes. -/
def resolvesB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => z.protocol == .aggregate || r.base.any fun c =>
      c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding &&
      c.network == Prefix.make nh c.network.len
  | _ => true

/-- The routes of the parent that matter: at the root, its BGP routes it originated. -/
def selB (k : Router) (isRoot : Bool) (x : Route) : Bool :=
  if isRoot then (x.protocol == .bgp || x.protocol == .ibgp) && (k.config.exportBgpFromBgpRib &&
    (x.bgp.map (·.receivedFrom)) == some .self) else true

/-- Every route for the destination parent `p` may select reaches router `i` over a session. -/
def edgeCheck (N : Network) (p i : Nat) : Bool :=
  match N.routers[i]?, N.routers[p]? with
  | some r, some k => r.bgpLinks.any fun l => l.sender == p && !l.session.reverse.additionalPaths &&
      (U p).all fun x => !blk x.network || !selB k (p == root) x ||
        match Bgp.exportRoute k.config l.session.reverse x with
        | .ok (some e) => match Bgp.importRoute r.config l.session e with
          | .ok (some z) => resolvesB r z && z.network == dst
          | _ => false
        | _ => false
  | _, _ => false

/-- The parent of each router in the spanning tree, and its depth. -/
def parent : Nat → Nat
  | 0 => 12 | 1 => 12 | 2 => 8 | 3 => 10 | 4 => 8 | 5 => 10 | 6 => 8 | 7 => 10
  | 8 => 0 | 9 => 0 | 10 => 1 | 11 => 1 | 13 => 0
  | 14 => 2 | 15 => 2 | 16 => 4 | 17 => 4 | 18 => 6 | 19 => 6
  | _ => 12

def depth : Nat → Nat
  | 12 => 0
  | 0 | 1 => 1
  | 8 | 9 | 10 | 11 | 13 => 2
  | 2 | 3 | 4 | 5 | 6 | 7 => 3
  | _ => 4

/-- What each router needs, besides the block check. -/
def routerCheck (N : Network) (i : Nat) : Bool :=
  match N.routers[i]? with
  | some r => r.index == i && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
      r.bgpLinks.all (·.sender < N.size) &&
      (match r.bgp with
        | some p => !(Bgp.ribSettings p).multipath
        | none => false) &&
      (if i == root then
        r.announcements.isEmpty &&
        (match r.bgp with | some p => p.aggregates.isEmpty | none => false) &&
        (U i).all (fun x => !blk x.network || !(x.protocol == .bgp || x.protocol == .ibgp) ||
          selB r true x)
      else
        r.base.all (outsideB blk ·.network) &&
        (U i).all (fun x => !blk x.network || !x.nonRouting) &&
        depth (parent i) + 1 == depth i && edgeCheck N (parent i) i)
  | none => false

/-- The root originates the destination: a connected route redistributed into BGP. -/
def rootOrigB (r : Router) : Bool :=
  match r.bgp with
  | some p => r.base.any fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting &&
      (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => (match Bgp.redistribute r.config p pol mech c with
          | .ok (some y) => y.network == dst
          | _ => false)
        | none => false
  | none => false

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem blockCheck_ok :
    network.routers.all (network.blockRouterCheck blk U menu) = true := by native_decide

theorem size_eq : network.size = 20 := by native_decide

theorem index_eq : ∀ i : Fin network.size, network.routers[i].index = i.val := by native_decide

theorem ospf_none : ∀ i : Fin network.size,
    network.routers[i].ospfLinks.size = 0 ∧ network.routers[i].isisLinks.size = 0 := by
  native_decide

theorem senders_lt : ∀ i : Fin network.size, ∀ l ∈ network.routers[i].bgpLinks.toList,
    l.sender < network.size := by native_decide

theorem no_multipath : ∀ i : Fin network.size,
    network.routers[i].bgp.map (fun p => (Bgp.ribSettings p).multipath) = some false := by
  native_decide

theorem root_lt : root < network.size := by native_decide

theorem root_facts :
    (network.routers[root]'root_lt).announcements.size = 0 ∧
    ((network.routers[root]'root_lt).bgp.map (·.aggregates.size)) = some 0 ∧
    (U root).all (fun x => !blk x.network || !(x.protocol == .bgp || x.protocol == .ibgp) ||
      selB (network.routers[root]'root_lt) true x) = true ∧
    rootOrigB (network.routers[root]'root_lt) = true := by native_decide

theorem nonroot_facts : ∀ i : Fin network.size, i.val ≠ root →
    network.routers[i].base.all (outsideB blk ·.network) = true ∧
    (U i).all (fun x => !blk x.network || !x.nonRouting) = true ∧
    parent i < network.size ∧ depth (parent i) + 1 = depth i ∧
    edgeCheck network (parent i) i = true := by native_decide

end FatTree.Irregular.K4.Proof
