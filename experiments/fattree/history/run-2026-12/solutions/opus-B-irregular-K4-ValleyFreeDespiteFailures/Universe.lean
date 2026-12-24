import experiments.fattree.spec.irregular.k4.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import LeanBatfishLib

/-! The routes each router may hold for a block of networks: a closure computed on the
network, checked by `Network.blockRouterCheck`. -/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model

def addNew (acc : Array Route) (y : Route) : Array Route :=
  if acc.contains y then acc else acc.push y

def optRoute : EvalM (Option Route) → Option Route
  | .ok (some y) => some y
  | _ => none

/-- One round of the closure for router `i`. -/
def growAt (N : Network) (block : Prefix → Bool) (U : Array (Array Route)) (i : Nat) :
    Array Route :=
  match N.routers[i]? with
  | none => #[]
  | some r =>
    let mine := U.getD i #[]
    let acc := r.base.foldl (fun acc y => if block y.network then addNew acc y else acc) mine
    let acc := match r.bgp with
      | none => acc
      | some p => (bgpOrigination r.config p).foldl (init := acc) fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | none => acc
        | some pol => mine.foldl (init := acc) fun acc x =>
          if !block x.network then acc else
          match optRoute (Bgp.redistribute r.config p pol mech x) with
          | some y => if block y.network then addNew acc y else acc
          | none => acc
    r.bgpLinks.foldl (init := acc) fun acc l =>
      match N.routers[l.sender]? with
      | none => acc
      | some k =>
        let s := l.session.reverse
        (U.getD l.sender #[]).foldl (init := acc) fun acc x =>
          if !block x.network then acc else
          let imp (e : EvalM (Option Route)) (acc : Array Route) : Array Route :=
            match optRoute e with
            | some y => match optRoute (Bgp.importRoute r.config l.session y) with
              | some z => if block z.network then addNew acc z else acc
              | none => acc
            | none => acc
          let acc := imp (Bgp.exportRoute k.config s x) acc
          if x.isBgpRoute then acc else
          imp (Bgp.exportMainRibRoute k.config s x fun g =>
            (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
              gr.attributePolicy.bind k.config.routingPolicies.find?) acc

def closureArr (N : Network) (block : Prefix → Bool) : Nat → Array (Array Route)
  | 0 => Array.replicate N.size #[]
  | t + 1 => let U := closureArr N block t
    (Array.range N.size).map fun i => growAt N block U i

end FatTree.Irregular.K4.Trial

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The destination's block. -/
def blockD (p : Prefix) : Bool := decide (p = FatTree.dst)

/-- The next hops router `i` learns routes over: its BGP neighbors' addresses. -/
def nhIps (i : Nat) : List Ip :=
  (network.routers[i]?.map fun r => r.bgpLinks.toList.map (·.session.remoteIp)).getD []

/-- The networks of the links' next hops. -/
def linkNets : List Prefix :=
  ((List.range network.size).flatMap nhIps).map fun ip => Prefix.make ip ⟨31, by decide⟩

def blockC (p : Prefix) : Bool := decide (p ∈ linkNets)

def UDarr : Array (Array Route) := closureArr network blockD 8
def UCarr : Array (Array Route) := closureArr network blockC 8
def UD (i : Nat) : Array Route := UDarr.getD i #[]
def UC (i : Nat) : Array Route := UCarr.getD i #[]

def menu0 : Nat → Ip → Array Route := fun _ _ => #[]

/-- The indices of the converged predicates. -/
inductive Idx | conn | connD | sel
  deriving DecidableEq, Hashable, Repr

instance : BEq Idx := instBEqOfDecidableEq

def origin : Nat := 12

def nhOk (i : Nat) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => decide (nh ∈ nhIps i)
  | _ => true

/-- What `u` sends over link `l` of `v` of any route it may hold for the destination arrives. -/
def linkOk (v : Nat) (l : BgpLink) : Bool :=
  match network.routers[l.sender]?, network.routers[v]? with
  | some k, some r =>
    (UD l.sender).all fun x => !blockD x.network || decide (x.protocol = .connected) ||
      match optRoute (Bgp.exportRoute k.config l.session.reverse x) with
      | some e => match optRoute (Bgp.importRoute r.config l.session e) with
        | some z => blockD z.network && nhOk v z
        | none => false
      | none => false
  | _, _ => false

def edgeOk (u v : Nat) : Bool :=
  v != origin && (network.routers[v]?.map fun r => r.bgpLinks.any fun l =>
    l.sender == u && linkOk v l).getD false

def roots : List (Root network.size Idx) :=
  ((List.finRange network.size).map fun v => ({ router := v, concl := .conn } : Root network.size Idx)) ++
  ((List.finRange network.size).filter (fun v => v.val == origin)).flatMap fun v =>
    [({ router := v, concl := .connD } : Root network.size Idx),
     { router := v, own := [.connD], concl := .sel }]

def edges : List (Edge network.size Idx) :=
  (List.finRange network.size).flatMap fun v => (List.finRange network.size).filterMap fun u =>
    if edgeOk u.val v.val then
      some ({ src := u, prem := .sel, dst := v, own := [.conn], concl := .sel } : Edge network.size Idx)
    else none

def isEdgeB (i : Fin network.size) : Bool := FatTree.tier (FatTree.hostOf network i) == some 0

def targets : List (Fin network.size × Idx) :=
  ((List.finRange network.size).filter isEdgeB).map fun v => (v, .sel)

def cert (f : Fin network.size × Idx) : List Chain := findChains roots edges 2 f.1 f.2

end FatTree.Irregular.K4.Trial
