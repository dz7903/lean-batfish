import experiments.fattree.spec.guarded.k4.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import LeanBatfishLib

namespace FatTree.Guarded.K4.Trial

open LeanBatfish LeanBatfish.Model

/-- Add a route to an array if it is new. -/
def addNew (acc : Array Route) (y : Route) : Array Route := if acc.contains y then acc else acc.push y

def addOpt (block : Prefix → Bool) (acc : Array Route) : EvalM (Option Route) → Array Route
  | .ok (some y) => if block y.network then addNew acc y else acc
  | _ => acc

/-- One round of growing the candidate sets `U`. -/
def growU (N : Network) (block : Prefix → Bool) (U : Array (Array Route)) : Array (Array Route) :=
  (List.range N.size).toArray.map fun i =>
    let r := N.routers[i]!
    let mine := U[i]!
    -- base routes
    let acc := r.base.foldl (fun acc y => if block y.network then addNew acc y else acc) mine
    -- redistribution
    let acc := match r.bgp with
      | some p => (bgpOrigination r.config p).foldl (init := acc) fun acc (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => mine.foldl (fun acc x => if block x.network then addOpt block acc (Bgp.redistribute r.config p pol mech x) else acc) acc
          | none => acc
      | none => acc
    r.bgpLinks.foldl (init := acc) fun acc l =>
      match N.routers[l.sender]? with
      | some k =>
        let s := l.session.reverse
        (U[l.sender]!).foldl (init := acc) fun acc x =>
          if !block x.network then acc else
          let imp : Array Route → EvalM (Option Route) → Array Route := fun acc e => match e with
            | .ok (some y) => addOpt block acc (Bgp.importRoute r.config l.session y)
            | _ => acc
          let acc := imp acc (Bgp.exportRoute k.config s x)
          if x.isBgpRoute then acc else
          imp acc (Bgp.exportMainRibRoute k.config s x fun g =>
            (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
              gr.attributePolicy.bind k.config.routingPolicies.find?)
      | none => acc

def closeU (N : Network) (block : Prefix → Bool) : Nat → Array (Array Route)
  | 0 => (List.range N.size).toArray.map fun _ => #[]
  | k + 1 => growU N block (closeU N block k)

end FatTree.Guarded.K4.Trial

namespace FatTree.Guarded.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-! ## The blocks and the routes routers may hold in them -/

/-- Block 1: the destination. -/
def blk1 : Prefix → Bool := (· == dst)

/-- The prefixes of the point-to-point links. -/
def linkNets : Array Prefix := network.routers.foldl (fun acc r =>
  acc ++ ((r.base.filter fun y => y.protocol == .connected && y.network.len.val == 31).map (·.network))) #[]

/-- Block 2: the link prefixes. -/
def blk2 : Prefix → Bool := fun p => linkNets.contains p

def U1arr : Array (Array Route) := closeU network blk1 8
def U2arr : Array (Array Route) := closeU network blk2 8
def U1 (k : Nat) : Array Route := U1arr[k]?.getD #[]
def U2 (k : Nat) : Array Route := U2arr[k]?.getD #[]

def noMenu : Nat → Ip → Array Route := fun _ _ => #[]

/-! ## Next hops a router needs to resolve -/

def nhOf (z : Route) : Option Ip := match z.nextHop with
  | .ip nh => some nh
  | _ => none

/-- The address `nh` resolves at router `v` through a connected base route, the only route of
block 2 for its prefix. -/
def connOkB (v : Nat) (nh : Ip) : Bool :=
  (network.routers[v]!).base.any fun c => !c.nonRouting && blk2 c.network &&
    (U2 v).all fun y => y.network != c.network ||
      (!y.nonForwarding && y.network == Prefix.make nh y.network.len)

/-- The good routes: those a BGP RIB may select (routing routes have positive distance). -/
def goodB (r : Route) : Bool := r.nonRouting || r.admin != 0

/-- Over the BGP link `l` of router `v`, every good route of the sender for the destination
is sent and taken, with a next hop `v` resolves. -/
def linkOkB (v : Nat) (l : BgpLink) : Bool :=
  match network.routers[l.sender]? with
  | none => false
  | some k =>
    k.bgp.isSome && !l.session.reverse.additionalPaths &&
    (U1 l.sender).all fun r => !(r.network == dst && goodB r) ||
      match Bgp.exportRoute k.config l.session.reverse r with
      | .ok (some e) => match Bgp.importRoute (network.routers[v]!).config l.session e with
        | .ok (some z) => z.network == dst && goodB z &&
            match nhOf z with
            | some nh => connOkB v nh
            | none => true
        | _ => false
      | _ => false

end FatTree.Guarded.K4.Trial

namespace FatTree.Guarded.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-! ## The CB-graph -/

/-- The converged predicates: next hops resolve (`conn`), `edge0_0` has its connected route
for the destination (`orig`), the router selects a good route for the destination that it
sends on (`sel`). -/
inductive Idx where
  | conn | orig | sel
  deriving DecidableEq, Repr, Hashable

theorem network_size : network.size = 20 := by native_decide

/-- `edge0_0`. -/
def e00 : Fin network.size := ⟨12, by rw [network_size]; decide⟩

/-- `edge0_0`'s connected route for the destination. -/
def c0 : Route := ((network.routers[12]!).base.find? (·.network == dst)).getD default

def roots : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
    [{ router := e00, concl := .orig }, { router := e00, own := [.orig], concl := .sel }]

def edgesOf : List (Edge network.size Idx) :=
  (List.finRange network.size).flatMap fun v =>
    network.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < network.size ∧ linkOkB v l = true ∧ v.val ≠ 12 then
        some { src := ⟨l.sender, h.1⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
      else none

def targets : List (Fin network.size × Idx) :=
  ((List.finRange network.size).filter fun i => tier (hostOf network i) == some 0).map (·, .sel)

def cert (f : Fin network.size × Idx) : List Chain :=
  if f.1 = e00 then [⟨roots.length - 1, []⟩, ⟨roots.length - 1, []⟩]
  else findChains roots edgesOf 2 f.1 f.2

/-! ## Valley-free paths, by computation -/

def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin network.size) (r : Route) : Bool :=
  match pathTiers network i r with
  | some l => upThenDownB l
  | none => false

end FatTree.Guarded.K4.Trial
