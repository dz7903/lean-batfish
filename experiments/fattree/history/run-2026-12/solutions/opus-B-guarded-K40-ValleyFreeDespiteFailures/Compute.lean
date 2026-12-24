import experiments.fattree.spec.guarded.k40.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import LeanBatfishLib

/-!
# Computed data for the proof

The routes each router may hold for the destination (`Utab`), computed as a fixpoint of what
the routers' policies let through, and the data of the CB-graph.
-/

set_option maxRecDepth 100000

namespace FatTree.Guarded.K40.Trial

open LeanBatfish LeanBatfish.Model

/-- The block: the destination prefix only. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

/-- The generated-route attribute policy lookup that `sendFitsB` uses. -/
def attrOf (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- What `x`, held by `k`, gives at the receiver over session `s'` (seen from the receiver). -/
def sendResults (k : Router) (s : Bgp.Session) (c : Configuration) (s' : Bgp.Session)
    (x : Route) : Array Route :=
  let imp : EvalM (Option Route) → Array Route := fun e => match e with
    | .ok (some y) => match Bgp.importRoute c s' y with
      | .ok (some z) => #[z]
      | _ => #[]
    | _ => #[]
  imp (Bgp.exportRoute k.config s x) ++
    (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x (attrOf k)))

def redistResults (r : Router) (cur : Array Route) : Array Route :=
  match r.bgp with
  | none => #[]
  | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | some pol => (cur.filter (blk ·.network)).flatMap fun x =>
        match Bgp.redistribute r.config p pol mech x with
        | .ok (some y) => #[y]
        | _ => #[]
    | none => #[]

def addNew (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if a.contains y then a else a.push y) acc

/-- One round of semi-naive propagation: only what was new in the last round (`D`) is sent. -/
def stepD (N : Network) (U D : Array (Array Route)) : Array (Array Route) × Array (Array Route) :=
  let res := N.routers.map fun r =>
    let cur := U.getD r.index #[]
    let recv := r.bgpLinks.flatMap fun l =>
      match N.routers[l.sender]? with
      | some k => ((D.getD l.sender #[]).filter (blk ·.network)).flatMap
          (sendResults k l.session.reverse r.config l.session)
      | none => #[]
    let cands := redistResults r (D.getD r.index #[]) ++ recv
    let new := cands.foldl (fun acc y => if cur.contains y || acc.contains y then acc else acc.push y) #[]
    (cur ++ new, new)
  (res.map (·.1), res.map (·.2))

def iterD (N : Network) : Nat → Array (Array Route) → Array (Array Route) → Array (Array Route)
  | 0, U, _ => U
  | f + 1, U, D => if D.all (·.isEmpty) then U else
      let (U', D') := stepD N U D; iterD N f U' D'

def initU (N : Network) : Array (Array Route) :=
  N.routers.map fun r => addNew #[] (r.base.filter (blk ·.network))

def Utab : Array (Array Route) :=
  iterD network 30 (initU network) (initU network)

end FatTree.Guarded.K40.Trial

namespace FatTree.Guarded.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The routes router `i` may hold for the destination. -/
def U (i : Nat) : Array Route := Utab.getD i #[]

/-- No announcements from outside. -/
def menu : Nat → Ip → Array Route := fun _ _ => #[]

section
variable (N : Network)

/-- The base routes of router `i` for the destination. -/
def Dl (i : Nat) : Array Route :=
  match N.routers[i]? with
  | some r => r.base.filter (blk ·.network)
  | none => #[]

/-- The next hops router `i` must resolve: its neighbours' addresses. -/
def NH (i : Nat) : Array Ip :=
  match N.routers[i]? with
  | some r => r.bgpLinks.map (·.session.remoteIp)
  | none => #[]

/-- `nh` is in the network of a routing base route of `r`. -/
def coveredB (r : Router) (nh : Ip) : Bool :=
  r.base.any fun c => !c.nonRouting &&
    (List.range 33).any fun len => if h : len < 33 then c.network == Prefix.make nh ⟨len, h⟩ else false

/-- Route `w`, held by `k`, sent over `s` and imported over `s'` by `c`, arrives with a next
hop among `nhs`. -/
def sendOk (k : Router) (s : Bgp.Session) (c : Configuration) (s' : Bgp.Session) (nhs : Array Ip)
    (w : Route) : Bool :=
  match Bgp.exportRoute k.config s w with
  | .ok (some e) => match Bgp.importRoute c s' e with
    | .ok (some z) => match z.nextHop with
      | .ip nh => nhs.contains nh
      | _ => false
    | _ => false
  | _ => false

/-- The link `l` into router `j` carries a CB-edge. -/
def linkOk (j : Nat) (l : BgpLink) : Bool :=
  match N.routers[l.sender]?, N.routers[j]? with
  | some k, some r =>
    (Dl N j).isEmpty && (U l.sender).any (fun w => blk w.network && w.bgp.isSome) &&
    (U l.sender).all fun w => !(blk w.network && w.bgp.isSome) ||
      sendOk k l.session.reverse r.config l.session (NH N j) w
  | _, _ => false

end

inductive Pred where
  | conn
  | has
  deriving DecidableEq, Hashable, Repr

instance : BEq Pred := instBEqOfDecidableEq

def e00 : Nat := 1200

section
variable (N : Network)

def rtr (i : Fin N.size) : Router := N.routers[i]

def mkEdge (j : Fin N.size) (l : BgpLink) : Option (Edge N.size Pred) :=
  if h : l.sender < N.size then
    some { src := ⟨l.sender, h⟩, prem := .has, dst := j, own := [.conn], concl := .has }
  else none

def edgesL : List (Edge N.size Pred) :=
  (List.finRange N.size).flatMap fun j =>
    ((rtr N j).bgpLinks.toList.filter (linkOk N j.val)).filterMap (mkEdge N j)

def rootsL : List (Root N.size Pred) :=
  ((List.finRange N.size).map fun i => { router := i, own := [], concl := .conn }) ++
    ((List.finRange N.size).filter (·.val == e00)).map
      fun i => { router := i, own := [.conn], concl := .has }

def targets : List (Fin N.size × Pred) :=
  ((List.finRange N.size).filter fun i => FatTree.tier (FatTree.hostOf N i) == some 0).map (·, .has)

def cert (S : Search N.size Pred) (f : Fin N.size × Pred) : List Chain := S.findChains 20 f.1 f.2

/-! ## Valley-freeness, computed -/

/-- The tier of an AS number of the fabric, by arithmetic. -/
def tm (a : Nat) : Option Nat :=
  if a / 100000 == 42001 then some 2
  else if a / 1000000 == 4200 && (a % 1000) / 100 == 1 then some 1
  else if a / 1000000 == 4200 && (a % 1000) / 100 == 2 then some 0
  else none

def asTier (t : Nat → Option Nat) (s : AsSet) : Option Nat :=
  match s.asns.toList, s.confederation with
  | [a], false => t a
  | _, _ => none

def pathTiersWith (t : Nat → Option Nat) (i : Fin N.size) (r : Route) :
    Option (List Nat) := do
  let ts ← r.asPath.toList.reverse.mapM (asTier t)
  let t ← FatTree.tier (FatTree.hostOf N i)
  pure (ts ++ [t])

def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin N.size) (r : Route) : Bool :=
  match pathTiersWith N tm i r with
  | some l => upThenDownB l
  | none => false

/-- The single ASes of an AS path. -/
def pathAses (r : Route) : List Nat :=
  r.asPath.toList.flatMap fun s => s.asns.toList

def allAsRaw : List Nat :=
  (List.finRange N.size).flatMap fun i => (U i.val).toList.flatMap pathAses

def allAs : List Nat := (Std.HashSet.ofList (allAsRaw N)).toList

/-! ## The checks -/

def routerChecks (i : Fin N.size) : Bool :=
  let r := rtr N i
  r.index == i.val &&
  N.blockRouterCheck blk U menu r &&
  fwdRouterB r &&
  r.bgpLinks.all (fun l => l.sender != i.val && !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.all (fun g => !blk g.network)) &&
  (NH N i).all (coveredB r) &&
  (r.bgp.map (fun p => !(Bgp.ribSettings p).multipath)).getD false &&
  ((Dl N i).isEmpty ||
    ((Dl N i).size == 1 && (Dl N i).all (fun x => !x.nonRouting) &&
      (U i).all fun w => !blk w.network || w.nonRouting || (Dl N i).contains w)) &&
  (!(Dl N i).isEmpty || (U i).all fun w => !blk w.network || (!w.nonRouting && w.bgp.isSome)) &&
  (U i).all (fun w => !blk w.network || vfB N i w)

/-- Checks specific to edge0_0, router `i`. -/
def e00Checks (i : Fin N.size) : Bool :=
  let r := rtr N i
  r.config.exportBgpFromBgpRib && r.announcements.isEmpty &&
  (match r.bgp with
   | some p => (Dl N i).all fun x => (bgpOrigination r.config p).any fun (name, mech) =>
       match name.bind r.config.routingPolicies.find? with
       | some pol => match Bgp.redistribute r.config p pol mech x with
         | .ok (some _) => true
         | _ => false
       | none => false
   | none => false) &&
  (Dl N i).size == 1 &&
  r.bgpLinks.all (fun l => match N.routers[l.sender]? with
    | some k => inU blk (U l.sender) (sendFitsB blk #[] k l.session.reverse r.config l.session)
    | none => false) &&
  (U i).all (fun w => !blk w.network || !w.nonRouting ||
    (w.bgp.isSome && (w.bgp.map (·.receivedFrom)) == some .self))

/-- The chain check, with the roots and edges computed once. -/
def chainsAll (R : List (Root N.size Pred)) (E : List (Edge N.size Pred))
    (T : List (Fin N.size × Pred)) (C : Fin N.size × Pred → List Chain) : Bool :=
  T.all fun f => chainsOk R E 19 f.1 f.2 (C f)

def allChecks (C : Fin N.size × Pred → List Chain) : Bool :=
  N.stepCheck && (List.finRange N.size).all (routerChecks N) &&
  (List.finRange N.size).all (fun i => i.val != e00 || e00Checks N i) &&
  (allAs N).all (fun a => FatTree.tierOfAs N a == tm a) &&
  chainsAll N (rootsL N) (edgesL N) (targets N) C

end


/-! ## Certificates

Disjoint chains for each edge router, found from the shape of the CB-graph (not trusted:
`chainsOk` checks them). Chain `i` of an edge router goes up from edge0_0 to its pod's
aggregation router `i` (through aggregation router `i` of pod 0 and a core of group `i`). -/

/-- The CB-edges into each router: source and position. -/
def inEdgesOf (E : List (Edge network.size Pred)) : Std.HashMap Nat (Array (Nat × Nat)) :=
  E.zipIdx.foldl (init := {}) fun m (e, j) =>
    m.alter e.dst.val fun a => some ((a.getD #[]).push (e.src.val, j))

def inEdgesC : Std.HashMap Nat (Array (Nat × Nat)) := inEdgesOf (edgesL network)

def fromE00 (a : Nat) : Option Nat :=
  ((inEdgesC.getD a #[]).find? (·.1 == e00)).map (·.2)

def certF (f : Fin network.size × Pred) : List Chain :=
  let rootE00 := network.size
  if f.1.val == e00 then List.replicate 20 { root := rootE00, edges := [] } else
  (inEdgesC.getD f.1.val #[]).toList.filterMap fun (a, ea) =>
    match fromE00 a with
    | some e1 => some { root := rootE00, edges := [e1, ea] }
    | none => match (inEdgesC.getD a #[])[0]? with
      | some (c, ec) => match (inEdgesC.getD c #[])[0]? with
        | some (g, eg) => (fromE00 g).map fun e1 => { root := rootE00, edges := [e1, eg, ec, ea] }
        | none => none
      | none => none

end FatTree.Guarded.K40.Trial
