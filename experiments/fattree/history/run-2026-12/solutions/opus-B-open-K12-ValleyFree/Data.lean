import experiments.fattree.spec.open.k12.Model
import experiments.fattree.spec.Properties.ValleyFree
import LeanBatfishLib
import experiments.fattree.runs.trial.Wan

/-!
# Computed data for the proof

The block of networks (the destination only), the routes `U v` each router may hold for it
(a fixpoint over what routers send each other), and the CB-graph's roots and edges.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model

/-- The block: the destination. -/
def blk (p : Prefix) : Bool := decide (p = FatTree.dst)

def optR : EvalM (Option Route) → Array Route
  | .ok (some y) => if blk y.network then #[y] else #[]
  | _ => #[]

def addAll (a b : Array Route) : Array Route :=
  b.foldl (fun acc x => if acc.contains x then acc else acc.push x) a

/-- One round: what router `r` may hold for the destination, given what each router may hold. -/
def gen (N : Network) (U : Array (Array Route)) (r : Router) : Array Route :=
  let mine := U.getD r.index #[]
  let base := r.base.filter (blk ·.network)
  let red := match r.bgp with
    | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => mine.foldl (init := acc) fun acc x =>
            acc ++ optR (Bgp.redistribute r.config p pol mech x)
        | none => acc
    | none => #[]
  let recv := r.bgpLinks.foldl (init := #[]) fun acc l =>
    match N.routers[l.sender]? with
    | some k => (U.getD l.sender #[]).foldl (init := acc) fun acc x =>
        let s := l.session.reverse
        let imp : EvalM (Option Route) → Array Route := fun e => match e with
          | .ok (some y) => optR (Bgp.importRoute r.config l.session y)
          | _ => #[]
        let a := imp (Bgp.exportRoute k.config s x)
        let b := if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x fun g =>
          (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
            gr.attributePolicy.bind k.config.routingPolicies.find?)
        acc ++ a ++ b
    | none => acc
  addAll mine (base ++ red ++ recv)

def iter (N : Network) (U : Array (Array Route)) : Array (Array Route) := N.routers.map (gen N U)

def closure (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n + 1, U => let U' := iter N U; if U' == U then U else closure N n U'

/-- The routes for the destination each router may hold. -/
def Utab : Array (Array Route) := closure network 30 (Array.replicate network.size #[])

def U (i : Nat) : Array Route := Utab.getD i #[]

/-! ## Valley-freeness, computed -/

def utdB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin network.size) (r : Route) : Bool :=
  match FatTree.pathTiers network i r with
  | some l => utdB l
  | none => false

/-! ## The CB-graph -/

/-- `edge0_0`, the origin. -/
def e0 : Nat := 108

/-- The predicates: next hops resolve (`base`), the router selects an exportable route for the
destination (`has`). -/
inductive Idx
  | base
  | has
  deriving DecidableEq, Repr, Inhabited

/-- What router `k` sends of a route of `U` for the destination over link `l` of `w` reaches
`w`'s candidates, with the next hop of the link. -/
def linkOkB (k w : Router) (l : BgpLink) : Bool :=
  !l.session.reverse.additionalPaths &&
  (U l.sender).all fun x => !blk x.network || (!x.nonRouting && x.admin < 20) ||
    match Bgp.exportRoute k.config l.session.reverse x with
    | .ok (some e) => match Bgp.importRoute w.config l.session e with
      | .ok (some z) =>
        (match z.nextHop with | .ip nh => nh == l.session.remoteIp | _ => false) && blk z.network
      | _ => false
    | _ => false

def edgesOf (N : Network) (i : Fin N.size) : List (LeanBatfish.Theory.IndexedCBGraph.Edge N.size Idx) :=
  if i.val = e0 then [] else
  N.routers[i].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < N.size then
      if linkOkB N.routers[l.sender] N.routers[i] l then
        some { src := ⟨l.sender, h⟩, prem := .has, dst := i, own := [.base], concl := .has }
      else none
    else none

def edges : List (LeanBatfish.Theory.IndexedCBGraph.Edge network.size Idx) :=
  (List.finRange network.size).flatMap (edgesOf network)

def roots : List (LeanBatfish.Theory.IndexedCBGraph.Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := .base }) ++
    (if h : e0 < network.size then [{ router := ⟨e0, h⟩, own := [.base], concl := .has }] else [])

/-! ## Checks -/

/-- The next hop of each session resolves through a connected route, and the base routes for
the destination are routing routes. -/
def baseOkB (r : Router) : Bool :=
  r.bgpLinks.all (fun l => r.base.any fun c => !c.nonRouting &&
    (List.finRange 33).any fun len => decide (c.network = Prefix.make l.session.remoteIp len)) &&
  r.base.all (fun c => !blk c.network || !c.nonRouting)

/-- What `bgpCandidates_admin` needs, with distance 20. -/
def adminOkB (r : Router) : Bool :=
  r.config.keepsAdmin && r.announcements.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.externalPeers.all (fun e => 20 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) &&
  r.bgpLinks.all (fun l => 20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))

/-- The WAN's announcements for the destination are rejected. -/
def wanOkB (r : Router) : Bool :=
  r.externalPeers.all fun e => match e.2.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
    | some pol => rejectsFirstB r.config pol FatTree.dst
    | none => false

/-- The origin: it redistributes each routing route of `U` it may hold for the destination, and
exports the routes of `U` it may select from its BGP RIB. -/
def originOkB (r : Router) : Bool :=
  match r.bgp with
  | some p =>
    r.base.any (fun c => blk c.network) &&
    (U r.index).all (fun x => !blk x.network || x.nonRouting ||
      (bgpOrigination r.config p).any fun (name, mech) => match name.bind r.config.routingPolicies.find? with
        | some pol => (match Bgp.redistribute r.config p pol mech x with
          | .ok (some y) => blk y.network
          | _ => false)
        | none => false) &&
    (U r.index).all (fun x => !blk x.network || (!x.nonRouting && x.admin < 20) ||
      (r.config.exportBgpFromBgpRib && (x.bgp.map (·.receivedFrom)) == some .self))
  | none => false

/-- The other routers: their base routes are outside the block, and the routes of `U` for the
destination are routing BGP routes. -/
def otherOkB (r : Router) : Bool :=
  r.base.all (outsideB blk ·.network) &&
  (U r.index).all (fun x => !blk x.network || (!x.nonRouting && 20 ≤ x.admin))

def routerOkB (N : Network) (vf : Fin N.size → Route → Bool) (i : Fin N.size) : Bool :=
  let r := N.routers[i]
  r.index == i.val && N.blockRouterCheck blk U (fun _ _ => #[]) r && fwdRouterB r &&
  baseOkB r && adminOkB r && wanOkB r &&
  (if i.val = e0 then originOkB r else otherOkB r) &&
  (U i).all (fun x => !blk x.network || vf i x)

def edgeOkB (N : Network) (e : LeanBatfish.Theory.IndexedCBGraph.Edge N.size Idx) : Bool :=
  decide (e.prem = .has) && decide (e.own = [.base]) && decide (e.concl = .has) &&
  e.dst.val != e0 && e.src != e.dst &&
  N.routers[e.dst].bgpLinks.any fun l =>
    l.sender == e.src.val && linkOkB N.routers[e.src] N.routers[e.dst] l

def rootOkB (r : LeanBatfish.Theory.IndexedCBGraph.Root network.size Idx) : Bool :=
  (decide (r.own = []) && decide (r.concl = .base)) ||
  (r.router.val == e0 && decide (r.own = [.base]) && decide (r.concl = .has))

def allOkB : Bool :=
  network.stepCheck &&
  (List.finRange network.size).all (routerOkB network vfB) &&
  edges.all (edgeOkB network) && roots.all rootOkB &&
  (let K := LeanBatfish.Theory.IndexedCBGraph.closure roots edges 8
   (List.finRange network.size).all fun v => decide ((v, Idx.has) ∈ K) && decide ((v, Idx.base) ∈ K))

end FatTree.Open.K12.Trial
