import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.ValleyFreeDespiteFailures
import LeanBatfishLib
import experiments.fattree.runs.trial.RouterLemmas
import experiments.fattree.runs.trial.UpDown

/-! Computed facts about the 20-pod `guarded` fat tree: the routes each router may hold for
the destination (`Uarr`), found by closing the base routes under redistribution and
export/import. -/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model

def block (p : Prefix) : Bool := p == FatTree.dst

def optRoute : EvalM (Option Route) → Array Route
  | .ok (some y) => #[y]
  | _ => #[]

def addNew (acc : Array Route) (ys : Array Route) : Array Route :=
  ys.foldl (fun a y => if a.contains y then a else a.push y) acc

def genAttr (k : Router) : Route → Option RoutingPolicy := fun g =>
  (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
    gr.attributePolicy.bind k.config.routingPolicies.find?

/-- What router `r` gets from routes `U` (indexed by router). -/
def grow (N : Network) (U : Array (Array Route)) (r : Router) : Array Route :=
  let own := U.getD r.index #[]
  let redist : Array Route := match r.bgp with
    | some p => (bgpOrigination r.config p).foldl (init := #[]) fun acc (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => own.foldl (init := acc) fun acc x =>
            if block x.network then acc ++ optRoute (Bgp.redistribute r.config p pol mech x) else acc
        | none => acc
    | none => #[]
  let recv : Array Route := r.bgpLinks.foldl (init := #[]) fun acc l =>
    match N.routers[l.sender]? with
    | some k =>
      let s := l.session.reverse
      (U.getD l.sender #[]).foldl (init := acc) fun acc x =>
        if !block x.network then acc else
        let imp (e : EvalM (Option Route)) : Array Route := match e with
          | .ok (some y) => optRoute (Bgp.importRoute r.config l.session y)
          | _ => #[]
        acc ++ imp (Bgp.exportRoute k.config s x) ++
          (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config s x (genAttr k)))
    | none => acc
  addNew own (redist ++ recv)

def initU (N : Network) : Array (Array Route) :=
  N.routers.map fun r => r.base.filter (block ·.network)


def growAll (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map (grow N U)

def iterU (N : Network) : Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | n + 1, U => iterU N n (growAll N U)

def Uarr : Array (Array Route) := iterU network 7 (initU network)
def U (i : Nat) : Array Route := Uarr.getD i #[]

end FatTree.Guarded.K20.Trial

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model

def menu : Nat → Ip → Array Route := fun _ _ => #[]

/-- The index of `edge0_0`. -/
def e0 : Nat := ((network.find? "edge0_0").map (·.val)).getD 0

/-- A router's BGP selection keeps distances: what `bgpCandidates_admin` needs, with `m = 20`. -/
def adminB (r : Router) : Bool :=
  r.config.keepsAdmin && r.announcements.isEmpty &&
  (match r.bgp with | some p => p.aggregates.isEmpty | none => true) &&
  r.externalPeers.all (fun e => decide (20 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2))) &&
  r.bgpLinks.all (fun l => decide (20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)))

/-- `edge0_0` redistributes one of its base routes into a route for the destination. -/
def originB (r : Router) : Bool :=
  match r.bgp with
  | some p => (bgpOrigination r.config p).any fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => r.base.any fun c0 => c0.admin == 0 && c0.metric == 0 && !c0.nonRouting &&
          (match Bgp.redistribute r.config p pol mech c0 with
            | .ok (some y) => y.network == FatTree.dst
            | _ => false)
      | none => false
  | none => false

/-- A route at `k` that may be best for the destination: a BGP route. -/
def bestLike (u : Route) : Bool := !(u.nonRouting == false && decide (u.admin < 20))

/-- Over link `l` of router `r`, every route of `U` for the destination that the sender may
select gets through, with a next hop that resolves. -/
def passB (r : Router) (l : BgpLink) : Bool :=
  match network.routers[l.sender]? with
  | some kr => r.bgp.isSome && kr.bgp.isSome && !l.session.reverse.additionalPaths &&
      l.session.reverse.advertiseInactive &&
      (U l.sender).all fun u => !block u.network || !bestLike u ||
        match Bgp.exportRoute kr.config l.session.reverse u with
        | .ok (some y) => match Bgp.importRoute r.config l.session y with
          | .ok (some z) => z.network == FatTree.dst && FatTree.Trial.resolvedB r.base z
          | _ => false
        | _ => false
  | none => false

def routerAt (N : Network) (i : Fin N.size) : Router := N.routers[i]

def stepB (a b : Fin network.size) : Bool :=
  a.val != b.val && (routerAt network b).bgpLinks.any fun l => l.sender == a.val && passB (routerAt network b) l

def links (p : List (Fin network.size)) : List (Fin network.size × Fin network.size) :=
  p.zip p.tail

def chainB (p : List (Fin network.size)) : Bool :=
  (links p).all fun (a, b) => stepB a b

def disjB (p q : List (Fin network.size)) : Bool :=
  (links p).all fun (a, b) => (links q).all fun (c, d) => !((a == c && b == d) || (a == d && b == c))

def node (h : String) : Option (Fin network.size) := network.find? h

/-- Ten paths from `edge0_0` to an edge router. -/
def pathsOf (e : Fin network.size) : List (List (Fin network.size)) :=
  let host := FatTree.hostOf network e
  let pod := ((host.drop 4).takeWhile (· != '_')).toString
  (List.range 10).filterMap fun i =>
    if pod == "0" then do
      let a ← node "edge0_0"; let b ← node s!"aggr0_{i}"
      pure [a, b, e]
    else do
      let a ← node "edge0_0"; let b ← node s!"aggr0_{i}"; let c ← node s!"core{10 * i}"
      let d ← node s!"aggr{pod}_{i}"
      pure [a, b, c, d, e]

def pairwiseB {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | a :: as => as.all (r a) && pairwiseB r as

def edgeB (i : Fin network.size) : Bool := FatTree.tier (FatTree.hostOf network i) == some 0

def pathsOkB (e : Fin network.size) : Bool :=
  let ps := pathsOf e
  ps.length == 10 && ps.all (fun p => p.head?.map (·.val) == some e0 &&
    p.getLast? == some e && chainB p) &&
  pairwiseB disjB ps

end FatTree.Guarded.K20.Trial

namespace FatTree.Guarded.K20.Trial

/-- Everything that depends on `U`, checked at once. -/
def allChecks : Bool :=
  network.routers.all (network.blockRouterCheck block U menu) &&
  (List.finRange network.size).all (fun i => (U i.val).all fun u => !block u.network || FatTree.Trial.vfB network i u) &&
  (List.finRange network.size).all (fun i => !edgeB i || i.val == e0 || pathsOkB i)

end FatTree.Guarded.K20.Trial
