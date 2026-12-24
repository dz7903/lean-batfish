import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Wan
import experiments.fattree.runs.trial.Filter
import experiments.fattree.runs.trial.Local

/-!
# The computed facts about the fat tree with 4 pods, policy `open`

* `U i`: the routes for the destination router `i` can ever hold, a closure under sending,
  importing and redistributing (`closure`);
* the checks, each proved by `native_decide`: the block of the destination is kept in `U`
  (`chkBlock`), the WAN sessions reject the destination (`chkWan`), every route of `U` is
  valley-free (`chkVF`), and each router gets a route from its parent (`chkLive`, `chkOrigin`).
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree.Trial

/-- The block of networks: the destination only. -/
def blk (p : Prefix) : Bool := p == dst

def optList (e : EvalM (Option Route)) : Array Route :=
  match e with | .ok (some y) => #[y] | _ => #[]

/-- The routes in the block router `r` may get when the routers hold the routes `U`. -/
def succs (N : Network) (U : Nat → Array Route) (r : Router) : Array Route :=
  let base := r.base.filter (blk ·.network)
  let orig := match r.bgp with
    | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => (U r.index).flatMap fun x => optList (Bgp.redistribute r.config p pol mech x)
        | none => #[]
    | none => #[]
  let recv := r.bgpLinks.flatMap fun l =>
    match N.routers[l.sender]? with
    | some k =>
      let s := l.session.reverse
      (U l.sender).flatMap fun x =>
        let viaRib := (optList (Bgp.exportRoute k.config s x)).flatMap fun y =>
          optList (Bgp.importRoute r.config l.session y)
        let viaMain := if x.isBgpRoute then #[] else
          (optList (Bgp.exportMainRibRoute k.config s x fun g =>
            (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
              gr.attributePolicy.bind k.config.routingPolicies.find?)).flatMap fun y =>
                optList (Bgp.importRoute r.config l.session y)
        viaRib ++ viaMain
    | none => #[]
  (base ++ orig ++ recv).filter (blk ·.network)

def closureStep (N : Network) (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map fun r => dedup ((U.getD r.index #[]) ++ succs N (fun i => U.getD i #[]) r)

def closure (N : Network) : Nat → Array (Array Route)
  | 0 => Array.replicate N.size #[]
  | n + 1 => closureStep N (closure N n)

def Utab : Array (Array Route) := closure network 12

/-- The routes for the destination router `i` may hold. -/
def U (i : Nat) : Array Route := Utab.getD i #[]

/-- No announcement from outside is in the block (after filtering). -/
def menu0 : Nat → Ip → Array Route := fun _ _ => #[]

/-! ## Safety -/

def chkBlock : Bool := network.routers.all (network.blockRouterCheck blk U menu0)

def chkIndex : Bool := (List.finRange network.size).all fun i => network.routers[i].index == i.val

def chkLinks : Bool := network.routers.all fun r =>
  r.ospfLinks.isEmpty && r.isisLinks.isEmpty && r.bgpLinks.all (·.sender < network.size) &&
    r.bgp.isSome

def chkWan : Bool := network.routers.all fun r => r.externalPeers.all fun e =>
  match importPolicyOf r.config e.2 with
  | some p => firstRejects r.config p dst
  | none => false

def chkAdmin : Bool := network.routers.all fun r =>
  r.config.keepsAdmin && r.announcements.isEmpty &&
  (match r.bgp with | some p => p.aggregates.isEmpty | none => false) &&
  r.externalPeers.all (fun e => decide (20 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2))) &&
  r.bgpLinks.all (fun l => decide (20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)))

/-! ## Valley-free routes -/

def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin network.size) (u : Route) : Bool :=
  match pathTiers network i u with
  | some l => upThenDownB l
  | none => false

def chkVF : Bool := (List.finRange network.size).all fun i =>
  (U i.val).all fun u => !blk u.network || vfB i u

/-! ## Liveness -/

def origin : Nat := 12

def parent (i : Nat) : Nat :=
  match i with
  | 0 => 12 | 1 => 12 | 2 => 8 | 3 => 10 | 4 => 8 | 5 => 10 | 6 => 8 | 7 => 10
  | 8 => 0 | 9 => 0 | 10 => 1 | 11 => 1 | 13 => 0 | 14 => 2 | 15 => 2 | 16 => 4
  | 17 => 4 | 18 => 6 | 19 => 6 | _ => 12

def depth (i : Nat) : Nat :=
  match i with
  | 12 => 0 | 0 => 1 | 1 => 1 | 8 => 2 | 9 => 2 | 10 => 2 | 11 => 2 | 13 => 2
  | 2 => 3 | 3 => 3 | 4 => 3 | 5 => 3 | 6 => 3 | 7 => 3 | _ => 4

def goodBase (b : Route) : Bool := b.admin == 0 && b.metric == 0 && !b.nonRouting && !b.nonForwarding

def resolvesB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => r.base.any fun b => goodBase b && b.network == Prefix.make nh b.network.len
  | _ => true

def passB (k r : Router) (l : BgpLink) (u : Route) : Bool :=
  match Bgp.exportRoute k.config l.session.reverse u with
  | .ok (some e) =>
    match Bgp.importRoute r.config l.session e with
    | .ok (some z) => resolvesB r z && blk z.network
    | _ => false
  | _ => false

def chkLive : Bool := (List.finRange network.size).all fun i => i.val == origin || (
  decide (depth (parent i) < depth i) && decide (parent i < network.size) &&
  (network.routers[i].bgpLinks.any fun l => l.sender == parent i) &&
  network.routers[i].bgpLinks.all fun l => l.sender != parent i ||
    (match network.routers[l.sender]? with
     | some k => (U l.sender).all fun u =>
         !blk u.network || (!u.nonRouting && decide (u.admin < 20)) || passB k network.routers[i] l u
     | none => false))

def chkOrigin : Bool :=
  match network.routers[origin]? with
  | some r => r.index == origin && r.base.any fun c0 => goodBase c0 && blk c0.network &&
    (match r.bgp with
     | some p => (bgpOrigination r.config p).any fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => (match Bgp.redistribute r.config p pol mech c0 with
          | .ok (some o) => blk o.network
          | _ => false)
        | none => false
     | none => false)
  | none => false

def chkAdv : Bool := network.routers.all fun r => r.bgpLinks.all fun l =>
  l.session.reverse.advertiseInactive && !l.session.reverse.additionalPaths

/-! ## The checks pass -/

theorem stepCheck_ok : network.stepCheck = true := by native_decide
theorem chkBlock_ok : chkBlock = true := by native_decide
theorem chkIndex_ok : chkIndex = true := by native_decide
theorem chkLinks_ok : chkLinks = true := by native_decide
theorem chkWan_ok : chkWan = true := by native_decide
theorem chkAdmin_ok : chkAdmin = true := by native_decide
theorem chkVF_ok : chkVF = true := by native_decide
theorem chkLive_ok : chkLive = true := by native_decide
theorem chkOrigin_ok : chkOrigin = true := by native_decide
theorem chkAdv_ok : chkAdv = true := by native_decide

end FatTree.Open.K4.Trial
