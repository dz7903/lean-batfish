import experiments.fattree.runs.trial.Defs

/-!
# Checks computed on the network
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model

/-- The index of `edge0_0`, the origin of the destination. -/
def origin : Nat := 108

section
variable (M : Network) (T : Array (Array Route))

/-- Indices and link senders are in range. -/
def indexB : Bool :=
  (List.range M.size).all fun i => (M.routers.getD i default).index == i &&
    (M.routers.getD i default).bgpLinks.all fun l => l.sender < M.size

/-- The block checks of every router, with no menu. -/
def blockB : Bool := M.routers.all fun r => M.blockRouterCheck blk (U T) (fun _ _ => #[]) r

/-- A list of tiers climbs and then descends. -/
def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin M.size) (u : Route) : Bool :=
  match FatTree.pathTiers M i u with
  | some l => upThenDownB l
  | none => false

/-- Every route of the block a router may hold is valley-free. -/
def valleyB : Bool := (List.finRange M.size).all fun i => (U T i).all fun u => !blk u.network || vfB M i u

def isReturnFalse (ts : Array Statement) : Bool :=
  match ts.toList with
  | [.traceable inner] =>
    match inner.toList with
    | [.static t] => t == .returnFalse
    | _ => false
  | _ => false

/-- The import policy of a session with a peer outside the network starts by rejecting the
destination. -/
def wanSessionB (c : Configuration) (s : Bgp.Session) : Bool :=
  match s.localEnd.af.importPolicy.bind c.routingPolicies.find? with
  | some pol =>
    match pol.statements.toList with
    | .ifThen (.matchPrefixSet (.named name)) ts _ :: _ =>
      isReturnFalse ts && match c.routeFilterLists.find? name with
        | some l => l.permits FatTree.dst
        | none => false
    | _ => false
  | none => false

def wanB : Bool := M.routers.all fun r => r.externalPeers.all fun (_, s) => wanSessionB r.config s

/-- Facts about the processes: no multipath, BGP RIBs exported from the BGP RIB, no
announcements, no aggregates. -/
def procB : Bool := M.routers.all fun r =>
  r.config.exportBgpFromBgpRib && r.announcements.isEmpty && r.addPathSessions.isEmpty &&
    match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath && p.aggregates.isEmpty
    | none => false

/-- The next hop of `z` resolves to a connected route of `r`, whatever else the main RIB has. -/
def resolvesB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => r.base.any fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting &&
      !c.nonForwarding && c.network == Prefix.make nh c.network.len
  | _ => true

/-- Every route `k` may select in the block, other than a connected route, is sent to `r` over
link `l`, and `r` takes it. -/
def liveLinkB (r : Router) (l : BgpLink) : Bool :=
  match M.routers[l.sender]? with
  | some k => !l.session.reverse.additionalPaths && k.bgp.isSome &&
    (U T l.sender).all fun b => !blk b.network || b.protocol == .connected ||
      match Bgp.exportRoute k.config l.session.reverse b with
      | .ok (some e) =>
        match Bgp.importRoute r.config l.session e with
        | .ok (some z) => resolvesB r z
        | _ => false
      | _ => false
  | none => false

/-- The distance of each router from the origin along live links. -/
def rankStep (R : Array Nat) : Array Nat :=
  M.routers.map fun r =>
    if r.index == origin then 0 else
    r.bgpLinks.foldl (init := R.getD r.index 1000) fun m l =>
      if liveLinkB M T r l then min m (R.getD l.sender 1000 + 1) else m

def rankTab : Array Nat := (rankStep M T ∘ rankStep M T ∘ rankStep M T ∘ rankStep M T ∘ rankStep M T ∘ rankStep M T)
  (M.routers.map fun _ => 1000)

def rank (R : Array Nat) (i : Nat) : Nat := R.getD i 1000

/-- Every router other than the origin has a live link from a router of lower rank. -/
def predB (R : Array Nat) : Bool := M.routers.all fun r =>
  r.index == origin || r.bgpLinks.any fun l => liveLinkB M T r l && rank R l.sender < rank R r.index

/-- Routers other than the origin: no connected route in the block, and every route they may
hold in the block is a BGP route that is not redistributed. -/
def learnersB : Bool := M.routers.all fun r =>
  r.index == origin || (r.base.all fun c => !blk c.network) &&
    (U T r.index).all fun u => !blk u.network || (!u.nonRouting && u.protocol == .bgp)

/-- The origin: it has a connected route for the destination that its redistribution turns into
a BGP route, and every route it may hold in the block other than connected ones is its own. -/
def originB : Bool :=
  match M.routers[origin]? with
  | some r => match r.bgp with
    | some p =>
      (r.base.any fun c => blk c.network && c.admin == 0 && c.metric == 0 && !c.nonRouting &&
        match p.redistributionPolicy.bind r.config.routingPolicies.find? with
        | some pol => match Bgp.redistribute r.config p pol .redistribute c with
          | .ok (some _) => true
          | _ => false
        | none => false) &&
      (U T origin).all fun u => !blk u.network || u.protocol == .connected ||
        (u.bgp.map (·.receivedFrom)) == some .self
    | none => false
  | none => false

def allB (R : Array Nat) : Bool := indexB M && procB M && wanB M && originB M T && predB M T R && learnersB M T && valleyB M T && blockB M T

end

def Rtab : Array Nat := rankTab FatTree.Open.K12.network Utab

/-- All the checks, for the fat tree. -/
theorem allB_true : allB FatTree.Open.K12.network Utab Rtab = true := by native_decide

theorem stepCheck_true : FatTree.Open.K12.network.stepCheck = true := by native_decide

section
variable {M : Network} {T : Array (Array Route)} {R : Array Nat} (h : allB M T R = true)
include h

theorem indexB_of : indexB M = true := by
  simp only [allB, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1
theorem procB_of : procB M = true := by
  simp only [allB, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.2
theorem wanB_of : wanB M = true := by
  simp only [allB, Bool.and_eq_true] at h; exact h.1.1.1.1.1.2
theorem originB_of : originB M T = true := by
  simp only [allB, Bool.and_eq_true] at h; exact h.1.1.1.1.2
theorem predB_of : predB M T R = true := by
  simp only [allB, Bool.and_eq_true] at h; exact h.1.1.1.2
theorem learnersB_of : learnersB M T = true := by
  simp only [allB, Bool.and_eq_true] at h; exact h.1.1.2
theorem valleyB_of : valleyB M T = true := by
  simp only [allB, Bool.and_eq_true] at h; exact h.1.2
theorem blockB_of : blockB M T = true := by
  simp only [allB, Bool.and_eq_true] at h; exact h.2

end

end FatTree.Trial
