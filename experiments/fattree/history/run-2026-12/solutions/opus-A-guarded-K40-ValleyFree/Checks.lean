import experiments.fattree.spec.Properties.ValleyFree
import LeanBatfishLib

/-! The checks, computed on a network `N` and the routes `U` its routers may hold for the
destination. -/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model

def blk : Prefix → Bool := fun p => p == FatTree.dst

section
variable (N : Network) (U : Nat → Array Route)

def indexOkB : Bool :=
  (List.range N.size).all fun i => (N.routers[i]?.map (·.index)) == some i

def blockOkB : Bool := N.routers.all (N.blockRouterCheck blk U (fun _ _ => #[]))

/-- A route for the destination that a BGP RIB may select: not a route of distance below 20
(such as a connected route). -/
def sel (u : Route) : Bool := blk u.network && (u.nonRouting || 20 ≤ u.admin)

def selfB (r : Router) (u : Route) : Bool :=
  r.config.exportBgpFromBgpRib && (u.bgp.map (·.receivedFrom)) == some .self

/-- Each best path for the destination is one the router sends: case A, all are its own;
case B, they are the only routes of the main RIB for it, all equally preferred. -/
def actOkB (i : Nat) : Bool :=
  match N.routers[i]? with
  | none => false
  | some r => match r.bgp with
    | none => false
    | some p => (U i).all (fun u => !sel u || selfB r u) ||
       (r.base.all (outsideB blk ·.network) && !(Bgp.ribSettings p).multipath &&
        (U i).all (fun u => !sel u || (!u.nonRouting && u.admin == 20 && u.metric == 0)))

/-- What `bgpCandidates_admin` needs, with distance 20. -/
def adminOkB (r : Router) : Bool :=
  match r.bgp with
  | none => false
  | some p => r.config.keepsAdmin && r.announcements.isEmpty && p.aggregates.isEmpty &&
    r.externalPeers.all (fun e => 20 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) &&
    r.bgpLinks.all (fun l => 20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))

def actAllB : Bool := (List.range N.size).all (actOkB N U) && N.routers.all adminOkB

/-- A next hop resolves through a connected route of the router. -/
def resolvesB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => r.base.any fun b => !b.nonRouting && !b.nonForwarding && b.admin == 0 &&
      b.metric == 0 && (List.finRange 33).any fun len => b.network == Prefix.make nh len
  | _ => true

/-- Router `r` learns from link `l` every route for the destination its sender may select. -/
def childOkB (r : Router) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | none => false
  | some k =>
    r.bgp.isSome && k.bgp.isSome && !l.session.reverse.additionalPaths &&
    (U l.sender).all fun u => !sel u ||
      match Bgp.exportRoute k.config l.session.reverse u with
      | .ok (some e) => match Bgp.importRoute r.config l.session e with
          | .ok (some z) => resolvesB r z
          | _ => false
      | _ => false

/-- The root originates the destination from a connected route. -/
def rootOkB (r : Router) : Bool :=
  match r.bgp with
  | none => false
  | some p => (bgpOrigination r.config p).any fun (name, mech) =>
    match name.bind r.config.routingPolicies.find? with
    | none => false
    | some pol => r.base.any fun b => !b.nonRouting && b.admin == 0 && b.metric == 0 &&
        match Bgp.redistribute r.config p pol mech b with
        | .ok (some z) => z.network == FatTree.dst
        | _ => false

/-- Levels and parent links: `tab[i] = some (level, index of the link to the parent)`. -/
def levelsStep (tab : Array (Option (Nat × Nat))) : Array (Option (Nat × Nat)) :=
  (Array.range N.size).map fun i =>
    match tab.getD i none with
    | some e => some e
    | none =>
      let r := N.routers[i]!
      let found := (List.range r.bgpLinks.size).find? fun j =>
        let l := r.bgpLinks[j]!
        (tab.getD l.sender none).isSome && childOkB N U r l
      found.bind fun j => (tab.getD (r.bgpLinks[j]!).sender none).map fun (lv, _) => (lv + 1, j)

def levels (root : Nat) : Nat → Array (Option (Nat × Nat))
  | 0 => (Array.range N.size).map fun i => if i == root then some (0, 0) else none
  | f + 1 => levelsStep N U (levels root f)

def lvOf (tab : Array (Option (Nat × Nat))) (i : Nat) : Nat := ((tab.getD i none).map (·.1)).getD 0

def liveOkB (root : Nat) (tab : Array (Option (Nat × Nat))) : Bool :=
  (match N.routers[root]? with | some r => rootOkB r | none => false) &&
  (List.range N.size).all fun i => i == root ||
    match tab.getD i none, N.routers[i]? with
    | some (lv, j), some r => match r.bgpLinks[j]? with
      | some l => l.sender < N.size && lvOf tab l.sender < lv && childOkB N U r l
      | none => false
    | _, _ => false

/-! Valley-freeness, with the tiers of the ASes looked up in a table. -/

def tierTable : Std.HashMap Nat Nat :=
  (List.finRange N.size).foldl (init := {}) fun m i =>
    match asOf N i, tier (hostOf N i) with
    | some a, some t => m.insert a t
    | _, _ => m

def tableOkB (tbl : Std.HashMap Nat Nat) : Bool :=
  tbl.toList.all fun (a, v) => tierOfAs N a == some v

def segTier (tbl : Std.HashMap Nat Nat) (s : AsSet) : Option Nat :=
  match s.asns.toList, s.confederation with
  | [a], false => tbl[a]?
  | _, _ => none

def ptB (tbl : Std.HashMap Nat Nat) (ap : AsPath) (t : Option Nat) : Option (List Nat) := do
  let ts ← ap.toList.reverse.mapM (segTier tbl)
  let t ← t
  pure (ts ++ [t])

def utdB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfOkB (tbl : Std.HashMap Nat Nat) : Bool :=
  (List.finRange N.size).all fun i =>
    let t := tier (hostOf N i)
    (U i).all fun u => !blk u.network ||
      match ptB tbl u.asPath t with
      | some l => utdB l
      | none => false

end

end FatTree.Sol
