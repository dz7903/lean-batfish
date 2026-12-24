import experiments.fattree.runs.trial.Universe

/-! Checks on the network, computed. -/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

def idxOk : Bool := (List.range network.size).all fun i =>
  (network.routers[i]?.map (·.index)) == some i

def noSelf : Bool := (List.range network.size).all fun i =>
  ((network.routers[i]?.map fun r => r.bgpLinks.all fun l => l.sender != i)).getD false

def connOk : Bool := (List.range network.size).all fun i =>
  ((network.routers[i]?.map fun r => (nhIps i).all fun ip => r.base.any fun c =>
    decide (c.network = Prefix.make ip ⟨31, by decide⟩) && !c.nonRouting)).getD false &&
  (UC i).all fun y => !blockC y.network || !y.nonForwarding

def dstOk (v : Nat) : Bool :=
  match network.routers[v]? with
  | some r => (match r.bgp with | some p => !(Bgp.ribSettings p).multipath | none => false) &&
    r.base.all (outsideB blockD ·.network) &&
    (UD v).all fun y => !blockD y.network || (y.protocol != .connected &&
      (!y.nonRouting || y.bgp.map (·.receivedFrom) == some .self))
  | none => false

def allDstOk : Bool := (List.range network.size).all fun v => v == origin || dstOk v

def srcOk (u : Nat) : Bool :=
  match network.routers[u]? with
  | some k => k.bgp.isSome && k.config.exportBgpFromBgpRib
  | none => false

def allSrcOk : Bool := (List.range network.size).all srcOk

def noAddPath : Bool := network.routers.all fun r => r.bgpLinks.all fun l =>
  !l.session.reverse.additionalPaths

def originOk : Bool :=
  match network.routers[origin]? with
  | some r => match r.bgp with
    | some p => r.announcements.isEmpty && p.aggregates.isEmpty &&
      r.base.any (fun c => blockD c.network && !c.nonRouting) &&
      (UD origin).all fun y => !blockD y.network ||
        ((y.nonRouting || (bgpOrigination r.config p).any fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => (optRoute (Bgp.redistribute r.config p pol mech y)).isSome
          | none => false) &&
         (y.protocol == .connected || y.bgp.map (·.receivedFrom) == some .self))
    | none => false
  | none => false

/-- Valley-free lists of tiers, decided. -/
def upThenDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

def vfB (i : Fin network.size) (r : Route) : Bool :=
  match FatTree.pathTiers network i r with
  | some l => upThenDownB l
  | none => false

def vfOk : Bool := (List.finRange network.size).all fun i =>
  (UD i.val).all fun r => !blockD r.network || vfB i r

def targetsOk : Bool := (List.finRange network.size).all fun i =>
  !isEdgeB i || decide ((i, Idx.sel) ∈ targets)

def chainsAll : Bool := targets.all fun f => chainsOk roots edges 1 f.1 f.2 (cert f)

end FatTree.Irregular.K4.Trial
