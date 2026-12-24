import experiments.fattree.runs.trial.Defs

/-!
# The checks computed on the network, in one evaluation

Stated for any network `N`; `allChecks_ok` evaluates them on the fat tree.
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model FatTree

def chkIdx (N : Network) : Bool := (List.range N.size).all fun i => (N.routers[i]!).index == i

def chkBgp (N : Network) : Bool := N.routers.all fun r => match r.bgp with
  | some p => !(Bgp.ribSettings p).multipath && r.config.exportBgpFromBgpRib
  | none => false

def chkNoSelf (N : Network) : Bool := (List.range N.size).all fun i =>
  (N.routers[i]!).bgpLinks.all (·.sender != i)

def chkNonE00 (N : Network) : Bool := (List.range N.size).all fun i => i == e00 ||
  ((N.routers[i]!).base.all (outsideB blk ·.network) &&
    (U i).all (fun x => !blk x.network || !x.nonRouting) && !(U i).contains Cdef)

def origOK (N : Network) : Bool :=
  let r := N.routers[e00]!
  match r.bgp with
  | some p => (bgpOrigination r.config p).any fun nm =>
    match nm.1.bind r.config.routingPolicies.find? with
    | some pol => match Bgp.redistribute r.config p pol nm.2 Cdef with
      | .ok (some y) => y.network == dst
      | _ => false
    | none => false
  | none => false

def adminOK (N : Network) : Bool :=
  let r := N.routers[e00]!
  match r.bgp with
  | some p => r.config.keepsAdmin && r.announcements.isEmpty && p.aggregates.isEmpty &&
    r.externalPeers.all (fun e => decide (1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2))) &&
    r.bgpLinks.all (fun l => decide (1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))) &&
    Cdef.admin == 0
  | none => false

def chkE00 (N : Network) : Bool := decide (e00 < N.size) && (N.routers[e00]!).base.contains Cdef &&
  blk Cdef.network && !Cdef.nonRouting &&
  (U e00).all (fun x => !blk x.network ||
    (x.bgp.map (·.receivedFrom) == some .self && x.nonRouting) || x == Cdef) &&
  origOK N && adminOK N

def chkEdges (N : Network) : Bool := (List.range N.size).all fun i =>
  tier (N.routers[i]!).config.hostname != some 0 || edgeOK N i

def allChecksN (N : Network) : Bool :=
  N.stepCheck && N.routers.all (N.blockRouterCheck blk U menu) &&
  N.routers.all fwdRouterB && chkIdx N && chkBgp N && chkNoSelf N && chkNonE00 N && chkE00 N &&
  chkEdges N

theorem allChecks_ok : allChecksN network = true := by native_decide

end FatTree.Guarded.K20.Trial
