import experiments.fattree.runs.trial.Export
import experiments.fattree.runs.trial.Path
import experiments.fattree.spec.Spec

/-!
# Facts about the network, checked by computation

`netCheck N org cdst` gathers the facts about the configuration that the CB-graph proof uses;
`org` is the index of `edge0_0` and `cdst` its connected route for the destination.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model

/-- The AS of router `i`: the local AS of its first BGP session. -/
def myAs (N : Network) (i : Nat) : Nat :=
  ((N.routers[i]?.bind (·.bgpLinks[0]?)).map (·.session.localAs)).getD 0

/-- The distance of router `i` to `edge0_0`. -/
def dR (N : Network) (i : Nat) : Nat := dAs (myAs N i)

/-- The name of the common policy that a trivial export policy calls. -/
def trivialCall : List Statement → Option String
  | [.ifThen (.call cname) ts fs] =>
    match ts.toList, fs.toList with
    | [.static .exitAccept], [.static .exitReject] => some cname
    | _, _ => none
  | _ => none

def isReturnTrue : List Statement → Bool
  | [.static .returnTrue] => true
  | _ => false

def trivialExportB (c : Configuration) (s : Bgp.Session) : Bool :=
  match c.routingPolicies.find? s.localEnd.af.exportPolicy with
  | some pol =>
    match trivialCall pol.statements.toList with
    | some cname =>
      match c.routingPolicies.find? cname with
      | some cp => isReturnTrue cp.statements.toList
      | none => false
    | none => false
  | none => false

theorem trivialExport_of {c : Configuration} {s : Bgp.Session} (h : trivialExportB c s = true) :
    TrivialExport c s := by
  unfold trivialExportB at h
  split at h
  · rename_i pol hpol
    split at h
    · rename_i cname hcall
      split at h
      · rename_i cp hcp
        refine ⟨pol, cname, cp.name, hpol, ?_, ?_⟩
        · unfold trivialCall at hcall
          split at hcall
          · rename_i cname' ts fs hst
            split at hcall
            · rename_i hts hfs
              cases hcall
              apply Array.toList_inj.mp
              rw [hst]
              simp only [List.cons.injEq, Statement.ifThen.injEq, true_and, and_true]
              exact ⟨Array.toList_inj.mp (by simpa using hts),
                Array.toList_inj.mp (by simpa using hfs)⟩
            · cases hcall
          · cases hcall
        · rw [hcp]
          unfold isReturnTrue at h
          split at h
          · rename_i hst
            have : cp.statements = #[.static .returnTrue] := Array.toList_inj.mp (by simpa using hst)
            cases cp; simp_all
          · cases h
      · cases h
    · cases h
  · cases h

/-- What a router may originate by redistribution: routes with BGP attributes, not generated,
and for the destination only at `org`, with an empty AS path, no communities, MED 0, as its own
route. -/
def redOkB (org i : Nat) (y : Route) : Bool :=
  y.bgp.isSome && !y.generated &&
    (y.network != dst || (i == org && (y.bgp.map (·.asPath)) == some #[] &&
      (y.bgp.map (·.communities)) == some {} && y.metric == 0 &&
      (y.bgp.map (·.receivedFrom)) == some .self))

/-- The checks on one BGP session of router `i`, received from `l.sender`. -/
def linkB (N : Network) (i : Nat) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | none => false
  | some k =>
    l.sender != i && l.session.isEbgp && l.session.localEnd.af.importPolicy.isNone &&
    l.session.localAs == myAs N i && l.session.remoteAs == myAs N l.sender &&
    decide (dR N i ≤ dR N l.sender + 1) &&
    trivialExportB k.config l.session.reverse && k.bgp.isSome &&
    k.config.exportBgpFromBgpRib &&
    l.session.remoteEnd.af.capabilities.allowRemoteAsOut == .always &&
    !l.session.remoteEnd.af.capabilities.sendCommunity &&
    !l.session.remoteEnd.af.capabilities.sendExtendedCommunity &&
    l.session.remoteEnd.peer.generatedRoutes.isEmpty

/-- The checks on router `i`. -/
def routerB (N : Network) (org : Nat) (cdst : Route) (i : Nat) (r : Router) : Bool :=
  r.index == i && fwdRouterB r && r.config.exportBgpFromBgpRib && r.announcements.isEmpty &&
  r.externalPeers.isEmpty && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  r.ospf.isNone && r.isis.isNone && !r.config.generateBgpAggregatesFromMainRib &&
  (match r.bgp with
    | none => false
    | some p =>
      p.aggregates.isEmpty && !p.multipathEbgp && !p.multipathIbgp &&
      (bgpOrigination r.config p).all fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => r.base.all fun x =>
            match Bgp.redistribute r.config p pol mech x with
            | .ok (some y) => redOkB org i y
            | _ => true
        | none => true) &&
  r.base.all (fun x => x.network != dst || x.nonRouting || i == org) &&
  r.bgpLinks.all (fun l => linkB N i l &&
    Bgp.adminCost l.session.localEnd.process .bgp ==
      ((r.bgpLinks[0]?.map fun l0 => Bgp.adminCost l0.session.localEnd.process .bgp).getD 0) &&
    r.base.any (fun x => !x.nonRouting && x.network == Prefix.make l.session.remoteIp x.network.len) &&
    r.bgpLinks.all fun l' => l'.session.remoteIp != l.session.remoteIp || l'.sender == l.sender)

/-- The checks on `edge0_0`, at index `org`. -/
def originB (N : Network) (org : Nat) (cdst : Route) : Bool :=
  match N.routers[org]? with
  | none => false
  | some r =>
    myAs N org == originAs && r.base.contains cdst && cdst.network == dst && !cdst.nonRouting &&
    !cdst.isBgpRoute &&
    r.base.all (fun x => x.network != dst || x.nonRouting || Rib.mainPreference x == Rib.mainPreference cdst) &&
    match r.bgp with
    | none => false
    | some p =>
      match p.redistributionPolicy.bind r.config.routingPolicies.find? with
      | none => false
      | some pol =>
        match Bgp.redistribute r.config p pol .redistribute cdst with
        | .ok (some y) => y.network == dst
        | _ => false

/-- All the checks. -/
def netCheck (N : Network) (org : Nat) (cdst : Route) : Bool :=
  N.stepCheck && originB N org cdst &&
    (List.range N.size).all fun i => match N.routers[i]? with
      | some r => routerB N org cdst i r
      | none => false

end FatTree.Trial
