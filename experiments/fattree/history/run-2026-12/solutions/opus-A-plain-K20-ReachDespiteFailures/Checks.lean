import experiments.fattree.spec.plain.k20.Model
import experiments.fattree.spec.Properties.ReachDespiteFailures
import LeanBatfishLib

/-! Concrete facts about the 20-pod plain fat tree, decided by evaluation. -/

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model

/-- The AS of `edge0_0`. -/
def e00As : Nat := 4200000200

/-- The fat-tree distance from `edge0_0` of the router with AS `a`. -/
def dA (a : Nat) : Nat :=
  if a = 4200000200 then 0
  else if 4200000100 ≤ a ∧ a < 4200000110 then 1
  else if 4200000200 < a ∧ a < 4200000210 then 2
  else if 4200100000 ≤ a ∧ a < 4200100100 then 2
  else if 4200001000 ≤ a ∧ a < 4200020000 then (if a % 1000 < 200 then 3 else 4)
  else 0

/-- The distance of router `v`, by the local AS of its first session. -/
def D (N : Network) (v : Nat) : Nat :=
  match N.routers[v]? with
  | some r => ((r.bgpLinks[0]?).map fun l => dA l.session.localAs).getD 0
  | none => 0

def acceptCallB (st : Statement) (n : String) : Bool :=
  match st with
  | .ifThen (.call m) ts fs => m == n &&
      (match ts.toList, fs.toList with
        | [.static .exitAccept], [.static .exitReject] => true
        | _, _ => false)
  | _ => false

def commonName : String := "~BGP_COMMON_EXPORT_POLICY:default~"

def returnTrueB (p : RoutingPolicy) : Bool :=
  match p.statements.toList with
  | [.static .returnTrue] => true
  | _ => false

/-- The export policy of session `s` of router `k` accepts every route unchanged. -/
def exportIdB (k : Router) (s : Bgp.Session) : Bool :=
  (match k.config.routingPolicies.find? s.localEnd.af.exportPolicy with
    | some pol => match pol.statements.toList with
      | [st] => acceptCallB st commonName
      | _ => false
    | none => false) &&
  (match k.config.routingPolicies.find? commonName with
    | some p => returnTrueB p
    | none => false)

/-- Router `k` sends over `s` (seen from `k`). -/
def sendOkB (N : Network) (k : Router) (s : Bgp.Session) : Bool :=
  s.isEbgp && !s.additionalPaths && exportIdB k s &&
  s.localEnd.af.capabilities.allowRemoteAsOut == .always &&
  !s.localEnd.af.capabilities.sendCommunity && !s.localEnd.af.capabilities.sendExtendedCommunity &&
  s.localEnd.peer.generatedRoutes.isEmpty &&
  dA s.localAs == D N k.index

/-- What router `v` (index `i`) needs of its link `l`. -/
def linkOkB (N : Network) (i : Nat) (r : Router) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | none => false
  | some k =>
    k.index == l.sender && sendOkB N k l.session.reverse &&
    l.session.isEbgp && l.session.localEnd.af.importPolicy.isNone &&
    dA l.session.localAs == D N i && D N i ≤ D N l.sender + 1 &&
    (D N l.sender == 0) == (l.session.remoteAs == e00As) &&
    (l.session.localAs == e00As) == (D N i == 0) &&
    -- the connected route to the neighbor's address
    r.base.any (fun b => b.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ &&
      !b.nonRouting && !b.nonForwarding && b.admin == 0 && b.metric == 0) &&
    -- links are told apart by the neighbor's address
    r.bgpLinks.all (fun l' => l'.session.remoteIp != l.session.remoteIp || l'.sender == l.sender)

/-- Every segment is an ordinary AS, and each AS `a` has at least `dA a` segments after it. -/
def gB : List AsSet → Bool
  | [] => true
  | s :: L => !s.confederation && s.asns.all (fun a => dA a ≤ L.length) && gB L

def pathOkB (d : Nat) (p : AsPath) : Bool :=
  gB p.toList && decide (d ≤ p.size) && (p.size == 0 || p.any (·.asns.contains e00As))

/-- What every dst route a router selects satisfies, for a router at distance `d`. -/
def rinvB (d : Nat) (r : Route) : Bool :=
  r.bgp.isSome && !r.generated && r.communities == {} && pathOkB d r.asPath

/-- The routes router `i` originates for dst satisfy `rinvB`. -/
def origOkB (N : Network) (i : Nat) (r : Router) : Bool :=
  r.base.all (fun b => !b.generated && b.bgp.isNone) &&
  match r.bgp with
  | some p => (Model.bgpOrigination r.config p).all fun (name, mech) =>
      match name.bind r.config.routingPolicies.find? with
      | some pol => r.base.all fun b => b.network != FatTree.dst ||
          match Bgp.redistribute r.config p pol mech b with
          | .ok (some y) => rinvB (D N i) y && y.network == FatTree.dst && y.asPath.size == 0 &&
              (y.bgp.map (·.receivedFrom)) == some .self
          | _ => true
      | none => true
  | none => true

def routerOkB (N : Network) (i : Nat) (r : Router) : Bool :=
  r.index == i && r.announcements.isEmpty && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty && r.ospf.isNone && r.isis.isNone &&
  r.externalPeers.isEmpty && r.config.exportBgpFromBgpRib && !r.config.generateBgpAggregatesFromMainRib &&
  !r.bgpLinks.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.bgpLinks.all (linkOkB N i r) &&
  (r.base.all fun b => b.network != FatTree.dst || D N i == 0) && origOkB N i r &&
  ((D N i == 0) == (i == 300))

def okAt (N : Network) (i : Nat) : Bool :=
  match N.routers[i]? with
  | some r => routerOkB N i r
  | none => false

def allOkB (N : Network) : Bool := (List.range N.size).all (okAt N)

end FatTree.Plain.K20.Proof

namespace FatTree.Plain.K20.Proof
open LeanBatfish LeanBatfish.Model

set_option maxRecDepth 100000 in
theorem allOk : allOkB network = true := by native_decide


/-- `edge0_0` (router 300) originates dst from a route of its base. -/
def e00OkB (N : Network) : Bool :=
  match N.routers[300]? with
  | some r => r.base.any fun b => b.network == FatTree.dst && !b.nonRouting && b.admin == 0 &&
      b.metric == 0 &&
      match r.bgp with
      | some p => (Model.bgpOrigination r.config p).any fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => match Bgp.redistribute r.config p pol mech b with
            | .ok (some _) => true
            | _ => false
          | none => false
      | none => false
  | none => false

theorem e00Ok : e00OkB network = true := by native_decide

set_option maxRecDepth 100000 in
theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem all_range {n : Nat} {f : Nat → Bool} (h : (List.range n).all f = true) (i : Nat) (hi : i < n) :
    f i = true := by
  rw [List.all_eq_true] at h
  exact h i (List.mem_range.mpr hi)

theorem routerOk {N : Network} (h : allOkB N = true) (i : Fin N.size) :
    routerOkB N i.val N.routers[i] = true := by
  have h := all_range (n := N.size) (f := okAt N) h i.val i.isLt
  unfold okAt at h
  rw [Array.getElem?_eq_getElem i.isLt] at h
  exact h

end FatTree.Plain.K20.Proof
