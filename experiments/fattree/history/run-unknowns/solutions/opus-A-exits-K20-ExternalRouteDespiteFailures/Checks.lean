import experiments.fattree.runs.trial.Transfer
import experiments.fattree.runs.trial.StepOk2

/-!
# Checks on a network, by evaluation

What the proof needs to know about a concrete network, as boolean checks: the policies of
every session, run through the model of route maps (`runPol`, `linkRun`) on the communities
routes for `p` carry at each tier (`bitsFor`), and the shape of every router (only BGP, no
aggregates or announcements, connected routes for its peers' addresses, ...).
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model FatTree

/-- The 36 tenant sets: one or two of the tenants 1 to 8. -/
def tenantSets : List (List Nat) :=
  (List.range 8).flatMap fun a =>
    [a + 1] :: ((List.range 8).filter (a < ·)).map fun b => [a + 1, b + 1]

def tierOf (N : Network) (i : Fin N.size) : Nat := (tier (hostOf N i)).getD 3

/-- The communities of `kSet` that a route for `p` carries at tier `t`. -/
def bitsFor (t : Nat) (S : List Nat) : List Community :=
  S.map tenantTag ++ [externalTag] ++ (if t = 2 then [] else [downTag])

def sameBits (a b : List Community) : Bool := kSet.all fun c => a.contains c == b.contains c

/-- A policy, by name, run through the model: whether it accepts, and the communities after. -/
def runPol (c : Configuration) (name : Option String) (bits : List Community) :
    Option (Bool × List Community) := do
  let n ← name
  let pol ← c.routingPolicies.find? n
  let (r, e) ← mCall ⟨c, bits, false⟩ policyFuel pol
  return (r.value, applyBits e bits)

/-- Session conditions for the export side `s`. -/
def sessionOkB (s : Bgp.Session) : Bool :=
  s.isEbgp && s.localEnd.af.capabilities.sendCommunity &&
    s.localEnd.af.capabilities.allowRemoteAsOut == .always && !s.additionalPaths &&
    s.localEnd.peer.generatedRoutes.isEmpty

/-- Export over link `l` of `v`, then import: `none` if the model cannot tell, `some none` if
rejected, `some (some bits)` if accepted with communities `bits`. -/
def linkRun (N : Network) (v : Fin N.size) (l : BgpLink) (bits : List Community) :
    Option (Option (List Community)) := do
  let k ← N.routers[l.sender]?
  let s := l.session.reverse
  if !sessionOkB s then none
  let (acc, b1) ← runPol k.config (some s.localEnd.af.exportPolicy) bits
  if !acc then return none
  let (acc2, b2) ← runPol N.routers[v].config l.session.localEnd.af.importPolicy b1
  if !acc2 then return none
  return some b2

def senderFin (N : Network) (l : BgpLink) : Option (Fin N.size) :=
  if h : l.sender < N.size then some ⟨l.sender, h⟩ else none

/-- Safety of link `l` of `v`: a route for `p` from the sender's tier is rejected, or arrives
with the communities of `v`'s tier, down the tree. -/
def linkSafeB (N : Network) (S : List Nat) (v : Fin N.size) (l : BgpLink) : Bool :=
  match senderFin N l with
  | none => false
  | some u =>
    match linkRun N v l (bitsFor (tierOf N u) S) with
    | none => false
    | some none => true
    | some (some b) => sameBits b (bitsFor (tierOf N v) S) &&
      ((tierOf N u == 2 && tierOf N v == 1 && 4200100000 ≤ l.session.remoteAs &&
          4200000000 ≤ l.session.localAs && l.session.localAs < 4200100000) ||
       (tierOf N u == 1 && tierOf N v == 0 && 4200000000 ≤ l.session.localAs &&
          l.session.localAs < 4200100000 && l.session.localAs != l.session.remoteAs))

/-- What the WAN announces to core `c`, imported. -/
def wanRun (c : Router) (S : List Nat) : Bool :=
  c.externalPeers.all fun (_, s) =>
    match runPol c.config s.localEnd.af.importPolicy (S.map tenantTag) with
    | some (acc, b) => !acc || sameBits b (bitsFor 2 S)
    | none => false

/-- The shape of a router. -/
def shapeB (N : Network) (i : Fin N.size) : Bool :=
  let r := N.routers[i]
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath && p.aggregates.isEmpty
    | none => false) &&
  r.announcements.isEmpty && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  r.ospf.isNone && r.isis.isNone && r.addPathSessions.isEmpty &&
  Policy.useOutputAttributesFor r.config == false &&
  r.index == i.val &&
  (tierOf N i == 2 || r.externalPeers.isEmpty) &&
  r.base.all (fun b => fabricBlocks.any (·.containsPrefix b.network)) &&
  r.config.routeFilterLists.all (fun (_, l) => l.lines.all fun line =>
    line.action != .permit || fabricBlocks.any fun q =>
      line.ipWildcard == IpWildcard.ofPrefix q && q.len.val ≤ line.lengthRange.lo)

def safeB (N : Network) : Bool :=
  tenantSets.all fun S => (List.finRange N.size).all fun v =>
    shapeB N v && N.routers[v].bgpLinks.all (linkSafeB N S v) &&
    (tierOf N v != 2 || wanRun N.routers[v] S)

/-- The addresses router `r` needs to resolve: its BGP neighbors' and its external peers'. -/
def needIps (r : Router) : List Ip :=
  r.bgpLinks.toList.map (·.session.remoteIp) ++ r.externalPeers.toList.map (·.1)

/-- Router `r` has a connected route for `ip` that nothing beats. -/
def connB (r : Router) (ip : Ip) : Bool :=
  r.base.any fun b => b.admin == 0 && b.metric == 0 && !b.nonRouting && !b.nonForwarding &&
    b.network == Prefix.make ip b.network.len

def liveB (N : Network) : Bool :=
  (List.finRange N.size).all fun v =>
    (needIps N.routers[v]).all (connB N.routers[v]) &&
    N.routers[v].externalPeers.all (fun (_, s) => 4200000000 ≤ s.localAs && s.isEbgp)

end FatTreeProof
