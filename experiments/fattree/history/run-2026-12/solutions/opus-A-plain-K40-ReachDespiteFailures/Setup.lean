import experiments.fattree.runs.trial.Cands

/-! The parameters of the proof and the facts about the network it needs, as checkable
properties. -/

set_option linter.unusedSimpArgs false

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-- The BGP process of a router (default if none). -/
def procOf (r : Router) : BgpProcess := r.bgp.getD default

/-- The AS of a router: the local AS of its first session. -/
def rAsR (r : Router) : Nat := ((r.bgpLinks[0]?).map (·.session.localAs)).getD 0

/-- The AS of router number `n`. -/
def rAsN (N : Network) (n : Nat) : Nat := ((N.routers[n]?).map rAsR).getD 0

structure Params where
  N : Network
  e00 : Fin N.size
  dst : Prefix
  x0 : Route
  y0 : Route
  pol0 : RoutingPolicy
  dist : Nat → Nat

variable (P : Params)

/-- The distance of router `i`. -/
def Params.D (i : Nat) : Nat := P.dist (rAsN P.N i)

/-- The facts about one session of router `i`. -/
structure LinkOK (i : Fin P.N.size) (l : BgpLink) : Prop where
  lt : l.sender < P.N.size
  ne : l.sender ≠ i.val
  plain : PlainSession (P.N.routers[l.sender]!).config l.session.reverse
  noAddPath : l.session.reverse.additionalPaths = false
  adv : l.session.reverse.advertiseInactive = true
  noGen : l.session.reverse.localEnd.peer.generatedRoutes.isEmpty = true
  ebgp : l.session.isEbgp = true
  noImp : l.session.localEnd.af.importPolicy = none
  localAs : l.session.localAs = rAsN P.N i.val
  remoteAs : l.session.remoteAs = rAsN P.N l.sender
  asNe : rAsN P.N i.val ≠ rAsN P.N l.sender
  tri : P.D i.val ≤ P.D l.sender + 1
  admin : 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)
  resolv : ∃ b ∈ P.N.routers[i.val].base, b.admin = 0 ∧ b.nonRouting = false ∧
    b.network = Prefix.make l.session.remoteIp b.network.len
  uniq : ∀ l' ∈ P.N.routers[i.val].bgpLinks, l'.session.remoteIp = l.session.remoteIp →
    l'.sender = l.sender

/-- The facts about router `i`. -/
structure RouterOK (i : Fin P.N.size) : Prop where
  index : P.N.routers[i.val].index = i.val
  bgpSome : P.N.routers[i.val].bgp.isSome = true
  mpE : (procOf P.N.routers[i.val]).multipathEbgp = false
  mpI : (procOf P.N.routers[i.val]).multipathIbgp = false
  noAgg : (procOf P.N.routers[i.val]).aggregates.isEmpty = true
  noNet : (procOf P.N.routers[i.val]).independentNetworkPolicy = none
  noOspf : P.N.routers[i.val].ospf.isNone = true
  noIsis : P.N.routers[i.val].isis.isNone = true
  noCond : P.N.routers[i.val].conditionalStatics.isEmpty = true
  noGen : P.N.routers[i.val].vrf.generatedRoutes.isEmpty = true
  noAnn : P.N.routers[i.val].announcements.isEmpty = true
  noExt : P.N.routers[i.val].externalPeers.isEmpty = true
  ribExport : P.N.routers[i.val].config.exportBgpFromBgpRib = true
  keepsAdmin : P.N.routers[i.val].config.keepsAdmin = true
  baseFwd : ∀ b ∈ P.N.routers[i.val].base, b.nonForwarding = false
  baseDst : ∀ b ∈ P.N.routers[i.val].base, b.network = P.dst → i = P.e00 ∧ b = P.x0
  links : ∀ l ∈ P.N.routers[i.val].bgpLinks, LinkOK P i l
  distPos : i ≠ P.e00 → 1 ≤ P.D i.val

/-- All the facts. -/
structure Hyps : Prop where
  routers : ∀ i, RouterOK P i
  stepCheck : P.N.stepCheck = true
  dist0 : ∀ a, P.dist a = 0 → a = rAsN P.N P.e00.val
  distE : P.D P.e00.val = 0
  pol0 : (procOf P.N.routers[P.e00.val]).redistributionPolicy.bind
    P.N.routers[P.e00.val].config.routingPolicies.find? = some P.pol0
  redist : Bgp.redistribute P.N.routers[P.e00.val].config (procOf P.N.routers[P.e00.val]) P.pol0
    .redistribute P.x0 = .ok (some P.y0)
  x0base : P.x0 ∈ P.N.routers[P.e00.val].base
  x0dst : P.x0.network = P.dst
  x0admin : P.x0.admin = 0
  x0nr : P.x0.nonRouting = false
  y0dst : P.y0.network = P.dst
  y0gen : P.y0.generated = false
  y0bgp : P.y0.bgp.map (·.communities) = some {}
  y0path : P.y0.bgp.map (·.asPath) = some #[]

end FatTreeProof
