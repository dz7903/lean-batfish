import experiments.fattree.runs.trial.Transfer

/-!
# The checks on the whole network
-/

namespace FatTree.Proof

open LeanBatfish LeanBatfish.Model

/-- The tenant sets of one or two of the 8 tenants. -/
def masks : List (List Nat) := (List.range 8).map (fun t => [t + 1]) ++
  ((List.range 8).flatMap fun a => (List.range 8).filterMap fun b =>
    if a < b then some [a + 1, b + 1] else none)

/-- A connected route of the router covers `ip`. -/
def coversIp (r : Router) (ip : Ip) : Bool :=
  r.base.any fun b => b.admin == 0 && b.metric == 0 && !b.nonRouting && !b.nonForwarding &&
    b.network == Prefix.make ip b.network.len

def procOk (r : Router) : Bool :=
  match r.bgp with
  | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
  | none => false

def linkOk (N : Network) (r : Router) (l : BgpLink) : Bool :=
  decide (l.sender < N.size) && linkFacts N.routers[l.sender]! r l.session &&
  !l.session.reverse.additionalPaths && l.session.reverse.localEnd.peer.generatedRoutes.isEmpty

def extOk (r : Router) (e : Ip × Bgp.Session) : Bool :=
  e.2.isEbgp && !asOk 2 e.2.localAs && coversIp r e.1

def routerOk (N : Network) (i : Nat) (r : Router) : Bool :=
  r.index == i && r.ospf.isNone && r.isis.isNone && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty && r.announcements.isEmpty && procOk r &&
  r.base.all (fun b => fabricBlocks.any (·.containsPrefix b.network)) &&
  !Policy.useOutputAttributesFor r.config && decide (tierOf r ≤ 2) &&
  r.bgpLinks.all (linkOk N r) &&
  (r.externalPeers.isEmpty || (tierOf r == 2 && r.externalPeers.all (extOk r)))

def invOk (N : Network) (S : List Nat) (r : Router) : Bool :=
  r.bgpLinks.all (fun l => linkCheck N.routers[l.sender]! r l.session S false) &&
  r.externalPeers.all (fun e => wanCheck r.config e.2 S false)

def coreOk (S : List Nat) (c : Router) : Bool :=
  tierOf c == 2 && !c.externalPeers.isEmpty && c.externalPeers.all fun e => wanCheck c.config e.2 S true

def hopOk (S : List Nat) (k i : Router) (l : BgpLink) : Bool :=
  linkCheck k i l.session S true && loopFree k l.session && coversIp i l.session.remoteIp

def aggrOk (N : Network) (S : List Nat) (a : Router) : Bool :=
  a.bgpLinks.any fun l => coreOk S N.routers[l.sender]! && hopOk S N.routers[l.sender]! a l

def edgeOk (N : Network) (S : List Nat) (e : Router) : Bool :=
  e.bgpLinks.any fun l => aggrOk N S N.routers[l.sender]! && hopOk S N.routers[l.sender]! e l

def netCheck (N : Network) : Bool :=
  (List.range N.size).all (fun i => routerOk N i N.routers[i]!) &&
  masks.all fun S => (List.range N.size).all fun i =>
    invOk N S N.routers[i]! && (tierOf N.routers[i]! != 0 || edgeOk N S N.routers[i]!)

end FatTree.Proof
