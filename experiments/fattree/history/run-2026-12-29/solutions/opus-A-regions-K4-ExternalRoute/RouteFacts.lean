import experiments.fattree.runs.trial.Safety

/-!
# The property from facts about single routes on single sessions

`of_routeFacts`: for a network passing the computed checks (`NetChecks`, `SafeChecks`), the
property holds as soon as `RouteFacts` hold. These only speak of one route crossing one session
(`Bgp.exportRoute` then `Bgp.importRoute`) or entering from the WAN (`Bgp.importRoute`), for a
predicate `Good` of routes for `p` at each router.
-/

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Company

structure RouteFacts (N : Network) (p : Prefix) (t : Nat) where
  Good : Fin N.size → Route → Prop
  Reach : Fin N.size → Prop
  rank : Fin N.size → Nat
  reach_branch : ∀ i, IsBranch N i → Reach i
  good_bgp : ∀ i r, Good i r → r.isBgpRoute = true
  good_safe : ∀ i r, Good i r → (communitiesOf r).contains externalTag = true ∧ OfClass t r
  /-- A gateway takes every announcement of `p` in order from the WAN. -/
  wan_live : ∀ i, IsGateway N i → ∀ e ∈ N.routers[i].externalPeers, ∀ y : Route,
    y.network = p → InOrder t y →
    (∃ asPath communities med origin, y = announcement e.1 p asPath communities med origin) →
    ∃ z, Bgp.importRoute N.routers[i].config e.2 y = .ok (some z) ∧ z.nextHop = .ip e.1
  /-- What any router takes from the WAN for `p` is good. -/
  wan_safe : ∀ (i : Fin N.size), ∀ e ∈ N.routers[i].externalPeers, ∀ y z : Route,
    y.network = p → InOrder t y →
    (∃ asPath communities med origin, y = announcement e.1 p asPath communities med origin) →
    Bgp.importRoute N.routers[i].config e.2 y = .ok (some z) → Good i z
  /-- A reached router that is not a gateway has a link from a reached router of lower rank
  over which every good route for `p` crosses. -/
  link_live : ∀ i, Reach i → ¬ IsGateway N i → ∃ l ∈ N.routers[i].bgpLinks,
    ∃ hk : l.sender < N.size, rank ⟨l.sender, hk⟩ < rank i ∧ Reach ⟨l.sender, hk⟩ ∧
    ∀ y : Route, y.network = p → Good ⟨l.sender, hk⟩ y →
    ∃ e z, Bgp.exportRoute N.routers[l.sender].config l.session.reverse y = .ok (some e) ∧
      Bgp.importRoute N.routers[i].config l.session e = .ok (some z) ∧
      z.nextHop = .ip l.session.remoteIp
  /-- A good route for `p` that crosses a link is good at the receiver. -/
  link_safe : ∀ (i : Fin N.size), ∀ l ∈ N.routers[i].bgpLinks, ∀ hk : l.sender < N.size,
    ∀ x e z : Route, x.network = p → Good ⟨l.sender, hk⟩ x →
    Bgp.exportRoute N.routers[l.sender].config l.session.reverse x = .ok (some e) →
    Bgp.importRoute N.routers[i].config l.session e = .ok (some z) → Good i z

def policyFactsOf {N : Network} (C : NetChecks N) (S : SafeChecks N) {p : Prefix}
    (hp : External p) {t : Nat} (R : RouteFacts N p t) : PolicyFacts N p t where
  Good := R.Good
  Reach := R.Reach
  rank := R.rank
  reach_branch := R.reach_branch
  wan_live := R.wan_live
  link_live := R.link_live
  good_safe := R.good_safe
  inv_step := inv_step C S hp R.Good R.good_bgp R.link_safe R.wan_safe

theorem of_routeFacts {N : Network} (C : NetChecks N) (S : SafeChecks N) {p : Prefix}
    (hp : External p) {t : Nat} (R : RouteFacts N p t) :
    N.system.EventuallyStable (Announced N p t) N.init (External.Requirement N p t) :=
  of_policyFacts C (policyFactsOf C S hp R)

end Trial
