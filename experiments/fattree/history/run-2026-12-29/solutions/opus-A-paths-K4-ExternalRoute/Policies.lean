import experiments.fattree.runs.trial.Link

/-! # Facts about single routes through the policies (open) -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning FatTree

variable {p : Prefix} {t : Nat}

/-- P1: a link keeps a route for `p` in `U`. -/
theorem link_fits (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size) {l : BgpLink}
    (hl : l ∈ network.routers[i].bgpLinks) (hs : l.sender < network.size) {k : Router}
    (hk : network.routers[l.sender]? = some k)
    {x y z : Route} (hx : U t ⟨l.sender, hs⟩ x) (hy : Bgp.exportRoute k.config l.session.reverse x = .ok (some y))
    (hz : Bgp.importRoute network.routers[i].config l.session y = .ok (some z)) : U t i z := by
  exact link_fits' i hl hs hk hx hy hz

/-- P2: what a router imports from the WAN for `p` is in `U`. -/
theorem wan_fits (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    {e : Ip × Bgp.Session} (he : e ∈ network.routers[i].externalPeers) {a : Ip × Route}
    (ha : ∃ network asPath communities med origin,
      a.2 = announcement a.1 network asPath communities med origin)
    (hin : a.2.network = p → InOrder t a.2) {z : Route}
    (hz : Bgp.importRoute network.routers[i].config e.2 a.2 = .ok (some z)) (hzp : z.network = p) :
    U t i z := by
  exact wan_fits' hp i he ha hin hz hzp

end FatTree.Paths.K4.Trial

namespace FatTree.Paths.K4.Trial
open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning FatTree

/-- The link `l` into router `i` passes every route for `p` in `U`. -/
def Passes (p : Prefix) (t : Nat) (i : Fin network.size) (l : BgpLink) : Prop :=
  ∀ (hs : l.sender < network.size) k, network.routers[l.sender]? = some k →
    ∀ r, U t ⟨l.sender, hs⟩ r → r.network = p →
    ∃ e z, Bgp.exportRoute k.config l.session.reverse r = .ok (some e) ∧
      Bgp.importRoute network.routers[i].config l.session e = .ok (some z) ∧
      z.nextHop = .ip l.session.reverse.localIp

variable {p : Prefix} {t : Nat}

/-- P4: a core accepts what the WAN announces for `p`. -/
theorem wan_accept (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    {e : Ip × Bgp.Session} (he : e ∈ network.routers[i].externalPeers) {a : Ip × Route}
    (ha : ∃ network asPath communities med origin,
      a.2 = announcement a.1 network asPath communities med origin)
    (hin : InOrder t a.2) (hap : a.2.network = p) (hea : e.1 = a.1) :
    ∃ z, Bgp.importRoute network.routers[i].config e.2 a.2 = .ok (some z) ∧ z.nextHop = .ip a.1 := by
  exact wan_accept' hp i he ha hin hap hea

end FatTree.Paths.K4.Trial
