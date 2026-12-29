import experiments.fattree.runs.trial.LinkGood

/-!
# What one session does to a route (statements)

The facts about single routes crossing single sessions that the proof rests on. They are about
routing policies (`Policy.process`) applied to routes whose AS paths are unknown, and so
about regular expressions (`Regex.find`) on unknown renderings of AS paths.
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree

variable {p : Prefix} {t : Nat}

/-- **A good route stays good across a session.** -/
theorem link_good (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) {k : Router}
    (hk : network.routers[l.sender]? = some k) {r : Route} (hr : Good t r) (hrn : r.network = p)
    {e : Route} (he : Bgp.exportRoute k.config l.session.reverse r = .ok (some e))
    {z : Route} (hz : Bgp.importRoute network.routers[i].config l.session e = .ok (some z)) :
    Good t z :=
  link_good' i hl hk hr hrn he hz

/-- **What a core takes from the WAN for `p` is good.** -/
theorem wan_good (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    {a : Ip × Route} (ha : InOrder t a.2) (hann : ∃ n ap c m o, a.2 = announcement a.1 n ap c m o)
    {e : Ip × Bgp.Session} (he : e ∈ network.routers[i].externalPeers)
    {z : Route} (hz : Bgp.importRoute network.routers[i].config e.2 a.2 = .ok (some z)) :
    Good t z :=
  wan_good' i ha hann he hz

end FatTree.Paths.K4.Trial

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree

variable {p : Prefix} {t : Nat}

/-- **What crosses a session is as the receiver's tier holds.** Nothing crosses up a link
(routes held by aggregation and edge routers carry 65000:1, which no session sends or takes
upward); going down, the sender's AS is prepended and 65000:1 added; no policy adds `NO_EXPORT` or
`NO_ADVERTISE`. -/
theorem link_held (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) (hk : l.sender < network.size)
    {r : Route} (hr : Good t r) (hrh : Held ⟨l.sender, hk⟩ r) (hrn : r.network = p)
    {e : Route} (he : Bgp.exportRoute network.routers[l.sender].config l.session.reverse r = .ok (some e))
    {z : Route} (hz : Bgp.importRoute network.routers[i].config l.session e = .ok (some z)) :
    Held i z := by
  sorry

/-- **What a core takes from the WAN for `p` is as cores hold.** -/
theorem wan_held (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    {a : Ip × Route} (ha : InOrder t a.2) (hann : ∃ n ap c m o, a.2 = announcement a.1 n ap c m o)
    {e : Ip × Bgp.Session} (he : e ∈ network.routers[i].externalPeers)
    {z : Route} (hz : Bgp.importRoute network.routers[i].config e.2 a.2 = .ok (some z)) :
    Held i z := by
  exact wan_held' i ha he hz

end FatTree.Paths.K4.Trial
