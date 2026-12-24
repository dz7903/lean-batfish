import experiments.fattree.spec.guarded.k20.Model
import experiments.fattree.spec.Properties.Reach
import LeanBatfishLib

/-!
# Interfaces and link conditions

The routes each router may hold for the destination (`FatTree.dst`, 10.0.0.0/24), by the
router's role, and the verification conditions of the BGP links, proved by the SMT solver
(`link_classes`, `route_vc`).

Roles, by hostname: 0 is `edge0_0`, which originates the destination; 1 the aggregation routers
of pod 0; 2 the cores; 3 the aggregation routers of the other pods; 4 the other edge routers.
-/

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged Std.WP

namespace FatTree.Guarded.K20.Sol

/-- The community `65000:1`, which marks routes that went down a link. -/
def down : Community := .standard 4259840001

/-- The AS paths of the routes cores hold: through an aggregation router of pod 0 (`aggr0_1`
prepends its AS three times) from `edge0_0`. -/
def reCore : Regex := re% "^(4200000101 4200000101 4200000101 )?420000010[0-9] 4200000200$"

/-- The AS paths of the routes the aggregation routers of the other pods hold: from a core. -/
def reAggr : Regex :=
  re% "^42001000[0-9][0-9] (4200000101 4200000101 4200000101 )?420000010[0-9] 4200000200$"

def role (i : Nat) : Nat :=
  let h := (network.routers[i]!).config.hostname
  if h == "edge0_0" then 0
  else if h.startsWith "aggr0_" then 1
  else if h.startsWith "core" then 2
  else if h.startsWith "aggr" then 3
  else 4

/-- The communities of a BGP route that does not stop at a router: no `NO_ADVERTISE`, no
`NO_EXPORT`. -/
def Passes (a : BgpAttrs) : Prop :=
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false

/-- The BGP route `edge0_0` originates for the destination. -/
def PLocal (r : Route) : Prop :=
  r.generated = false ∧ r.nonRouting = true ∧ ∃ a, r.bgp = some a ∧ Passes a ∧
    a.receivedFrom = .self ∧ a.asPath.render = "" ∧ a.communities.contains down = false

/-- `edge0_0`'s connected route to its server subnet. -/
def PConn (r : Route) : Prop :=
  r.generated = false ∧ r.bgp = none ∧ r.protocol = .connected

/-- The interface of a router of each role: the routes for the destination it may hold. -/
def PR : Nat → Route → Prop
  | 0, r => PConn r ∨ PLocal r
  | 1, r => r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ Passes a ∧
      a.asPath.render = "4200000200" ∧ a.communities.contains down = false
  | 2, r => r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ Passes a ∧
      reCore.find a.asPath.render = true ∧ a.communities.contains down = false
  | 3, r => r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧ Passes a ∧
      reAggr.find a.asPath.render = true ∧ a.communities.contains down = true
  | _, r => r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a

/-- What a router of role `b` gets over BGP: its interface; at `edge0_0`, a local route. -/
def PIn : Nat → Route → Prop
  | 0, r => PLocal r
  | b, r => PR b r

/-- What a link's condition assumes of the sender's route: its interface; at `edge0_0`, the
local route over BGP, and the connected route from its main RIB. -/
def PSend : Nat → Bool → Route → Prop
  | 0, false, r => PLocal r
  | 0, true, r => PConn r
  | a, _, r => PR a r

/-- Every BGP link, and for `edge0_0` also the export of main-RIB routes. -/
def fitsLinks : List (LinkSpec (Nat × Nat × Bool)) :=
  (List.range network.size).flatMap fun v =>
    (network.routers[v]!).bgpLinks.toList.flatMap fun l =>
      { sender := l.sender, receiver := v, session := l.session
        label := (role l.sender, role v, false) } ::
        (if role l.sender == 0 then
          [{ sender := l.sender, receiver := v, session := l.session, main := true
             label := (role l.sender, role v, true) }]
         else [])

/-- The links keep routes within the interfaces. -/
def fitsTable : LinkTable (Nat × Nat × Bool) where
  net := some FatTree.dst
  cfg u := (network.routers[u]!).config
  links := fitsLinks
  Pre lab r := PSend lab.1 lab.2.2 r
  Post lab _ o := ∀ z, o = some z → PIn lab.2.1 z
  Err _ _ := True

link_classes fitsVc : fitsTable unfolding [PR, PIn, PSend, PLocal, PConn, down, Passes]

/-- The links over which the destination spreads: from `edge0_0` up to the aggregation routers
of pod 0, up to the cores, down to the aggregation routers of the other pods, and down to the
edge routers. -/
def deliverB : Nat → Nat → Bool
  | 0, 1 | 1, 2 | 2, 3 | 1, 4 | 3, 4 => true
  | _, _ => false

def deliverLinks : List (LinkSpec (Nat × Nat)) :=
  (List.range network.size).flatMap fun v =>
    ((network.routers[v]!).bgpLinks.toList.filter fun l => deliverB (role l.sender) (role v)).map
      fun l => { sender := l.sender, receiver := v, session := l.session
                 label := (role l.sender, role v) }

/-- The links deliver a route, with the sender's address as next hop. -/
def deliverTable : LinkTable (Nat × Nat) where
  net := some FatTree.dst
  cfg u := (network.routers[u]!).config
  links := deliverLinks
  Pre lab r := PSend lab.1 false r
  Post _ ip o := ∃ z, o = some z ∧ z.nextHop = .ip ip
  Err _ _ := False

link_classes deliverVc : deliverTable unfolding [PR, PSend, PLocal, down, Passes]

/-- The index of `edge0_0`. -/
def e00 : Nat := (List.range network.size).find? (role · == 0) |>.getD 0

/-- The name of `edge0_0`'s redistribution policy. -/
def redistName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

/-- The snapshot's configuration of `edge0_0`, by position. -/
def e00cfg : Nat := (snapshot.configs.map (·.hostname)).toList.idxOf "edge0_0"

end FatTree.Guarded.K20.Sol

namespace FatTree.Guarded.K20.Sol

set_option experimental.vcgen true in
/-- Redistribution at `edge0_0` turns its connected route to the destination into a local BGP
route. -/
theorem redistVc (p : BgpProcess) (pol : RoutingPolicy)
    (hpol : (snapshot.configs[e00cfg]!).routingPolicies.find? redistName = some pol)
    (x : Route) (hx : x.network = FatTree.dst) (hc : PConn x) :
    Triple (Bgp.redistribute (snapshot.configs[e00cfg]!) p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ PLocal z) (fun _ => False) := by
  obtain ⟨hg, hb, hp⟩ := hc
  simp only [e00cfg, redistName, LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hpol
  subst hpol
  obtain ⟨net, nh, proto, adm, met, tag, nr, nf, rec, spl, bgp, omt, ospf, gen, ia⟩ := x
  simp only at hx hb hg hp
  subst hx hb hg hp
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, PLocal, Passes, down]
  all_goals first
    | (simp_all; done)
    | (add_path_facts; path_lengths; crush)

end FatTree.Guarded.K20.Sol
