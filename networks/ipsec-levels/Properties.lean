import networks.«ipsec-levels».Model
import networks.«ipsec-levels».Family
import LeanBatfishLib.Lemmas.Model.Network

/-!
# Properties of the `ipsec-levels` network

Two sites, A and B, each with two inner networks, one at security level `s1` and one at `s2`.
Each inner network has a router (`ha1`) and an inner gateway (`ia1`); a site's inner gateways
share its outer gateway (`oa`), and the outer gateways meet at the router `core`.

```
  ha1 ── ia1 ─┐                      ┌─ ib1 ── hb1     level s1
              ├─ oa ──── core ── ob ─┤
  ha2 ── ia2 ─┘                      └─ ib2 ── hb2     level s2
```

There are three route-based IPsec tunnels: `ia1`–`ib1` and `ia2`–`ib2`, one for each level, with
AES-256; and `oa`–`ob`, with AES-128, which carries the other two. The configurations are written
by `tools/ipsec_levels.py`.

What is proved:

* From the configurations: every inner gateway has an IPsec tunnel set up with the inner gateway
  of the same level at the other site (`same_level_tunnels`, `level_tunnel`), and with no other
  inner gateway (`tunnels_exactly`).
* At convergence these tunnels are up (`tunnels_up`).
* The inner gateways follow the plan of `Family.lean`, whose theorems are for any number of sites
  and levels, so the tunnels also follow from those (`gateways_follow`,
  `same_level_tunnels_from_plan`); and their IPsec configurations are the ones `Family.gateway`
  describes (`gateways_match`).

The property depends on both ends: with another key on `ib2`, level `s2` has no tunnel, while
level `s1` keeps its own (`miskeyed_s2`).

It also holds if all four inner networks are at one level, although `ia1` has no tunnel with `ib2`
(`one_level`): the property asks for a tunnel with some gateway of the level at the other site, not
with every one.
-/

namespace Networks.IpsecLevels

open LeanBatfish Model Ipsec

/-! ## The inner networks -/

inductive Site | A | B
  deriving DecidableEq, Repr

inductive Level | s1 | s2
  deriving DecidableEq, Repr

/-- The inner gateway of a level at a site. -/
def innerGateway : Site → Level → String
  | .A, .s1 => "ia1" | .A, .s2 => "ia2"
  | .B, .s1 => "ib1" | .B, .s2 => "ib2"

/-- One inner network for each site and level. -/
def innerNetworks : List (InnerNetwork Site Level) :=
  [.A, .B].flatMap fun s => [.s1, .s2].map fun l => ⟨innerGateway s l, s, l⟩

theorem mem_innerNetworks (s : Site) (l : Level) : ⟨innerGateway s l, s, l⟩ ∈ innerNetworks := by
  cases s <;> cases l <;> decide

/-! ## The tunnels that are set up -/

/-- Two inner gateways have a tunnel set up exactly when they are at different sites and at the
same level. -/
theorem tunnels_exactly : ∀ a ∈ innerNetworks, ∀ b ∈ innerNetworks,
    TunnelSetup snapshot.configs a.gateway b.gateway ↔
      a.site ≠ b.site ∧ a.level = b.level := by
  native_decide

/-- Each level is at both sites. -/
theorem levels_shared : LevelsShared innerNetworks := by decide

/-- Every inner gateway has an IPsec tunnel set up with an inner gateway of the same level at the
other site. -/
theorem same_level_tunnels : SameLevelTunnels snapshot.configs innerNetworks :=
  levels_shared.sameLevelTunnels fun a ha b hb hs hl => (tunnels_exactly a ha b hb).mpr ⟨hs, hl⟩

/-- There is only one such gateway: `same_level_tunnels` with the gateways named. -/
theorem level_tunnel {s t : Site} (hst : s ≠ t) (l : Level) :
    TunnelSetup snapshot.configs (innerGateway s l) (innerGateway t l) :=
  (tunnels_exactly _ (mem_innerNetworks s l) _ (mem_innerNetworks t l)).mpr ⟨hst, rfl⟩

/-! ## At convergence -/

/-- The address of an inner gateway, where its tunnel ends. -/
def address (a : InnerNetwork Site Level) : Ip :=
  .ofOctets 100 64 (match a.site with | .A => 1 | .B => 2) (match a.level with | .s1 => 5 | .s2 => 9)

/-- `converged` is a stable state. -/
theorem converged_stable : network.system.Stable network.quiet converged := by
  native_decide

/-- The tunnels are up at convergence, on both ends. -/
theorem tunnels_up : ∀ a ∈ innerNetworks, ∀ b ∈ innerNetworks,
    a.site ≠ b.site → a.level = b.level →
    ∃ i, network.find? a.gateway = some i ∧ ∃ x ∈ (converged i).ipsec, x.2 = address b := by
  native_decide

/-! ## As a case of the general theorem -/

def plan : Plan Site Level := Family.planOf snapshot.configs address

/-- The plan has one key for each tunnel, and each inner gateway follows it. -/
theorem gateways_follow : plan.Agreed innerNetworks ∧
    ∀ a ∈ innerNetworks, ∃ c ∈ snapshot.configs, plan.Follows innerNetworks c a := by
  native_decide

theorem same_level_tunnels_from_plan : SameLevelTunnels snapshot.configs innerNetworks :=
  sameLevelTunnels_of_follows plan levels_shared gateways_follow.1 gateways_follow.2

/-- The IPsec configurations that Batfish read are the ones `Family.gateway` describes. -/
theorem gateways_match : innerNetworks.all (fun a => snapshot.configs.any
    (Family.sameIpsec (Family.gateway plan innerNetworks a))) = true := by
  native_decide

/-! ## With another key on one gateway -/

/-- The configurations with another pre-shared key on `ib2`. -/
def miskeyed : Array Configuration :=
  snapshot.configs.map fun c => if c.hostname != "ib2" then c else
    { c with ikePhase1Policies := c.ikePhase1Policies.map fun (name, p) =>
        (name, { p with ikePhase1Key := p.ikePhase1Key.map ({ · with keyHash := some "another key" }) }) }

/-- Then the gateways of level `s2` have no tunnel set up; those of level `s1` still do. -/
theorem miskeyed_s2 : ¬ TunnelSetup miskeyed "ia2" "ib2" ∧ TunnelSetup miskeyed "ia1" "ib1" := by
  native_decide

/-! ## With one level for all the inner networks -/

/-- The same inner networks, all at level `s1`. This is the case of Figure 5 of the NSA's
*Multi-Site Connectivity Capability Package* (v1.3.0): each site has two networks of one level,
which are kept apart. -/
def oneLevel : List (InnerNetwork Site Level) := innerNetworks.map ({ · with level := .s1 })

/-- The inner gateways are still joined level by level, though not every two of them are. -/
theorem one_level : SameLevelTunnels snapshot.configs oneLevel ∧
    ¬ TunnelSetup snapshot.configs "ia1" "ib2" := by
  native_decide

end Networks.IpsecLevels
