import networks.«ipsec-levels3».Model
import networks.«ipsec-levels».Family
import LeanBatfishLib.Lemmas.Model.Network

/-!
# Properties of the `ipsec-levels3` network

Three sites with eight inner networks, tagged with three security levels. A site may have several
inner networks at one level (C has two at `s1`), or none (B has none at `s3`, C none at `s2`):

| | `s1` | `s2` | `s3` |
|---|---|---|---|
| A | `ia1` | `ia2` | `ia3` |
| B | `ib1` | `ib2` | |
| C | `ic1`, `ic2` | | `ic3` |

The network is built like `ipsec-levels`, by the same script (`tools/ipsec_levels.py`): the
inner gateways of a site share an outer gateway (`oa`, `ob`, `oc`), and there is a tunnel between
every two outer gateways.

Two inner gateways have a tunnel set up exactly when they are at different sites and at the same
level (`tunnels_exactly`); so `ia1` has one with each of `ib1`, `ic1` and `ic2`, and `ic1` and
`ic2` have none with each other. The tunnels are up at convergence (`tunnels_up`). That every
inner gateway has a tunnel to each other site with its level also follows from the general theorem
(`same_level_tunnels`), and the gateways' IPsec configurations are
those of `Networks.IpsecLevels.Family` (`gateways_match`).
-/

namespace Networks.IpsecLevels3

open LeanBatfish Model Ipsec
open Networks.IpsecLevels (Family.planOf Family.gateway Family.sameIpsec)

inductive Site | A | B | C
  deriving DecidableEq, Repr

inductive Level | s1 | s2 | s3
  deriving DecidableEq, Repr

def innerNetworks : List (InnerNetwork Site Level) :=
  [⟨"ia1", .A, .s1⟩, ⟨"ia2", .A, .s2⟩, ⟨"ia3", .A, .s3⟩,
   ⟨"ib1", .B, .s1⟩, ⟨"ib2", .B, .s2⟩,
   ⟨"ic1", .C, .s1⟩, ⟨"ic2", .C, .s1⟩, ⟨"ic3", .C, .s3⟩]

/-- The address of an inner gateway, where its tunnels end. -/
def address (a : InnerNetwork Site Level) : Ip :=
  match a.gateway with
  | "ia1" => .ofOctets 100 64 1 5 | "ia2" => .ofOctets 100 64 1 9 | "ia3" => .ofOctets 100 64 1 13
  | "ib1" => .ofOctets 100 64 2 5 | "ib2" => .ofOctets 100 64 2 9
  | "ic1" => .ofOctets 100 64 3 5 | "ic2" => .ofOctets 100 64 3 9 | "ic3" => .ofOctets 100 64 3 13
  | _ => Ip.zero

/-- Two inner gateways have a tunnel set up exactly when they are at different sites and at the
same level. -/
theorem tunnels_exactly : ∀ a ∈ innerNetworks, ∀ b ∈ innerNetworks,
    TunnelSetup snapshot.configs a.gateway b.gateway ↔
      a.site ≠ b.site ∧ a.level = b.level := by
  native_decide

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

/-- Every inner gateway has an IPsec tunnel set up with an inner gateway of the same level at each
other site that has one. -/
theorem same_level_tunnels : SameLevelTunnels snapshot.configs innerNetworks :=
  sameLevelTunnels_of_follows plan gateways_follow.1 gateways_follow.2

/-- The IPsec configurations that Batfish read are the ones `Family.gateway` describes. -/
theorem gateways_match : innerNetworks.all (fun a => snapshot.configs.any
    (Family.sameIpsec (Family.gateway plan innerNetworks a))) = true := by
  native_decide

end Networks.IpsecLevels3
