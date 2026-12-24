import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.V20

/-! The property for the 20-pod network: the facts the generic proof needs. -/

set_option maxRecDepth 100000

namespace FatTree.PlainSol.V20

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt Std.WP
open FatTree.PlainSol

abbrev N := FatTree.Plain.K20.network
abbrev S := FatTree.Plain.K20.snapshot

/-- The index of `edge0_0`. -/
abbrev E : Nat := 300

/-- The name of `edge0_0`'s redistribution policy. -/
abbrev R : String := "~BGP_REDISTRIBUTION_POLICY:default~"

/-! ## Facts about the network, by computation -/

theorem hst : structOk N = true := by native_decide
theorem hco : connStructOk N = true := by native_decide
theorem hconn : connB N = true := by native_decide
theorem hhosts : hostsB S (fun _ => true) = true := by native_decide
theorem he_idx : ∀ v : Fin N.size, role N v = .e00 → v.val = E := by native_decide
theorem hnames : (N.routers[E]!.bgp.map fun p => (p.redistributionPolicy, p.independentNetworkPolicy)) =
    some (some R, none) := by native_decide
theorem hrib : (configAt S E).exportBgpFromBgpRib = true := by native_decide

theorem hcfg : ConfigsAt N S := configsAt_of S _ hhosts

/-! ## The verification conditions -/

/-- The links': `link_classes` in `V20`. -/
theorem hvc : VCs N S := vcs

literal_def polR : RoutingPolicy :=
  ((configAt FatTree.Plain.K20.snapshot 300).routingPolicies.find?
    "~BGP_REDISTRIBUTION_POLICY:default~").get!

theorem polR_eq : (configAt S E).routingPolicies.find? R = some polR := by
  simp only [LeanBatfish.Smt.reduceClosed]
  rfl

theorem dst_eq : FatTree.dst = ⟨⟨167772160⟩, 24⟩ := by decide

/-- What `edge0_0` redistributes of a non-BGP route to the destination is its own route. -/
theorem redist_fits (p : BgpProcess) (x : Route) (hx : x.network = FatTree.dst)
    (hb : x.bgp = none) (hg : x.generated = false) (hm : x.metric = 0) :
    Triple (Bgp.redistribute (configAt S E) p polR .redistribute x) True
      (fun o => ∀ z, o = some z → POrigin z ∧ ∃ a, z.bgp = some a) (fun _ => True) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  rw [dst_eq] at hx
  simp only at hx hb hg hm
  subst hx hb hg hm
  route_vc_prepare [Bgp.redistribute, POrigin, polR, Bgp.fromMainRib]
  all_goals (try simp_all [AsPath.length, Bgp.AsPath.containsAs, CommunitySet.contains,
    AsPath.render])
  all_goals add_path_facts
  all_goals path_lengths
  all_goals crush

/-- `edge0_0` redistributes its connected route to the destination. -/
theorem redist_live (p : BgpProcess) (x : Route) (hx : Origin0 x) :
    Triple (Bgp.redistribute (configAt S E) p polR .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = FatTree.dst) (fun _ => False) := by
  obtain ⟨hx, hb, hg, hm, _, _, hp⟩ := hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  rw [dst_eq] at hx ⊢
  simp only at hx hb hg hm hp
  subst hx hb hg hm hp
  route_vc_prepare [Bgp.redistribute, polR, Bgp.fromMainRib]
  all_goals (try simp_all [AsPath.length, Bgp.AsPath.containsAs, CommunitySet.contains,
    AsPath.render])
  all_goals add_path_facts
  all_goals path_lengths
  all_goals crush

theorem horig : OrigOk N S := origOk_of E R polR he_idx hnames hrib polR_eq redist_fits
theorem hlive : OrigLive N S := origLive_of E R polR he_idx hnames polR_eq redist_live

/-! ## The property -/

theorem reach :
    N.system.EventuallyStable (FatTree.Quiet N) N.init (FatTree.Reach.Requirement N) :=
  reach_of S hst hco hcfg hvc horig hlive hconn

end FatTree.PlainSol.V20
