import experiments.fattree.runs.trial.Main
import experiments.fattree.runs.trial.Origin
import experiments.fattree.runs.trial.Render

/-!
# The facts about the fat tree that the generic proof asks for
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory Std.WP

/-! ## Checked by computation -/

/-- Router `i` has the snapshot's configuration of the same index, of a unique hostname. -/
def CfgB (N : Network) (s : Snapshot) : Prop :=
  ∀ i : Fin N.size, i.val < s.configs.size ∧ uniqueHost s (s.configs[i.val]!).hostname = true ∧
    N.routers[i].config.hostname = (s.configs[i.val]!).hostname

theorem cfg_b : CfgB network snapshot := by unfold CfgB; native_decide

theorem step_b : network.stepCheck = true := by native_decide

theorem e00_lt' : e00 < network.size := by native_decide

theorem role_b : ∀ i : Fin network.size, roleIn network i = .e00 ↔ i.val = e00 := by native_decide

theorem origination_b : (network.routers[e00]!).bgp.all (fun p =>
    decide (bgpOrigination (network.routers[e00]!).config p =
      [(some "~BGP_REDISTRIBUTION_POLICY:default~", .redistribute), (none, .network)])) = true := by
  native_decide

theorem process_b : (network.routers[e00]!).bgp.all (fun p =>
    p.routerId == ⟨2886729838⟩ && p.ebgpAdminCost == 20) = true := by
  native_decide

theorem base_b : e00BaseB network = true := by native_decide

theorem pol_b : ((configAt snapshot e00).routingPolicies.find?
    "~BGP_REDISTRIBUTION_POLICY:default~").isSome = true := by native_decide

/-! ## The configurations of the routers -/

theorem cfg_eq_of {N : Network} {s : Snapshot} (hN : N = Network.ofSnapshot s) (hc : CfgB N s)
    (i : Fin N.size) : N.routers[i].config = configAt s i := by
  subst hN
  obtain ⟨hlt, hu, hname⟩ := hc i
  have hmem := config_mem_of_ofSnapshot s (m := fun _ => true) i
  rw [getElem!_pos s.configs i.val hlt] at hu hname
  rw [configAt_eq, getElem!_pos s.configs i.val hlt]
  exact config_eq_of_hostname s hmem hlt hu hname

theorem mem_links_of {N : Network} (v : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) :
    (l.sender, N.routers[v].index, l.session) ∈
      N.routers.toList.flatMap (fun r => r.bgpLinks.toList.map fun l => (l.sender, r.index, l.session)) :=
  List.mem_flatMap.mpr ⟨N.routers[v], Array.mem_toList_iff.mpr (Array.getElem_mem _),
    List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩⟩

/-! ## The verification conditions of the links, from the tables -/

/-- A link of `fitsTableOf N`. -/
def fitsSpec (N : Network) (u v : Nat) (s : Bgp.Session) (m : Bool) : LinkSpec (Role × Role × Bool) :=
  { sender := u, receiver := v, session := s, main := m, label := (roleIn N u, roleIn N v, m) }

theorem fits_vcs_of {N : Network} (hR : RoutersOk N)
    (hfits : ∀ l ∈ (fitsTableOf N).links, (fitsTableOf N).Vc l) : FitsVcs N := by
  intro v l hl x hnet
  have hidx := (hR v).1
  have hmem : (l.sender, v.val, l.session) ∈ bgpLinksOf N := by
    have := mem_links_of v hl
    rw [hidx] at this
    exact this
  have hnet' : ∀ p, (fitsTableOf N).net = some p → x.network = p := by
    intro p hp; simp only [fitsTableOf, Option.some.injEq] at hp; rw [← hp, hnet]
  have hs0 : fitsSpec N l.sender v.val l.session false ∈ (fitsTableOf N).links := by
    simp only [fitsTableOf]
    exact List.mem_flatMap.mpr ⟨_, hmem, List.mem_cons_self⟩
  refine ⟨fun hne hP => ?_, fun he hO => ?_, fun he hC => ?_⟩
  · have hpre : (fitsTableOf N).Pre (roleIn N l.sender, roleIn N v.val, false) x := by
      revert hne hP
      simp only [fitsTableOf]
      cases roleIn N l.sender <;> intro hne hP <;> first | exact absurd rfl hne | exact hP
    exact hfits _ hs0 x hnet' hpre
  · have hpre : (fitsTableOf N).Pre (roleIn N l.sender, roleIn N v.val, false) x := by
      simp only [fitsTableOf, he]
      exact hO
    exact hfits _ hs0 x hnet' hpre
  · have hs : fitsSpec N l.sender v.val l.session true ∈ (fitsTableOf N).links := by
      simp only [fitsTableOf]
      refine List.mem_flatMap.mpr ⟨_, hmem, ?_⟩
      simp [he, fitsSpec]
    have hpre : (fitsTableOf N).Pre (roleIn N l.sender, roleIn N v.val, true) x := by
      simp only [fitsTableOf, he]
      exact hC
    exact hfits _ hs x hnet' hpre

/-- A link of `deliverTableOf N`. -/
def deliverSpec (N : Network) (u v : Nat) (s : Bgp.Session) : LinkSpec (Role × Role) :=
  { sender := u, receiver := v, session := s, label := (roleIn N u, roleIn N v) }

theorem deliver_vcs_of {N : Network} (hR : RoutersOk N)
    (hdel : ∀ l ∈ (deliverTableOf N).links, (deliverTableOf N).Vc l) : DeliverVcs N := by
  intro v l hl hed x hnet hO hP
  have hidx := (hR v).1
  have hmem : (l.sender, v.val, l.session) ∈ bgpLinksOf N := by
    have := mem_links_of v hl
    rw [hidx] at this
    exact this
  have hnet' : ∀ p, (deliverTableOf N).net = some p → x.network = p := by
    intro p hp; simp only [deliverTableOf, Option.some.injEq] at hp; rw [← hp, hnet]
  have hs : deliverSpec N l.sender v.val l.session ∈ (deliverTableOf N).links := by
    simp only [deliverTableOf]
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hmem, hed⟩, rfl⟩
  have hpre : (deliverTableOf N).Pre (roleIn N l.sender, roleIn N v.val) x := by
    simp only [deliverTableOf]
    revert hO hP
    cases roleIn N l.sender <;> intro hO hP <;> first | exact hO rfl | exact hP (by decide)
  exact hdel _ hs x hnet' hpre

/-! ## Valley-freeness of the interfaces -/

/-- The tier of the routers of a role. -/
def roleTier : Role → Nat
  | .e00 | .e0 | .edge => 0
  | .a0 | .aggr => 1
  | .core => 2

/-- Every router's hostname gives its role's tier. -/
def HostTiers (N : Network) : Prop :=
  ∀ i : Fin N.size, FatTree.tier (FatTree.hostOf N i) = some (roleTier (roleIn N i))

theorem host_tiers : HostTiers network := by unfold HostTiers; native_decide

theorem tier_map : ∀ p ∈ tierMap, FatTree.tierOfAs network p.1 = some p.2 := by native_decide

theorem reA0_ok : reOk reA0 1 = true := by native_decide
theorem reUp_ok2 : reOk reUp 2 = true := by native_decide
theorem reUp_ok0 : reOk reUp 0 = true := by native_decide
theorem reAggr_ok : reOk reAggr 1 = true := by native_decide
theorem reEdge_ok : reOk reEdge 0 = true := by native_decide

theorem vf_learned {N : Network} {i : Fin N.size} {t : Nat}
    (hhost : FatTree.tier (FatTree.hostOf N i) = some t)
    (hmap : ∀ p ∈ tierMap, FatTree.tierOfAs N p.1 = some p.2) {re : Regex} (hok : reOk re t = true)
    {d : Bool} {r : Route} (h : Learned re d r) : FatTree.ValleyFree N i r := by
  obtain ⟨-, -, -, a, ha, hf, -⟩ := h
  have : r.asPath = a.asPath := by simp [Route.asPath, ha]
  exact vf_of_find i hhost hmap hok (by rw [this]; exact hf)

theorem vf_empty {N : Network} {i : Fin N.size} (hhost : FatTree.tier (FatTree.hostOf N i) = some 0)
    {r : Route} (h : r.asPath = #[]) : FatTree.ValleyFree N i r := by
  refine ⟨[0], ?_, [0], [], by simp, by simp, by simp⟩
  simp [FatTree.pathTiers, h, hhost]

theorem hvf_of {N : Network} (hhost : HostTiers N)
    (hmap : ∀ p ∈ tierMap, FatTree.tierOfAs N p.1 = some p.2) :
    ∀ (i : Fin N.size) (r : Route), P (roleIn N i) r → r.network = FatTree.dst →
      FatTree.ValleyFree N i r := by
  intro i r hr _
  have hh := hhost i
  revert hr hh
  cases roleIn N i <;> intro hr hh <;> simp only [roleTier] at hh
  · rcases hr with hc | ho
    · exact vf_empty hh (by simp [Route.asPath, hc.2.1])
    · obtain ⟨-, a, ha, hra, -⟩ := ho
      have : r.asPath = a.asPath := by simp [Route.asPath, ha]
      exact vf_empty hh (by rw [this]; exact (AsPath.render_eq_empty_iff _).mp hra)
  · exact vf_learned hh hmap reUp_ok0 hr
  · exact vf_learned hh hmap reA0_ok hr
  · exact vf_learned hh hmap reUp_ok2 hr
  · exact vf_learned hh hmap reAggr_ok hr
  · exact vf_learned hh hmap reEdge_ok hr

/-! ## All the facts -/

theorem origin_vc : OriginVc network := by
  intro p hp pol hpol x hn hx
  have h := process_b
  rw [hp] at h
  simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at h
  exact origination_vc p h.1 h.2 pol hpol x hn hx

theorem net_facts : NetFacts network where
  routers := routers_ok
  step := step_b
  cfg := cfg_eq_of rfl cfg_b
  e00_lt := e00_lt'
  role_e00 := role_b
  origination p hp := by
    have h := origination_b
    rw [hp] at h
    simpa using h
  fits := fits_vcs_of routers_ok fitsOk
  origin := origin_vc

theorem live_facts : LiveFacts network where
  base := base_b
  pol := pol_b
  deliver := deliver_vcs_of routers_ok deliverOk

end FatTree.Guarded.K20.Trial
