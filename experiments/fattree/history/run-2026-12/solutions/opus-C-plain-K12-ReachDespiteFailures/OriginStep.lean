import experiments.fattree.runs.trial.Edge
import experiments.fattree.runs.trial.Origin
import experiments.fattree.runs.trial.LocalBest

/-!
# The CB-root of the origin: it selects its own route, with an empty AS path
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Smt LeanBatfish.Staged Std.WP
open LeanBatfish.Reasoning (redistribute_network mem_collect)

set_option maxRecDepth 100000

variable (hinv : ∀ l ∈ invTable.links, invTable.Vc l)

/-- The origin's local route beats a learned one. -/
theorem beats_local {st : Bgp.RibSettings} {c s : Route}
    (hc : IfaceB 0 c) (hs : IfaceB 0 s) (hcl : 1 ≤ c.asPath.length) (hsl : s.asPath.length = 0)
    (igp arr : Route → Nat) :
    Bgp.comparePreference st igp arr c s < 0 ∧ Bgp.comparePreference st igp arr s c > 0 := by
  obtain ⟨ac, hac, hlc, hpc, -, -, -, hlrc, -⟩ := hc
  obtain ⟨as, has, hls, hps, -, -, -, -, -⟩ := hs
  simp only [Route.asPath, hac, has, Option.map_some, Option.getD_some] at hcl hsl
  have hc1 := hlrc hcl
  have hb : Bgp.Beats s c := by
    unfold Bgp.Beats
    simp only [hac, has, Option.getD_some]
    by_cases hw : as.weight > ac.weight
    · exact Or.inl hw
    · refine Or.inr ⟨by omega, Or.inr ⟨by rw [hlc, hls], Or.inr ⟨by rw [hpc, hps], Or.inl (by omega)⟩⟩⟩
  have h := Bgp.prefCmp_of_beats hb
  have hct : (c.bgp.getD {}).isTrackableLocal = false := by
    simp [hac, BgpAttrs.isTrackableLocal, hc1.2]
  refine ⟨?_, ?_⟩
  · rw [Bgp.comparePreference_eq_prefCmp st igp arr c s (by simp [hct]) (by omega)]; exact h.1
  · rw [Bgp.comparePreference_eq_prefCmp st igp arr s c (by simp [hct]) (by omega)]; exact h.2

include hinv in
/-- **The CB-root of the origin.** -/
theorem lvl0_update (v : Fin network.size) (hv : v.val = e00)
    (Y : Fin network.size → RouterState) (x : Input) (hx : FatTree.Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) (hc : Conn v (Y v)) :
    Lvl 0 (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := step_ok' v Y x hx
  rw [heq]
  have hf := rf v
  obtain ⟨p, hp, hmp, hagg, hind⟩ := hf.bgp
  obtain ⟨-, -, -, -, -, -, hbs, -, -, -, -, -⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbs
  rw [hf.index, states_eq Y v.val v.isLt] at hcands hsel
  have hd0 : dist v.val = 0 := by rw [hv]; exact dist_e00
  have hpe : (network.routers[v.val]!).config.routingPolicies.find?
      "~BGP_REDISTRIBUTION_POLICY:default~" = some redistPol := by rw [hv]; exact redistPol_eq
  have hrn : p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" := by
    have := redistName_e00
    rw [← hv, hp] at this
    simpa using this
  -- What the origin redistributes for the destination.
  have hred : ∀ name mech, (name, mech) ∈ bgpOrigination (network.routers[v.val]!).config p →
      ∀ pol, name.bind (network.routers[v.val]!).config.routingPolicies.find? = some pol →
      ∀ z, P v.val z → z.network = FatTree.dst → ∀ w,
      Bgp.redistribute (network.routers[v.val]!).config p pol mech z = .ok (some w) →
      IfaceB 0 w ∧ ∃ a, w.bgp = some a ∧ a.receivedFrom = .self ∧ a.asPath.length = 0 := by
    intro name mech hnm pol hpol z hz hzn w hw
    by_cases hb : z.isBgpRoute = true
    · rw [redistribute_bgpRoute hb] at hw; cases hw
    · rcases hz with ⟨hzb, hzg, -⟩ | hB
      · simp only [bgpOrigination, hf.fromRib, ↓reduceIte, hrn, hind, List.mem_cons,
          Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
        rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [Option.bind_some, hpe, Option.some.injEq] at hpol
          subst hpol
          have hvc : Std.WP.Triple (Bgp.redistribute (network.routers[v.val]!).config p redistPol
              .redistribute z) True (fun o => ∀ z, o = some z → IfaceB 0 z ∧
                ∃ a, z.bgp = some a ∧ a.receivedFrom = .self ∧ a.asPath.length = 0)
              (fun _ => True) := by
            rw [hv]; exact redist_vc p z hzn hzb hzg
          exact of_triple hvc hw w rfl
        · simp at hpol
      · exact absurd (isBgp_of_ifaceB hB) hb
  let Q0 : Route → Prop := fun z => IfaceB 0 z ∧
    ∀ a, z.bgp = some a → a.receivedFrom = .self → a.asPath.length = 0
  have hfits : Every (FitsP blk Q0) cands := by
    refine bgpCandidates_fits (Pold := P v.val) (Pk := P) (M := fun _ _ => False) hcands
      (by rw [hf.announcements]; simp) (by rw [hagg]; simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro name mech hnm pol hpol z hz hin w hw _
      have hzn : z.network = FatTree.dst := by simpa [InBlock, blk] using hin
      obtain ⟨h1, a, ha, -, hl⟩ := hred name mech hnm pol hpol z hz hzn w hw
      exact ⟨h1, fun a' ha' _ => by rw [ha] at ha'; cases ha'; exact hl⟩
    · intro ip' s hs; rw [hf.externalPeers] at hs; simp at hs
    · intro l' hl' k _; exact (hf.links l' hl').2.2.2.1
    · intro l' hl' k _; rw [(hf.links l' hl').2.2.2.2.2.1]; simp
    · intro l' hl' k hk z hPz hin
      have hzn : z.network = FatTree.dst := by simpa [InBlock, blk] using hin
      have hne := (hf.links l' hl').2.1
      rcases hPz with ⟨-, -, h0⟩ | hB
      · exact absurd ((eq_e00_of_dist (hf.links l' hl').1 h0).trans hv.symm) hne
      · refine ⟨fun y hy w hw _ => ?_, fun hnb => ?_⟩
        · have hi := inv_bgp hinv v hl' hk hzn hB hy hw
          refine ⟨hd0 ▸ hi.1, fun a ha hra => ?_⟩
          obtain ⟨a', ha', hra'⟩ := hi.2.1
          rw [ha] at ha'; cases ha'
          rw [hra] at hra'; cases hra'
        · rw [isBgp_of_ifaceB hB] at hnb; cases hnb
    · exact (Every.ofKeepsP (hY v)).1
    · intro a ha; rw [hx] at ha; simp at ha
    · intro l' hl'
      exact (Every.ofKeepsP (keeps_states Y hY l'.sender (hf.links l' hl').1)).1
    · intro l' hl'
      exact (Every.ofKeepsP (keeps_states Y hY l'.sender (hf.links l' hl').1)).2.2.1
  -- The local route: the connected route, redistributed, is a candidate.
  obtain ⟨c0, hc0, hc0n, hc0b, hc0g, hc0nr, hc0a, hc0m, hc0p⟩ := hf.baseDst hv
  have hc0main : c0 ∈ (Y v).main := hc.2 c0 hc0 hc0nr hc0a hc0m
  have hsome : Std.WP.Triple (Bgp.redistribute (network.routers[v.val]!).config p redistPol
      .redistribute c0) True (fun o => ∃ z, o = some z) (fun _ => False) := by
    rw [hv]; exact redist_some p c0 hc0n hc0b hc0g hc0p
  obtain ⟨o0, ho0, y0, rfl⟩ := ok_of_triple' hsome (fun _ h => h)
  have hcands' := hcands
  unfold Router.bgpCandidates at hcands'
  obtain ⟨originated, horigd, hcands'⟩ := bind_ok hcands'
  have hmemPol : ((some "~BGP_REDISTRIBUTION_POLICY:default~" : Option String),
      OriginMechanism.redistribute) ∈
      (if (network.routers[v.val]!).config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    rw [hf.fromRib, hrn]; simp
  obtain ⟨zs, hzs⟩ := collect_each horigd hmemPol
  simp only [Option.bind_some, hpe] at hzs
  have hy0z : y0 ∈ zs := collect_mem hzs (x := c0) (Array.mem_toList_iff.mpr hc0main)
    (zs := #[y0]) (by simp only [ho0, bind, Except.bind, pure, Except.pure, Option.toArray_some])
    (by simp)
  have hy0o : y0 ∈ originated :=
    collect_mem horigd hmemPol (by simp only [Option.bind_some, hpe]; exact hzs) hy0z
  have hy0n : y0.network = FatTree.dst := by
    rw [redistribute_network ho0, hc0n]
  -- Every originated route for the destination is a local route.
  have horig_self : ∀ y ∈ originated, y.network = FatTree.dst →
      ∃ a, y.bgp = some a ∧ a.receivedFrom = .self := by
    intro y hy hyn
    obtain ⟨⟨name, mech⟩, hnm, zs', hzs', hy⟩ := mem_collect horigd hy
    simp only [] at hzs'
    split at hzs'
    · simp [pure, Except.pure] at hzs'; subst hzs'; simp at hy
    · rename_i pol hpol
      obtain ⟨z, hz, ws, hws, hy⟩ := mem_collect hzs' hy
      have hzy := mem_ret_toArray hws hy
      have hzn : z.network = FatTree.dst := by rw [← redistribute_network hzy, hyn]
      have hzP : P v.val z := by
        have := (Every.ofKeepsP (hY v)).1 z (Array.mem_toList_iff.mp hz)
          (by simp [InBlock, blk, hzn])
        exact this
      obtain ⟨-, a, ha, hra, -⟩ := hred name mech (by simpa [bgpOrigination] using hnm) pol hpol
        z hzP hzn y hzy
      exact ⟨a, ha, hra⟩
  obtain ⟨y1, hy1, hy1n⟩ := localBest_network p hy0o
  have hy1o := mem_localBest hy1
  obtain ⟨a1, ha1, hra1⟩ := horig_self y1 hy1o (by rw [hy1n, hy0n])
  obtain ⟨announced, -, hcands'⟩ := bind_ok hcands'
  obtain ⟨received, -, hcands'⟩ := bind_ok hcands'
  obtain ⟨external, -, hcands'⟩ := bind_ok hcands'
  obtain ⟨aggs, -, hcands'⟩ := bind_ok hcands'
  simp only [pure, Except.pure, Except.ok.injEq] at hcands'
  obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (x := y1) (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  rw [hcands'] at hy2
  have hy2n : y2.network = FatTree.dst := by
    have := congrArg Prod.fst hy2k
    simp only [sourceKey] at this
    rw [this, hy1n, hy0n]
  have hy2Q := hfits y2 hy2 (by simp [InBlock, blk, hy2n])
  have hy2S : y2.asPath.length = 0 := by
    have h2 := congrArg (fun q => q.2.1) hy2k
    simp only [sourceKey, ha1, Option.map_some] at h2
    cases hyb : y2.bgp with
    | none => rw [hyb] at h2; cases h2
    | some ay =>
      rw [hyb] at h2
      simp only [Option.map_some, Option.some.injEq] at h2
      have := hy2Q.2 ay hyb (by rw [h2, hra1])
      simpa [Route.asPath, hyb] using this
  -- The selection.
  have hbest := congrArg Prod.snd hsel
  simp only at hbest
  have hcandB : ∀ c ∈ cands, c.network = FatTree.dst → IfaceB 0 c :=
    fun c hc' hcn => (hfits c hc' (by simp [InBlock, blk, hcn])).1
  have hdom := selectBgp_dominant (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y ⟨v.val, v.isLt⟩).main)
    (old := (Y ⟨v.val, v.isLt⟩).bgp) (S := fun z => z.asPath.length = 0) (p := FatTree.dst)
    ⟨y2, hy2, hy2n, hy2S⟩
    (fun c hc' hcn hnS s' hs' hsn' hS igp arr =>
      beats_local (hcandB c hc' hcn) (hcandB s' hs' hsn') (by omega) hS igp arr)
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y ⟨v.val, v.isLt⟩).main) (old := (Y ⟨v.val, v.isLt⟩).bgp) hy2
  refine ⟨?_, b, by rw [hbest]; exact hb, hbn.trans hy2n, ?_⟩
  · intro w hw hwn
    rcases Array.mem_append.mp hw with hw | hw
    · rcases main_parts v hst w hw with hw | hw
      · rcases hf.base w hw with h | ⟨-, hwb, -⟩
        · simp [outside, hwn] at h
        · simp [Route.asPath, hwb, AsPath.length_nil]
      · rw [hbest] at hw; exact Nat.le_of_eq (hdom w hw hwn)
    · rw [hbest] at hw; exact Nat.le_of_eq (hdom w hw hwn)
  · obtain ⟨a, ha, -⟩ := hcandB b (mem_selectBgp (Or.inr hb)) (hbn.trans hy2n)
    simp [ha]

end FatTree.Plain.K12.Sol
