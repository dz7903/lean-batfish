import experiments.fattree.runs.trial.LinkLemmas

/-!
# A CB-edge: one hop further from the origin, one AS longer
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Smt LeanBatfish.Staged

set_option maxRecDepth 100000

variable (hinv : ∀ l ∈ invTable.links, invTable.Vc l)
  (hdel : ∀ l ∈ delTable.links, delTable.Vc l)

theorem ifaceB_of_pos {d : Nat} {r : Route} (hd : 1 ≤ d) (h : Iface d r) : IfaceB d r := by
  rcases h with ⟨-, -, h0⟩ | h
  · omega
  · exact h

theorem getElem?_rt {u : Nat} (hu : u < network.size) :
    network.routers[u]? = some network.routers[u]! := by
  rw [getElem!_pos network.routers u hu, getElem?_pos]

/-- Two candidates of a router away from the origin: the one with the shorter AS path wins. -/
theorem beats_shorter {st : Bgp.RibSettings} {d : Nat} {c s : Route} (hd : 1 ≤ d)
    (hc : IfaceB d c) (hs : IfaceB d s) (hlt : s.asPath.length < c.asPath.length)
    (igp arr : Route → Nat) :
    Bgp.comparePreference st igp arr c s < 0 ∧ Bgp.comparePreference st igp arr s c > 0 := by
  obtain ⟨ac, hac, hlc, hpc, -, hdc, -, hlrc, -⟩ := hc
  obtain ⟨as, has, hls, hps, -, hds, -, hlrs, -⟩ := hs
  have hc1 := hlrc (by omega)
  have hs1 := hlrs (by omega)
  have hb : Bgp.Beats s c := by
    unfold Bgp.Beats
    simp only [hac, has, Option.getD_some, Route.asPath, Option.map_some, Option.getD_some] at hlt ⊢
    refine Or.inr ⟨by rw [hc1.1, hs1.1], Or.inr ⟨by rw [hlc, hls], Or.inr ⟨by rw [hpc, hps], Or.inl hlt⟩⟩⟩
  have h := Bgp.prefCmp_of_beats hb
  refine Bgp.beats_of_prefCmp st ?_ ?_ h.1 h.2 igp arr
  · simp [has, BgpAttrs.isTrackableLocal, hs1.2]
  · simp [hac, BgpAttrs.isTrackableLocal, hc1.2]

include hinv hdel in
/-- **A CB-edge.** -/
theorem lvl_update (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ (network.routers[v.val]!).bgpLinks) (hu : l.sender < network.size)
    (hd : dist v.val = dist l.sender + 1)
    (Y : Fin network.size → RouterState) (x : Input) (hx : FatTree.Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) (hsrc : Lvl (dist l.sender) (Y ⟨l.sender, hu⟩))
    (hconn : Conn v (Y v)) :
    Lvl (dist v.val) (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := step_ok' v Y x hx
  rw [heq]
  have hf := rf v
  obtain ⟨p, hp, hmp, hagg, -⟩ := hf.bgp
  obtain ⟨-, -, -, -, -, -, hbs, -, -, -, -, -⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbs
  rw [hf.index, states_eq Y v.val v.isLt] at hc hsel
  have hold : network.states Y v.val = Y v := states_eq Y v.val v.isLt
  have hdv : 1 ≤ dist v.val := by omega
  -- The candidates: in the interface, and short when they come from `u`.
  let Qv : Route → Prop := fun z => Iface (dist v.val) z ∧
    ∀ a, z.bgp = some a → a.receivedFrom = .ip l.session.remoteIp → a.asPath.length ≤ dist v.val
  let Pk : Nat → Route → Prop := fun w =>
    if w = l.sender then (fun z => P w z ∧ z.asPath.length ≤ dist l.sender) else P w
  have hfits : Every (FitsP blk Qv) cands := by
    refine bgpCandidates_fits (Pold := P v.val) (Pk := Pk) (M := fun _ _ => False) hc
      (by rw [hf.announcements]; simp) (by rw [hagg]; simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro name mech _ pol _ z hz hin w hw
      by_cases hb : z.isBgpRoute = true
      · rw [redistribute_bgpRoute hb] at hw; cases hw
      · exact absurd (isBgp_of_ifaceB (ifaceB_of_pos hdv hz)) hb
    · intro ip' s hs; rw [hf.externalPeers] at hs; simp at hs
    · intro l' hl' k _; exact (hf.links l' hl').2.2.2.1
    · intro l' hl' k _; rw [(hf.links l' hl').2.2.2.2.2.1]; simp
    · intro l' hl' k hk z hPk hin
      have hzn : z.network = FatTree.dst := by simpa [InBlock, blk] using hin
      have hPz : P l'.sender z := by
        simp only [Pk] at hPk; split at hPk
        · exact hPk.1
        · exact hPk
      -- The length, for what comes from `u`, and the source, for the others.
      have hsrcl : ∀ z' : Route, (∃ a, z'.bgp = some a ∧ a.receivedFrom = .ip l'.session.remoteIp) →
          (l'.sender = l.sender → ∃ a, z'.bgp = some a ∧ a.asPath.length ≤ dist v.val) →
          ∀ a, z'.bgp = some a → a.receivedFrom = .ip l.session.remoteIp → a.asPath.length ≤ dist v.val := by
        intro z' ⟨a', ha', hr'⟩ hlen a ha hr
        rw [ha'] at ha; cases ha
        by_cases hs : l'.sender = l.sender
        · obtain ⟨a'', ha'', hl''⟩ := hlen hs
          rw [ha'] at ha''; cases ha''; exact hl''
        · exfalso; apply hs
          rw [hr'] at hr
          exact (hf.links l hl).2.2.2.2.2.2.2 l' hl' (by injection hr)
      rcases hPz with ⟨hb, hg, h0⟩ | hB
      · refine ⟨fun y hy => ?_, fun _ y hy w hw _ => ?_⟩
        · exfalso
          simp [Bgp.exportRoute, Bgp.preExport, hb, pure, Except.pure] at hy
        · rw [exportMainRibRoute_not_generated hg] at hy
          have hi := inv_main hinv v hl' hk hzn hb hg h0 hy hw
          refine ⟨Or.inr hi.1, hsrcl w hi.2.1 fun hs => ?_⟩
          have hd' : dist v.val = dist l'.sender + 1 := by rw [hs]; exact hd
          exact del_main hdel v hl' hd' hk hzn hb hg h0 hy hw
      · refine ⟨fun y hy w hw _ => ?_, fun hnb => ?_⟩
        · have hi := inv_bgp hinv v hl' hk hzn hB hy hw
          refine ⟨Or.inr hi.1, hsrcl w hi.2.1 fun hs => ?_⟩
          have hd' : dist v.val = dist l'.sender + 1 := by rw [hs]; exact hd
          have hlen : z.asPath.length ≤ dist l'.sender := by
            simp only [Pk, hs, ite_true] at hPk; rw [hs]; exact hPk.2
          obtain ⟨w', hw', hlw⟩ := del_bgp hdel v hl' hd' hk hzn hB hlen
          rw [transfer_of_ok hy hw] at hw'
          cases hw'
          exact hlw
        · rw [isBgp_of_ifaceB hB] at hnb; cases hnb
    · exact (Every.ofKeepsP (hY v)).1
    · intro a ha; rw [hx] at ha; simp at ha
    · intro l' hl' y hy hin
      have hk := keeps_states Y hY l'.sender (hf.links l' hl').1
      simp only [Pk]
      split
      · rename_i hs
        refine ⟨(Every.ofKeepsP hk).1 y hy hin, ?_⟩
        rw [hs, states_eq Y l.sender hu] at hy
        exact hsrc.1 y (Array.mem_append_left _ hy) (by simpa [InBlock, blk] using hin)
      · exact (Every.ofKeepsP hk).1 y hy hin
    · intro l' hl' y hy hin
      have hk := keeps_states Y hY l'.sender (hf.links l' hl').1
      simp only [Pk]
      split
      · rename_i hs
        refine ⟨(Every.ofKeepsP hk).2.2.1 y hy hin, ?_⟩
        rw [hs, states_eq Y l.sender hu] at hy
        exact hsrc.1 y (Array.mem_append_right _ hy) (by simpa [InBlock, blk] using hin)
      · exact (Every.ofKeepsP hk).2.2.1 y hy hin
  -- A short candidate: the route `u` sends of its best path.
  obtain ⟨s, hs, hsn, hsb⟩ := hsrc.2
  have hku := keeps_states Y hY l.sender hu
  rw [states_eq Y l.sender hu] at hku
  have hsP : P l.sender s := (Every.ofKeepsP hku).2.2.1 s hs (by simp [InBlock, blk, hsn])
  have hsB : IfaceB (dist l.sender) s := by
    rcases hsP with ⟨hb, -, -⟩ | h
    · rw [hb] at hsb; cases hsb
    · exact h
  have hslen : s.asPath.length ≤ dist l.sender := hsrc.1 s (Array.mem_append_right _ hs) hsn
  have hk := getElem?_rt hu
  obtain ⟨z, htr, hzl⟩ := del_bgp hdel v hl hd hk hsn hsB hslen
  obtain ⟨e', hexp, himp⟩ := ok_of_transfer htr
  have hi := inv_bgp hinv v hl hk hsn hsB hexp himp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hexps : e' ∈ xs := by
    rw [states_eq Y l.sender hu] at hxs
    obtain ⟨pu, hpu, -⟩ := (rf ⟨l.sender, hu⟩).bgp
    exact exports_mem' hxs hpu (hf.links l hl).2.2.2.1 (hf.links l hl).2.2.2.2.1 hs hexp
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e' hexps z himp (by
    unfold resolvedIn; rw [hi.2.2]
    simp only [Bool.or_eq_true]
    exact Or.inr (hconn.1 l hl))
  have hzn : z.network = FatTree.dst := by
    rw [(LeanBatfish.Reasoning.importRoute_network himp).1,
      (LeanBatfish.Reasoning.exportRoute_network hexp).1, hsn]
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hzn]
  have hyQ := hfits y hy (by simp [InBlock, blk, hyn])
  have hyS : y.asPath.length ≤ dist v.val := by
    obtain ⟨a, ha, hra⟩ := hi.2.1
    have h2 := congrArg (fun q => q.2.1) hyk
    simp only [sourceKey, ha, Option.map_some] at h2
    cases hyb : y.bgp with
    | none => rw [hyb] at h2; cases h2
    | some ay =>
      rw [hyb] at h2
      simp only [Option.map_some, Option.some.injEq] at h2
      have := hyQ.2 ay hyb (by rw [h2, hra])
      simpa [Route.asPath, hyb] using this
  -- The selection.
  have hbest := congrArg Prod.snd hsel
  simp only at hbest
  have hcandB : ∀ c ∈ cands, c.network = FatTree.dst → IfaceB (dist v.val) c :=
    fun c hc' hcn => ifaceB_of_pos hdv (hfits c hc' (by simp [InBlock, blk, hcn])).1
  have hdom := selectBgp_dominant (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y ⟨v.val, v.isLt⟩).main)
    (old := (Y ⟨v.val, v.isLt⟩).bgp) (S := fun z => z.asPath.length ≤ dist v.val) (p := FatTree.dst)
    ⟨y, hy, hyn, hyS⟩
    (fun c hc' hcn hnS s' hs' hsn' hS igp arr =>
      beats_shorter hdv (hcandB c hc' hcn) (hcandB s' hs' hsn') (by omega) igp arr)
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y ⟨v.val, v.isLt⟩).main) (old := (Y ⟨v.val, v.isLt⟩).bgp) hy
  refine ⟨?_, b, by rw [hbest]; exact hb, hbn.trans hyn, ?_⟩
  · intro w hw hwn
    rcases Array.mem_append.mp hw with hw | hw
    · rcases main_parts v hst w hw with hw | hw
      · exfalso
        rcases hf.base w hw with h | ⟨he, -⟩
        · simp [outside, hwn] at h
        · rw [he, dist_e00] at hdv; omega
      · rw [hbest] at hw; exact hdom w hw hwn
    · rw [hbest] at hw; exact hdom w hw hwn
  · obtain ⟨a, ha, -⟩ := hcandB b (mem_selectBgp (Or.inr hb)) (hbn.trans hyn)
    simp [ha]

end FatTree.Plain.K12.Sol
