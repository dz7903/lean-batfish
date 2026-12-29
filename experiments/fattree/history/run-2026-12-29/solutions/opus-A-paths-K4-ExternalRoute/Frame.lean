import experiments.fattree.runs.trial.Open

/-! # What the policies keep: P1 and P2 -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning FatTree

theorem mem_unionComms (r : Route) (cs : Array Community) (x : Community) :
    x ∈ (unionComms r cs).toArray ↔ x ∈ r.communities.toArray ∨ x ∈ cs := by
  unfold unionComms
  rw [mem_ofArray]
  simp [mem_ofArray]

theorem outR_comms (r : Route) : ∀ (sets : List SetSt) (out : Route), out.bgp.isSome = true →
    (outR r sets out).communities =
      (match lastComm sets with
        | some cs => unionComms r cs
        | none => out.communities)
  | [], out, _ => rfl
  | s :: ss, out, hb => by
    have hb' : (s.apply r out).bgp.isSome = true := by
      cases s <;> cases h : out.bgp <;> simp_all [SetSt.apply, Route.modifyBgp]
    have ih := outR_comms r ss (s.apply r out) hb'
    simp only [outR, List.foldl_cons] at ih ⊢
    rw [ih]
    simp only [lastComm]
    cases lastComm ss with
    | some cs => rfl
    | none =>
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hb
      cases s <;> simp [SetSt.apply, Route.modifyBgp, Route.communities, hb]


theorem peersCheck : (List.finRange network.size).all
    (fun i => network.routers[i].externalPeers.isEmpty || decide (8 ≤ i.val ∧ i.val < 12)) = true := by
  native_decide

theorem core_of_peer (i : Fin network.size) {e : Ip × Bgp.Session}
    (he : e ∈ network.routers[i].externalPeers) : isCore i := by
  have h := peersCheck
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Array.isEmpty_iff, decide_eq_true_eq] at h
  rcases h i with h | h
  · exact absurd he (by rw [show network.routers[i].externalPeers = #[] from h]; simp)
  · exact h

theorem contains_iff (s : CommunitySet) (x : Community) : s.contains x = true ↔ x ∈ s.toArray := by
  unfold CommunitySet.contains; exact Array.contains_iff_mem

theorem wan_fits' {p : Prefix} {t : Nat} (hp : External p) (i : Fin network.size)
    {e : Ip × Bgp.Session} (he : e ∈ network.routers[i].externalPeers) {a : Ip × Route}
    (ha : ∃ network asPath communities med origin,
      a.2 = announcement a.1 network asPath communities med origin)
    (hin : a.2.network = p → InOrder t a.2) {z : Route}
    (hz : Bgp.importRoute network.routers[i].config e.2 a.2 = .ok (some z)) (hzp : z.network = p) :
    U t i z := by
  have hap : a.2.network = p := (importRoute_network hz).1 ▸ hzp
  obtain ⟨hcls, ⟨asns, hpath, hw⟩, hdown, hext, hnoexp, hnoadv⟩ := hin hap
  obtain ⟨hfmt, hf, hi, hfa, hlas, hpol⟩ := wan_facts i he
  obtain ⟨n, rm, sets, hpol', hd, hout, hel⟩ := wanPol_sound hpol
  obtain ⟨net, path, comms, med, og, hann⟩ := ha
  obtain ⟨attrs, hb, hap'⟩ : ∃ attrs, a.2.bgp = some attrs ∧ attrs.asPath = path :=
    ⟨_, by rw [hann]; rfl, rfl⟩
  have hpath' : path = pathOf [] asns := by
    rw [hann] at hpath; simpa [pathOf, Route.asPath, announcement] using hpath
  have hrun := run_of_outcome (c := network.routers[i].config) (r := a.2)
    (gvWan_sound hf hi hfa (hap ▸ hp) hdown hext hw
      (by rw [hann]; simp [Route.asPath, announcement, hpath'])) hout
  have hloop : Bgp.AsPath.containsAs attrs.asPath e.2.localAs = false := by
    rw [hap', hpath', pathOf, List.nil_append, containsAs_single]
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    refine ⟨by omega, ?_⟩
    simp only [List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq]
    intro x hx hxe
    have := (hw x hx).2
    omega
  have hnh : a.2.nextHopIp? = some a.1 := by rw [hann]; rfl
  rw [import_eq hfmt hb hloop hnh hpol' hrun hd] at hz
  simp only [Option.isSome_some, ite_true, Except.ok.injEq, Option.some.injEq, outRoute] at hz
  subst hz
  have hfr := outR_frame a.2 sets (importBase e.2 a.2 attrs a.1)
  have hbasp : (importBase e.2 a.2 attrs a.1).asPath = a.2.asPath := by
    simp [importBase, Route.asPath, hb]
  have hzas : (outR a.2 sets (importBase e.2 a.2 attrs a.1)).asPath = a.2.asPath := by
    rw [hfr.2.2.1, hbasp]
  unfold extLast at hel
  split at hel
  · rename_i cs hcs
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hel
    obtain ⟨⟨hce, hcne⟩, hcna⟩ := hel
    have hzc := outR_comms a.2 sets (importBase e.2 a.2 attrs a.1) rfl
    rw [hcs] at hzc
    have hcomm : ∀ x, x ∈ (communitiesOf (outR a.2 sets (importBase e.2 a.2 attrs a.1))).toArray ↔
        x ∈ (communitiesOf a.2).toArray ∨ x ∈ cs := by
      intro x
      show x ∈ (outR a.2 sets (importBase e.2 a.2 attrs a.1)).communities.toArray ↔ _
      rw [hzc, mem_unionComms]; rfl
    refine ⟨⟨?_, ?_⟩, ⟨[], asns, ?_, by simp, hw⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [contains_iff, hcomm]; exact Or.inr (Array.contains_iff_mem.mp hce)
    · intro u h1 h8; unfold InClass; rw [hzas]; exact hcls u h1 h8
    · rw [hzas]; exact hpath
    · unfold Route.isBgpRoute; rw [hfr.2.2.2.2.2, hfr.2.2.2.2.1]
      simp [importBase, hann, announcement]
    · rw [hfr.2.2.2.1]; simp [importBase, hann, announcement]
    · cases h : (communitiesOf (outR a.2 sets (importBase e.2 a.2 attrs a.1))).contains Bgp.noExport
      · rfl
      · rw [contains_iff, hcomm] at h
        rcases h with h | h
        · rw [← contains_iff] at h; rw [h] at hnoexp; cases hnoexp
        · rw [Array.contains_iff_mem.mpr h] at hcne; cases hcne
    · cases h : (communitiesOf (outR a.2 sets (importBase e.2 a.2 attrs a.1))).contains Bgp.noAdvertise
      · rfl
      · rw [contains_iff, hcomm] at h
        rcases h with h | h
        · rw [← contains_iff] at h; rw [h] at hnoadv; cases hnoadv
        · rw [Array.contains_iff_mem.mpr h] at hcna; cases hcna
    · intro hnc; exact absurd (core_of_peer i he) hnc
  · cases hel

end FatTree.Paths.K4.Trial
