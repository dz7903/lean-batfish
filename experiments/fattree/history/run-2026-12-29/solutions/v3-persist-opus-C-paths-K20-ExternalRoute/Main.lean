import experiments.fattree.runs.trial.Defs

/-!
# From the conditions on links to the theorem

`main` concludes through `ReachSpec.eventuallyStable` (a `PrefixProof`, hence a CB-graph), given the
conditions of every link and import (`Links.table_ok`, proved by the solver). What is left here: the setting
(`Announced`) gives what the imports assume (`M`), the interfaces give the requirement (`ClassOk` is
`OfClass`, through the parsing of `classRegex`), and structural facts by `native_decide` (the network
is plain BGP with the snapshot's configurations, the delivering links reach every edge router from the
cores in two hops, the routers' own routes lie in the fabric's blocks, which routers are cores and edges).
-/

namespace FatTree.Paths.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

theorem pt1 : parsesTo (classRegex 1) re1 = true := by native_decide
theorem pt2 : parsesTo (classRegex 2) re2 = true := by native_decide
theorem pt3 : parsesTo (classRegex 3) re3 = true := by native_decide
theorem pt4 : parsesTo (classRegex 4) re4 = true := by native_decide
theorem pt5 : parsesTo (classRegex 5) re5 = true := by native_decide
theorem pt6 : parsesTo (classRegex 6) re6 = true := by native_decide
theorem pt7 : parsesTo (classRegex 7) re7 = true := by native_decide
theorem pt8 : parsesTo (classRegex 8) re8 = true := by native_decide

theorem inClass_iff {u : Nat} {lit : String} {re : Regex} (hl : classRegex u = lit) (h : parsesTo lit re = true)
    (r : Route) : InClass u r ↔ re.find r.asPath.render = true := by
  unfold InClass
  rw [hl, regexFind_of_parsesTo h]
  simp [pure, Except.pure]

theorem classOk_of_ofClass {t : Nat} {r : Route} (h : OfClass t r) : ClassOk t r := by
  have e : ∀ u, 1 ≤ u → u ≤ 8 → ∀ {lit re}, classRegex u = lit → parsesTo lit re = true →
      re.find r.asPath.render = (t == u) := by
    intro u h1 h8 lit re hl hp
    have := (h u h1 h8).trans (eq_comm)
    rw [inClass_iff hl hp] at this
    cases hb : (t == u) <;> simp_all
  exact ⟨e 1 (by omega) (by omega) rfl pt1,
    e 2 (by omega) (by omega) rfl pt2, e 3 (by omega) (by omega) rfl pt3,
    e 4 (by omega) (by omega) rfl pt4, e 5 (by omega) (by omega) rfl pt5,
    e 6 (by omega) (by omega) rfl pt6, e 7 (by omega) (by omega) rfl pt7,
    e 8 (by omega) (by omega) rfl pt8⟩

theorem ofClass_of_classOk {t : Nat} {r : Route} (h : ClassOk t r) : OfClass t r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  intro u hu1 hu8
  have : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [inClass_iff rfl pt1, h1]; exact ⟨fun h => by simp at h; omega, fun h => by simp; omega⟩
  · rw [inClass_iff rfl pt2, h2]; exact ⟨fun h => by simp at h; omega, fun h => by simp; omega⟩
  · rw [inClass_iff rfl pt3, h3]; exact ⟨fun h => by simp at h; omega, fun h => by simp; omega⟩
  · rw [inClass_iff rfl pt4, h4]; exact ⟨fun h => by simp at h; omega, fun h => by simp; omega⟩
  · rw [inClass_iff rfl pt5, h5]; exact ⟨fun h => by simp at h; omega, fun h => by simp; omega⟩
  · rw [inClass_iff rfl pt6, h6]; exact ⟨fun h => by simp at h; omega, fun h => by simp; omega⟩
  · rw [inClass_iff rfl pt7, h7]; exact ⟨fun h => by simp at h; omega, fun h => by simp; omega⟩
  · rw [inClass_iff rfl pt8, h8]; exact ⟨fun h => by simp at h; omega, fun h => by simp; omega⟩

theorem common_of_I {k t : Nat} {r : Route} (h : I (k, t) r) : Common t r := by
  unfold I at h
  split at h <;> simp_all

theorem wanPath_of {asns : List Nat} (h : ∀ a ∈ asns, 0 < a ∧ a < 4200000000) :
    InRe (AsPath.render ((64500 :: asns).map AsSet.single).toArray) wanPath.lang :=
  inRe_path (inRe_literal (by decide)) fun b hb => inRe_lessThan (h b hb).1 (h b hb).2

theorem hN : network = Network.ofSnapshot spec.snapshot := rfl
theorem hnet : spec.netOk network = true := by native_decide
theorem hreach : spec.reachOk network 2 (fun i => tierOf i == 0) = true := by native_decide
theorem hbaseIn : network.baseIn fabricBlocks = true := by native_decide
theorem hroots : ∀ i : Fin network.size, spec.roots i.val = true → tier (hostOf network i) = some 2 := by native_decide
theorem hedges : ∀ i : Fin network.size, tier (hostOf network i) = some 0 → (tierOf i.val == 0) = true := by native_decide

attribute [local irreducible] tierOf in
theorem main (hvc : ∀ l ∈ (spec.table network).links, (spec.table network).Vc l)
    (p : Prefix) (hp : External p) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    network.system.EventuallyStable (Announced network p t) network.init
      (External.Requirement network p t) := by
  have hc : t ∈ spec.cases := by
    simp only [spec, List.mem_cons, List.not_mem_nil]; omega
  refine ReachSpec.eventuallyStable hN hnet hvc ?hI hc (Network.base_ne hbaseIn hp) ?hnh ?hadm ?hroot
    hreach _ ?hφ
  · intro i r h
    have := common_of_I (k := i.1) (t := i.2) h
    exact ⟨this.1, this.2.1⟩
  · intro i x hx a ha
    obtain ⟨n, ap, cs, med, o, he⟩ := hx.1 a ha
    rw [he]; rfl
  · intro i x hx a ha hn
    obtain ⟨n, ap, cs, med, o, he⟩ := hx.1 a ha
    obtain ⟨hcls, ⟨asns, hpath, hasns⟩, hd, hext, hne, hna⟩ := hx.2.1 a ha hn
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hd, hext, hne, hna, classOk_of_ofClass hcls, ?_⟩
    · rw [he]; rfl
    · rw [he]; rfl
    all_goals try (rw [hn]; exact hp _ (by simp only [fabricBlocks, List.mem_cons, true_or, or_true]))
    · skip
      rw [hpath]
      exact wanPath_of hasns
  · intro i x hi hx
    exact hx.2.2 (hroots i hi)
  · intro X hsel hall
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · obtain ⟨r, hr, hrn⟩ := hsel i (hedges i hi)
      exact ⟨r, hr, hrn⟩
    · obtain ⟨hr1, hr2⟩ := hr
      have h := hall i r hr1 hr2
      have := common_of_I (k := tierOf i.val) (t := t) h.1
      exact ⟨this.2.2.1, ofClass_of_classOk this.2.2.2.2.2⟩

end FatTree.Paths.K20.Sol
