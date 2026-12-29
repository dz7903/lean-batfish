import experiments.fattree.runs.trial.Spec

/-!
# Closed facts for the proof (4 pods)

`ReachSpec.eventuallyStable` (through `PrefixProof` and its CB-graph), from the interfaces of
`Spec` and the solver's conditions of `Links`.
-/

namespace FatTree.Paths.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged FatTree.Paths.K4.Trial

namespace Trial

theorem net_eq : network = Network.ofSnapshot spec.snapshot := by with_unfolding_all rfl

theorem net_ok : spec.netOk network = true := by native_decide

theorem reach_ok : spec.reachOk network 2 (fun i => tierOf i == .edge) = true := by native_decide

theorem base_ok : network.baseIn fabricBlocks = true := by native_decide

theorem fabric_ok : fabricList.linesIn fabricBlocks = true := by native_decide

theorem tiers_ok : ∀ i : Fin network.size,
    (tierOf i.val = .core → tier (hostOf network i) = some 2) ∧
    (tier (hostOf network i) = some 0 → tierOf i.val = .edge) := by
  native_decide

theorem extC_eq : extC = externalTag := by decide

theorem downC_eq : downC = downTag := by decide

theorem itf_bgp : ∀ i r, spec.I i r → r.isBgpRoute = true ∧ r.nonRouting = false := by
  rintro ⟨tier, t⟩ r h
  cases tier <;> simp only [spec, Itf.I] at h <;> obtain ⟨hg, hn, hb⟩ := h <;>
    exact ⟨isBgp_of hg hb, hn⟩

theorem p1 : parsesTo (classRegex 1) cls1 = true := by native_decide
theorem p2 : parsesTo (classRegex 2) cls2 = true := by native_decide
theorem p3 : parsesTo (classRegex 3) cls3 = true := by native_decide
theorem p4 : parsesTo (classRegex 4) cls4 = true := by native_decide
theorem p5 : parsesTo (classRegex 5) cls5 = true := by native_decide
theorem p6 : parsesTo (classRegex 6) cls6 = true := by native_decide
theorem p7 : parsesTo (classRegex 7) cls7 = true := by native_decide
theorem p8 : parsesTo (classRegex 8) cls8 = true := by native_decide

theorem inClass_of {u : Nat} {re : Regex} (hp : parsesTo (classRegex u) re = true) (r : Route) :
    InClass u r ↔ re.find r.asPath.render = true := by
  unfold InClass
  rw [regexFind_of_parsesTo hp]
  generalize re.find r.asPath.render = b
  exact ⟨fun h => Except.ok.inj h, fun h => h ▸ rfl⟩

theorem bool_of_iff {b : Bool} {u t : Nat} (h : b = true ↔ u = t) : b = (t == u) := by
  cases b
  · have : u ≠ t := fun e => Bool.false_ne_true (h.mpr e)
    exact (beq_eq_false_iff_ne.mpr (Ne.symm this)).symm
  · exact (beq_iff_eq.mpr (h.mp rfl).symm).symm

theorem iff_of_bool {b : Bool} {u t : Nat} (h : b = (t == u)) : b = true ↔ u = t := by
  subst h
  exact ⟨fun e => (beq_iff_eq.mp e).symm, fun e => beq_iff_eq.mpr e.symm⟩

theorem classOnly_iff (t : Nat) (r : Route) : ClassOnly t r.asPath.render ↔ OfClass t r := by
  constructor
  · intro h u h1 h8
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := h
    have : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (inClass_of p1 r).trans (iff_of_bool c1)
    · exact (inClass_of p2 r).trans (iff_of_bool c2)
    · exact (inClass_of p3 r).trans (iff_of_bool c3)
    · exact (inClass_of p4 r).trans (iff_of_bool c4)
    · exact (inClass_of p5 r).trans (iff_of_bool c5)
    · exact (inClass_of p6 r).trans (iff_of_bool c6)
    · exact (inClass_of p7 r).trans (iff_of_bool c7)
    · exact (inClass_of p8 r).trans (iff_of_bool c8)
  · intro h
    exact ⟨bool_of_iff ((inClass_of p1 r).symm.trans (h 1 (by omega) (by omega))),
      bool_of_iff ((inClass_of p2 r).symm.trans (h 2 (by omega) (by omega))),
      bool_of_iff ((inClass_of p3 r).symm.trans (h 3 (by omega) (by omega))),
      bool_of_iff ((inClass_of p4 r).symm.trans (h 4 (by omega) (by omega))),
      bool_of_iff ((inClass_of p5 r).symm.trans (h 5 (by omega) (by omega))),
      bool_of_iff ((inClass_of p6 r).symm.trans (h 6 (by omega) (by omega))),
      bool_of_iff ((inClass_of p7 r).symm.trans (h 7 (by omega) (by omega))),
      bool_of_iff ((inClass_of p8 r).symm.trans (h 8 (by omega) (by omega)))⟩


end Trial

end FatTree.Paths.K4
