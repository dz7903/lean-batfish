import experiments.fattree.runs.trial.ParseStr

namespace FatTree.Plain.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-! ## From strings to AS numbers and tiers, by computation -/

/-- A segment that renders as a string of digits is a single AS. -/
theorem seg_single {s : AsSet} {w : String} (hd : w.toList.all Char.isDigit = true)
    (h : s.toString = w) : ∃ a, s = AsSet.single a ∧ toString a = w := by
  obtain ⟨asns, conf⟩ := s
  have bad : ∀ (c : Char) (b : String), c.isDigit = false → (String.singleton c ++ b).toList.all Char.isDigit = true → False := by
    intro c b hc hb
    simp [String.toList_append, hc] at hb
  unfold AsSet.toString at h
  simp only at h
  split at h
  · rename_i _ _ h2
    obtain ⟨a, rfl⟩ := Array.size_eq_one_iff.mp h2
    refine ⟨a, rfl, ?_⟩
    simpa using h
  · subst h
    simp [String.toList_append] at hd
  · subst h
    simp [String.toList_append] at hd
  · subst h
    simp [String.toList_append] at hd

/-- The strings of `ws` are decimal numbers, of ASes of tier `t`. -/
def strTierOk (ws : List String) (t : Nat) : Bool :=
  ws.all fun w => w.toList.all Char.isDigit && (w.toNat?.map (FatTree.tierOfAs network)) == some (some t)

theorem aggr_ok : strTierOk aggrStrs 1 = true := by native_decide
theorem core_ok : strTierOk coreStrs 2 = true := by native_decide
theorem aggr0_ok : strTierOk aggr0Strs 1 = true := by native_decide
theorem e00_ok : strTierOk ["4200000200"] 0 = true := by native_decide

theorem tier_of {ws : List String} {t : Nat} (hok : strTierOk ws t = true) {w : String}
    (hw : w ∈ ws) {s : AsSet} (hs : s.toString = w) :
    ∃ a, s = AsSet.single a ∧ FatTree.tierOfAs network a = some t := by
  have h := List.all_eq_true.mp hok w hw
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨a, rfl, ha⟩ := seg_single h.1 hs
  refine ⟨a, rfl, ?_⟩
  have h2 := h.2
  rw [← ha] at h2
  have : (toString a).toNat? = some a := Nat.toNat?_repr a
  rw [this] at h2
  simpa using h2

theorem length_le_size (p : AsPath) : p.length ≤ p.toList.length := by
  unfold AsPath.length
  rw [Array.length_toList]
  exact Array.size_filter_le

/-- **A shortest path at an edge router of another pod**: an aggregation router, a core, an
aggregation router of pod 0, and `edge0_0`. -/
theorem ep_path (p : AsPath) (hlen : p.length = 4) (hre : Regex.find reEp p.render = true) :
    ∃ a1 a2 a3 a4, p.toList = [AsSet.single a1, AsSet.single a2, AsSet.single a3, AsSet.single a4] ∧
      FatTree.tierOfAs network a1 = some 1 ∧ FatTree.tierOfAs network a2 = some 2 ∧
      FatTree.tierOfAs network a3 = some 1 ∧ FatTree.tierOfAs network a4 = some 0 := by
  have hpl := LeanBatfish.AsPath.plain_render p
  have hr : p.render = " ".intercalate (p.toList.map toString) := rfl
  have hsz := length_le_size p
  rw [hr] at hpl hre
  generalize p.toList = l at *
  rcases l with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, rest⟩⟩⟩⟩⟩
  · simp at hsz; omega
  · simp at hsz; omega
  · simp at hsz; omega
  · simp at hsz; omega
  · simp only [List.map_cons, List.map_nil, String.intercalate_cons_cons,
      String.intercalate_singleton] at hpl hre
    simp only [String.append_assoc] at hpl hre
    obtain ⟨h1, h2, h3, h4⟩ := ep_strings (toString s1) (toString s2) (toString s3) (toString s4)
      (by simpa only [String.append_assoc] using hpl) (by simpa only [String.append_assoc] using hre)
    obtain ⟨a1, rfl, t1⟩ := tier_of aggr_ok h1 rfl
    obtain ⟨a2, rfl, t2⟩ := tier_of core_ok h2 rfl
    obtain ⟨a3, rfl, t3⟩ := tier_of aggr0_ok h3 rfl
    obtain ⟨a4, rfl, t4⟩ := tier_of e00_ok (List.mem_singleton_self _) h4
    exact ⟨a1, a2, a3, a4, rfl, t1, t2, t3, t4⟩
  · exfalso
    simp only [List.map_cons, String.intercalate_cons_cons] at hpl hre
    exact ep_long (toString s1) (toString s2) (toString s3) (toString s4) _
      (by simpa only [String.append_assoc] using hpl) (by simpa only [String.append_assoc] using hre)

/-- **A shortest path at an edge router of pod 0**: an aggregation router of pod 0 and
`edge0_0`. -/
theorem e0_path (p : AsPath) (hlen : p.length = 2) (hre : Regex.find reE0 p.render = true) :
    ∃ a1 a2, p.toList = [AsSet.single a1, AsSet.single a2] ∧
      FatTree.tierOfAs network a1 = some 1 ∧ FatTree.tierOfAs network a2 = some 0 := by
  have hpl := LeanBatfish.AsPath.plain_render p
  have hr : p.render = " ".intercalate (p.toList.map toString) := rfl
  have hsz := length_le_size p
  rw [hr] at hpl hre
  generalize p.toList = l at *
  rcases l with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, rest⟩⟩⟩
  · simp at hsz; omega
  · simp at hsz; omega
  · simp only [List.map_cons, List.map_nil, String.intercalate_cons_cons,
      String.intercalate_singleton] at hpl hre
    obtain ⟨h1, h2⟩ := e0_strings (toString s1) (toString s2) hpl hre
    obtain ⟨a1, rfl, t1⟩ := tier_of aggr0_ok h1 rfl
    obtain ⟨a2, rfl, t2⟩ := tier_of e00_ok (List.mem_singleton_self _) h2
    exact ⟨a1, a2, rfl, t1, t2⟩
  · exfalso
    simp only [List.map_cons, String.intercalate_cons_cons] at hpl hre
    exact e0_long (toString s1) (toString s2) _
      (by simpa only [String.append_assoc] using hpl) (by simpa only [String.append_assoc] using hre)

end FatTree.Plain.K12.Proof
