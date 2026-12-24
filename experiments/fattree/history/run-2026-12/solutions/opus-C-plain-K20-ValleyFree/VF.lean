import experiments.fattree.runs.trial.VfVcs

/-!
# Valley-free paths from the regexes of shortest paths

A route whose AS path has the length of a shortest path at an edge router and whose rendering
matches the shortest paths' regex (`reE0`, `reEP`) is valley-free: its segments are single ASes
(the rendering has no bracket), and the classes of the ASes, read off the rendering by the
solver (`VfVcs.lean`), have the tiers edge, aggregation, (core, aggregation,) edge.
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Smt

/-- A rendering without brackets has single ASes as segments. -/
theorem bare_of (p : AsPath)
    (hno : ∀ a b c, (c = "{" ∨ c = "(" ∨ c = "[") → p.render ≠ a ++ c ++ b) :
    ∀ seg ∈ p.toList, seg.confederation = false ∧ seg.asns.size = 1 := by
  intro seg hseg
  obtain ⟨pre, post, he, _, _⟩ := String.intercalate_split (sep := " ")
    (List.mem_map_of_mem (f := toString) hseg)
  have hr : p.render = pre ++ seg.toString ++ post := he
  unfold AsSet.toString at hr
  split at hr
  · rename_i hc hs; exact ⟨hc, hs⟩
  · exact absurd (by rw [hr]; simp [String.append_assoc])
      (hno pre (",".intercalate (seg.asns.toList.map toString) ++ "}" ++ post) "{" (Or.inl rfl))
  · exact absurd (by rw [hr]; simp [String.append_assoc])
      (hno pre (",".intercalate (seg.asns.toList.map toString) ++ ")" ++ post) "(" (Or.inr (Or.inl rfl)))
  · exact absurd (by rw [hr]; simp [String.append_assoc])
      (hno pre (",".intercalate (seg.asns.toList.map toString) ++ "]" ++ post) "[" (Or.inr (Or.inr rfl)))

theorem seg_single {s : AsSet} (hc : s.confederation = false) (hs : s.asns.size = 1) :
    ∃ a, s = AsSet.single a := by
  obtain ⟨asns, conf⟩ := s
  simp only at hc hs
  subst hc
  obtain ⟨a, rfl⟩ := Array.size_eq_one_iff.mp hs
  exact ⟨a, rfl⟩

/-- A path of `k` single ASes. -/
theorem singles_of (p : AsPath) (hb : ∀ seg ∈ p.toList, seg.confederation = false ∧ seg.asns.size = 1) :
    (∀ seg ∈ p.toList, ∃ a, seg = AsSet.single a) ∧ p.toList.length = p.length := by
  refine ⟨fun seg hs => seg_single (hb seg hs).1 (hb seg hs).2, ?_⟩
  unfold AsPath.length
  rw [Array.filter_eq_self.mpr (fun s hs => by simp [(hb s (Array.mem_toList_iff.mpr hs)).1]),
    Array.length_toList]

theorem render2 (a1 a2 : Nat) :
    AsPath.render #[AsSet.single a1, AsSet.single a2] = toString a1 ++ " " ++ toString a2 := by
  simp [AsPath.render, AsSet.toString_single]

theorem render4 (a1 a2 a3 a4 : Nat) :
    AsPath.render #[AsSet.single a1, AsSet.single a2, AsSet.single a3, AsSet.single a4] =
      toString a1 ++ " " ++ (toString a2 ++ " " ++ (toString a3 ++ " " ++ toString a4)) := by
  simp [AsPath.render, AsSet.toString_single, String.append_assoc]

theorem plain_sp (a : Nat) (t : String) (h : Plain t) : Plain (toString a ++ " " ++ t) :=
  plain_append (plain_append (plain_repr a) (by intro c hc; simp at hc; subst hc; decide)) h

section
variable (N : LeanBatfish.Model.Network) (i : Fin N.size)

theorem tier_of_bounds0 (h1 : ∀ k < 10, FatTree.tierOfAs N (4200000100 + k) = some 1) {a : Nat}
    (ha : 4200000100 ≤ a ∧ a ≤ 4200000109) : FatTree.tierOfAs N a = some 1 := by
  have := h1 (a - 4200000100) (by omega)
  rwa [show 4200000100 + (a - 4200000100) = a by omega] at this

theorem tier_of_boundsC (h2 : ∀ c < 100, FatTree.tierOfAs N (4200100000 + c) = some 2) {a : Nat}
    (ha : 4200100000 ≤ a ∧ a ≤ 4200100099) : FatTree.tierOfAs N a = some 2 := by
  have := h2 (a - 4200100000) (by omega)
  rwa [show 4200100000 + (a - 4200100000) = a by omega] at this

theorem tier_of_boundsP (h3 : ∀ p < 20, ∀ k < 10, FatTree.tierOfAs N (4200000100 + 1000 * p + k) = some 1)
    {a : Nat} (ha : 4200001100 ≤ a ∧ a ≤ 4200019109 ∧ (a - 4200000100) % 1000 < 10) :
    FatTree.tierOfAs N a = some 1 := by
  have := h3 ((a - 4200000100) / 1000) (by omega) ((a - 4200000100) % 1000) ha.2.2
  rwa [show 4200000100 + 1000 * ((a - 4200000100) / 1000) + (a - 4200000100) % 1000 = a by omega]
    at this

theorem origin_eq {a : Nat} (h : toString a = "4200000200") : a = 4200000200 :=
  Nat.repr_inj.mp (h.trans (by rfl))

/-- The route of an edge router of pod 0 (other than `edge0_0`). -/
theorem vf_e0 (hi : FatTree.tier (FatTree.hostOf N i) = some 0)
    (h0 : FatTree.tierOfAs N 4200000200 = some 0)
    (h1 : ∀ k < 10, FatTree.tierOfAs N (4200000100 + k) = some 1)
    (r : Route) (hlen : r.asPath.length = 2) (hre : Regex.find reE0 r.asPath.render = true) :
    FatTree.ValleyFree N i r := by
  have hb := bare_of r.asPath (fun a b c hc he =>
    nobr_e0 _ a b c (AsPath.plain_render _) hc he hre)
  obtain ⟨hs, hl⟩ := singles_of r.asPath hb
  rw [hlen] at hl
  generalize hpath : r.asPath = P at hs hl hre
  obtain ⟨l⟩ := P
  simp only [] at hs hl
  match l, hs, hl with
  | [s1, s2], hs, _ =>
    obtain ⟨a1, rfl⟩ := hs s1 (by simp)
    obtain ⟨a2, rfl⟩ := hs s2 (by simp)
    rw [render2] at hre
    obtain ⟨hc1, h2⟩ := peel_e0 _ _ (plain_repr a1) (plain_repr a2)
      (plain_sp a1 _ (plain_repr a2)) (nospace a1) hre
    have ha2 := origin_eq h2
    subst ha2
    have ht1 := tier_of_bounds0 N h1 (num_ag0 a1 hc1)
    refine ⟨[0, 1, 0], ?_, [0, 1], [0], rfl, by decide, by decide⟩
    simp [FatTree.pathTiers, hpath, AsSet.single, h0, ht1, hi]

/-- The route of an edge router of another pod. -/
theorem vf_eP (hi : FatTree.tier (FatTree.hostOf N i) = some 0)
    (h0 : FatTree.tierOfAs N 4200000200 = some 0)
    (h1 : ∀ k < 10, FatTree.tierOfAs N (4200000100 + k) = some 1)
    (h2 : ∀ c < 100, FatTree.tierOfAs N (4200100000 + c) = some 2)
    (h3 : ∀ p < 20, ∀ k < 10, FatTree.tierOfAs N (4200000100 + 1000 * p + k) = some 1)
    (r : Route) (hlen : r.asPath.length = 4) (hre : Regex.find reEP r.asPath.render = true) :
    FatTree.ValleyFree N i r := by
  have hb := bare_of r.asPath (fun a b c hc he =>
    nobr_eP _ a b c (AsPath.plain_render _) hc he hre)
  obtain ⟨hs, hl⟩ := singles_of r.asPath hb
  rw [hlen] at hl
  generalize hpath : r.asPath = P at hs hl hre
  obtain ⟨l⟩ := P
  simp only [] at hs hl
  match l, hs, hl with
  | [s1, s2, s3, s4], hs, _ =>
    obtain ⟨a1, rfl⟩ := hs s1 (by simp)
    obtain ⟨a2, rfl⟩ := hs s2 (by simp)
    obtain ⟨a3, rfl⟩ := hs s3 (by simp)
    obtain ⟨a4, rfl⟩ := hs s4 (by simp)
    rw [render4] at hre
    have p34 := plain_sp a3 _ (plain_repr a4)
    have p234 := plain_sp a2 _ p34
    obtain ⟨hc1, hr2⟩ := peel_eP _ _ (plain_repr a1) p234 (plain_sp a1 _ p234) (nospace a1) hre
    obtain ⟨hc2, hr3⟩ := peel_aP _ _ (plain_repr a2) p34 p234 (nospace a2) hr2
    obtain ⟨hc3, h4⟩ := peel_e0 _ _ (plain_repr a3) (plain_repr a4) p34 (nospace a3) hr3
    have ha4 := origin_eq h4
    subst ha4
    have ht1 := tier_of_boundsP N h3 (num_agP a1 hc1)
    have ht2 := tier_of_boundsC N h2 (num_core a2 hc2)
    have ht3 := tier_of_bounds0 N h1 (num_ag0 a3 hc3)
    refine ⟨[0, 1, 2, 1, 0], ?_, [0, 1, 2], [1, 0], rfl, by decide, by decide⟩
    simp [FatTree.pathTiers, hpath, AsSet.single, h0, ht1, ht2, ht3, hi]

/-- The route of `edge0_0`. -/
theorem vf_e00 (hi : FatTree.tier (FatTree.hostOf N i) = some 0) (r : Route)
    (hpath : r.asPath = #[]) : FatTree.ValleyFree N i r := by
  refine ⟨[0], ?_, [0], [], rfl, by decide, by decide⟩
  simp [FatTree.pathTiers, hpath, hi]

end

end FatTree.Plain.K20.Sol
