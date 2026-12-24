import experiments.fattree.runs.trial.Tokens

/-!
# Shortest routes at edge routers are valley-free

From what a converged predicate says of a route's AS path (its length and a regex its rendering
matches), its AS numbers: the solver reads them off the rendering (`Tokens.lean`), and
computation on the topology gives their tiers.
-/

namespace FatTree.Plain.K12.Sol

set_option maxRecDepth 100000
attribute [local irreducible] FatTree.Plain.K12.network

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

theorem asSet_cases (s : AsSet) : (s.confederation = false ∧ s.asns.size = 1) ∨
    ∃ o c body : String, (o = "{" ∨ o = "(" ∨ o = "[") ∧ s.toString = o ++ body ++ c := by
  unfold AsSet.toString
  split
  · rename_i h1 h2; exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨"{", "}", _, Or.inl rfl, rfl⟩
  · exact Or.inr ⟨"(", ")", _, Or.inr (Or.inl rfl), rfl⟩
  · exact Or.inr ⟨"[", "]", _, Or.inr (Or.inr rfl), rfl⟩

theorem segs_single {p : AsPath} {re : Regex} (hnb : NoBrackets re)
    (hre : Regex.find re p.render = true) :
    ∀ s ∈ p.toList, s = AsSet.single (s.asns[0]!) := by
  intro s hs
  obtain ⟨pre, post, hr, -, -⟩ := String.intercalate_split (sep := " ")
    (List.mem_map_of_mem (f := toString) hs)
  have hpl := AsPath.plain_render p
  simp only [AsPath.render] at hre hpl
  rw [hr] at hre hpl
  rcases asSet_cases s with ⟨h1, h2⟩ | ⟨o, c, body, ho, he⟩
  · obtain ⟨asns, conf⟩ := s
    simp only at h1 h2
    subst h1
    obtain ⟨l⟩ := asns
    simp only [List.size_toArray] at h2
    match l, h2 with
    | [x], _ => rfl
  · exfalso
    rw [AsSet.toString_eq, he] at hre hpl
    exact hnb pre (body ++ c ++ post) o ho (by simpa only [String.append_assoc] using hpl)
      (by simpa only [String.append_assoc] using hre)

/-- Their tiers (computation on the topology). -/
theorem tiers_ok : (a0Strs.all fun s => s.toNat?.bind (tierOfAs network) == some 1) &&
    (coreStrs.all fun s => s.toNat?.bind (tierOfAs network) == some 2) &&
    (aggStrs.all fun s => s.toNat?.bind (tierOfAs network) == some 1) &&
    (tierOfAs network 4200000200 == some 0) = true := by
  native_decide

theorem tier_of_mem {l : List String} {t : Nat}
    (h : (l.all fun s => s.toNat?.bind (tierOfAs network) == some t) = true)
    {a : Nat} (ha : toString a ∈ l) : tierOfAs network a = some t := by
  have := List.all_eq_true.mp h _ ha
  simp only [beq_iff_eq] at this
  rwa [show (toString a).toNat? = some a from Nat.toNat?_repr a, Option.bind_some] at this

theorem path_of_single {p : AsPath} (hs : ∀ s ∈ p.toList, s = AsSet.single (s.asns[0]!)) :
    p = (p.toList.map fun s => AsSet.single (s.asns[0]!)).toArray ∧
      p.length = p.size := by
  constructor
  · apply Array.ext'
    simp only
    conv => lhs; rw [← List.map_id p.toList]
    exact List.map_congr_left hs
  · unfold AsPath.length
    congr 1
    apply Array.filter_eq_self.mpr
    intro s hs'
    rw [hs s (Array.mem_toList_iff.mpr hs')]
    rfl

/-- A path whose segments are single ASes, of length 4. -/
theorem path4 {p : AsPath} (hs : ∀ s ∈ p.toList, s = AsSet.single (s.asns[0]!)) (hl : p.length = 4) :
    ∃ a1 a2 a3 a4, p = #[AsSet.single a1, AsSet.single a2, AsSet.single a3, AsSet.single a4] := by
  obtain ⟨hp, hlen⟩ := path_of_single hs
  rw [hlen] at hl
  rw [hp]
  have : p.toList.length = 4 := by simpa using hl
  match h : p.toList, this with
  | [s1, s2, s3, s4], _ => exact ⟨_, _, _, _, rfl⟩

theorem path2 {p : AsPath} (hs : ∀ s ∈ p.toList, s = AsSet.single (s.asns[0]!)) (hl : p.length = 2) :
    ∃ a1 a2, p = #[AsSet.single a1, AsSet.single a2] := by
  obtain ⟨hp, hlen⟩ := path_of_single hs
  rw [hlen] at hl
  rw [hp]
  have : p.toList.length = 2 := by simpa using hl
  match h : p.toList, this with
  | [s1, s2], _ => exact ⟨_, _, rfl⟩

theorem e0_num {a : Nat} (h : toString a = "4200000200") : a = 4200000200 := by
  have h1 := Nat.toNat?_repr a
  have h2 : "4200000200".toNat? = some 4200000200 := by native_decide
  rw [show Nat.repr a = "4200000200" from h, h2] at h1
  exact (Option.some.inj h1).symm

theorem vf_ep {i : Fin network.size} (hi : IsEdge network i) {r : Route} (h : SK .ep r) :
    ValleyFree network i r := by
  obtain ⟨⟨a, hb, -, -, -, -, -, -, -, -, -, -, hre⟩, a', hb', hl⟩ := h
  rw [hb] at hb'; cases hb'
  have hre := hre hl
  obtain ⟨a1, a2, a3, a4, hp⟩ := path4 (segs_single nb_ep hre) hl
  rw [hp] at hre
  simp only [AsPath.render, List.map_cons, List.map_nil, AsSet.toString_eq,
    AsSet.toString_single, String.intercalate_cons_cons, String.intercalate_singleton] at hre
  have hre' : Regex.find reEp (toString a1 ++ " " ++ toString a2 ++ " " ++ toString a3 ++ " " ++
      toString a4) = true := by simpa [String.append_assoc] using hre
  have p1 := plain_repr a1
  have p2 := plain_repr a2
  have p3 := plain_repr a3
  have p4 := plain_repr a4
  have ht := tiers_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
  have h1 := tier_of_mem (by simpa using ht.1.2) (tok_ep1 _ _ _ _ p1 p2 p3 p4 hre')
  have h2 := tier_of_mem (by simpa using ht.1.1.2) (tok_ep2 _ _ _ _ p1 p2 p3 p4 hre')
  have h3 := tier_of_mem (by simpa using ht.1.1.1) (tok_ep3 _ _ _ _ p1 p2 p3 p4 hre')
  have h4 := e0_num (tok_ep4 _ _ _ _ p1 p2 p3 p4 hre')
  have h0 : tierOfAs network 4200000200 = some 0 := of_decide_eq_true ht.2
  subst h4
  refine ⟨[0, 1, 2, 1, 0], ?_, [0, 1, 2], [1, 0], rfl, by decide, by decide⟩
  have he : FatTree.tier (hostOf network i) = some 0 := hi
  simp [pathTiers, Route.asPath, hb, hp, AsSet.single, h1, h2, h3, h0, he]

theorem vf_e0x {i : Fin network.size} (hi : IsEdge network i) {r : Route} (h : SK .e0x r) :
    ValleyFree network i r := by
  obtain ⟨⟨a, hb, -, -, -, -, -, -, -, -, -, -, hre⟩, a', hb', hl⟩ := h
  rw [hb] at hb'; cases hb'
  have hre := hre hl
  obtain ⟨a1, a2, hp⟩ := path2 (segs_single nb_e0x hre) hl
  rw [hp] at hre
  simp only [AsPath.render, List.map_cons, List.map_nil, AsSet.toString_eq,
    AsSet.toString_single, String.intercalate_cons_cons, String.intercalate_singleton] at hre
  have hre' : Regex.find reE0x (toString a1 ++ " " ++ toString a2) = true := by
    simpa [String.append_assoc] using hre
  have p1 := plain_repr a1
  have p2 := plain_repr a2
  have ht := tiers_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
  have h1 := tier_of_mem (by simpa using ht.1.1.1) (tok_e0x1 _ _ p1 p2 hre')
  have h2 := e0_num (tok_e0x2 _ _ p1 p2 hre')
  have h0 : tierOfAs network 4200000200 = some 0 := of_decide_eq_true ht.2
  subst h2
  refine ⟨[0, 1, 0], ?_, [0, 1], [0], rfl, by decide, by decide⟩
  have he : FatTree.tier (hostOf network i) = some 0 := hi
  simp [pathTiers, Route.asPath, hb, hp, AsSet.single, h1, h0, he]

/-- The route `edge0_0` originates: an empty path. -/
theorem vf_e0 {i : Fin network.size} (hi : IsEdge network i) {r : Route}
    (h : ∀ a, r.bgp = some a → a.asPath.render = "") : ValleyFree network i r := by
  have hp : r.asPath = #[] := by
    unfold Route.asPath
    cases hb : r.bgp with
    | none => rfl
    | some a => exact (AsPath.render_eq_empty_iff _).mp (h a hb)
  refine ⟨[0], ?_, [0], [], rfl, by decide, by decide⟩
  have he : FatTree.tier (hostOf network i) = some 0 := hi
  simp [pathTiers, hp, he]

end FatTree.Plain.K12.Sol
