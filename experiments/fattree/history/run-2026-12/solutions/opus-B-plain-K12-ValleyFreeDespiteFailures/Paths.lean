import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Walks

/-!
# AS paths as walks of locations
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model

attribute [local irreducible] FatTree.Plain.K12.network FatTree.Plain.K12.snapshot

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {l' : List β},
    l.mapM f = some l' →
      (∀ a ∈ l, ∃ b ∈ l', f a = some b) ∧ (∀ b ∈ l', ∃ a ∈ l, f a = some b) ∧
        l'.length = l.length
  | [], l', h => by simp at h; subst h; simp
  | a :: l, l', h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := mapM_some hbs
    refine ⟨?_, ?_, by simp [h3]⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨b, List.mem_cons_self, hb⟩
      · obtain ⟨y, hy, hfy⟩ := h1 x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨a, List.mem_cons_self, hb⟩
      · obtain ⟨x, hx, hfx⟩ := h2 y hy
        exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem mapM_snoc {α β : Type} {f : α → Option β} : ∀ (l : List α) (a : α) {bs : List β} {b : β},
    l.mapM f = some bs → f a = some b → (l ++ [a]).mapM f = some (bs ++ [b])
  | [], a, bs, b, h, hb => by simp at h; subst h; simp [hb]
  | x :: l, a, bs, b, h, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨c, hc, cs, hcs, rfl⟩ := h
    have := mapM_snoc l a hcs hb
    simp [List.mapM_cons, hc, this]

theorem mapM_map {α β γ : Type} {f : α → Option β} {g : β → γ} : ∀ (l : List α),
    l.mapM (fun a => (f a).map g) = (l.mapM f).map (List.map g)
  | [] => by simp
  | a :: l => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def]
    rw [mapM_map l]
    cases f a <;> cases l.mapM f <;> simp

theorem findSome?_map {α β γ : Type} {f : α → Option β} {g : β → γ} : ∀ (l : List α),
    l.findSome? (fun a => (f a).map g) = (l.findSome? f).map g
  | [] => by simp
  | a :: l => by
    simp only [List.findSome?_cons]
    cases h : f a <;> simp [findSome?_map l]

theorem asOf_o : FatTree.asOf network o = some asO := by native_decide

theorem asLoc_O {a : Nat} (h : asLoc a = some .O) : a = asO := by
  obtain ⟨i, hi, hl⟩ := asLoc_spec h
  have : i = o := Fin.ext (locOf_O hl)
  subst this
  rw [asOf_o] at hi
  exact (Option.some.inj hi).symm

theorem segLoc_single (a : Nat) : segLoc (AsSet.single a) = asLoc a := by
  simp [segLoc, AsSet.single]

theorem segLoc_some {s : AsSet} {x : Loc} (h : segLoc s = some x) :
    ∃ a, s.asns.toList = [a] ∧ s.confederation = false ∧ asLoc a = some x := by
  unfold segLoc at h
  split at h
  · rename_i a ha hc
    exact ⟨a, ha, hc, h⟩
  · cases h

theorem pathLocs_prepend {P : AsPath} {ls : List Loc} {a : Nat} {x : Loc}
    (hP : pathLocs P = some ls) (ha : asLoc a = some x) :
    pathLocs (#[AsSet.single a] ++ P) = some (ls ++ [x]) := by
  unfold pathLocs at hP ⊢
  have : (#[AsSet.single a] ++ P).toList.reverse = P.toList.reverse ++ [AsSet.single a] := by
    simp
  rw [this]
  exact mapM_snoc _ _ hP (by rw [segLoc_single]; exact ha)

theorem pathLocs_empty : pathLocs #[] = some [] := by simp [pathLocs]

theorem pathLocs_length {P : AsPath} {ls : List Loc} (hP : pathLocs P = some ls) :
    P.length = ls.length := by
  obtain ⟨h1, _, h3⟩ := mapM_some hP
  unfold AsPath.length
  rw [h3, List.length_reverse, Array.length_toList]
  congr 1
  apply Array.filter_eq_self.mpr
  intro s hs
  obtain ⟨x, _, hx⟩ := h1 s (by simpa using hs)
  obtain ⟨a, _, hc, _⟩ := segLoc_some hx
  simp [hc]

theorem pathLocs_contains {P : AsPath} {ls : List Loc} (hP : pathLocs P = some ls) {a : Nat}
    (h : Bgp.AsPath.containsAs P a = true) : ∃ x ∈ ls, asLoc a = some x := by
  obtain ⟨h1, _, _⟩ := mapM_some hP
  unfold Bgp.AsPath.containsAs at h
  obtain ⟨s, hs, hsa⟩ := Array.any_eq_true'.mp h
  obtain ⟨x, hx, hsx⟩ := h1 s (by simpa using hs)
  obtain ⟨b, hb, _, hbx⟩ := segLoc_some hsx
  have : a = b := by
    unfold Bgp.AsSet.contains at hsa
    have := Array.contains_iff_mem.mp hsa
    rw [← Array.mem_toList_iff, hb] at this
    simpa using this
  subst this
  exact ⟨x, hx, hbx⟩

theorem pathLocs_O {P : AsPath} {ls : List Loc} (hP : pathLocs P = some ls) (hO : Loc.O ∈ ls) :
    Bgp.AsPath.containsAs P asO = true := by
  obtain ⟨_, h2, _⟩ := mapM_some hP
  obtain ⟨s, hs, hsx⟩ := h2 .O hO
  obtain ⟨b, hb, _, hbx⟩ := segLoc_some hsx
  have := asLoc_O hbx
  subst this
  unfold Bgp.AsPath.containsAs
  refine Array.any_eq_true'.mpr ⟨s, by simpa using hs, ?_⟩
  unfold Bgp.AsSet.contains
  refine Array.contains_iff_mem.mpr ?_
  rw [← Array.mem_toList_iff, hb]
  simp

theorem tierOfAs_eq (a : Nat) : FatTree.tierOfAs network a = (asLoc a).map Loc.tier := by
  unfold FatTree.tierOfAs asLoc
  rw [← findSome?_map]
  congr 1
  funext i
  split
  · simp only [Option.map_some]
    exact (facts i).tier
  · rfl

theorem pathTiers_eq (i : Fin network.size) (r : Route) :
    FatTree.pathTiers network i r =
      (pathLocs r.asPath).map fun ls => (ls ++ [locOf i]).map Loc.tier := by
  unfold FatTree.pathTiers pathLocs
  have ht : FatTree.tier (FatTree.hostOf network i) = some (locOf i).tier := (facts i).tier
  calc _ = (do
        let ts ← r.asPath.toList.reverse.mapM (fun s : AsSet => (segLoc s).map Loc.tier)
        let t ← FatTree.tier (FatTree.hostOf network i)
        pure (ts ++ [t])) := by
          congr 2
          funext s
          simp only [segLoc]
          generalize s.asns.toList = l
          generalize s.confederation = c
          rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> cases c <;> simp [tierOfAs_eq]
    _ = _ := by
      rw [mapM_map, ht]
      cases r.asPath.toList.reverse.mapM segLoc <;> simp

end FatTree.Plain.K12.Sol
