import experiments.fattree.runs.trial.Facts
import Crush.Frontend.Tactic

/-!
# From the rendering of a selected path to its tiers

The interfaces describe AS paths by their rendering. An edge router's converged route has a
rendering among finitely many strings (`reC_strings`, `reEp_strings`, by the solver); a path
renders as one of them only if it is that path of single ASes (`render_inj`); and each of these
paths climbs the tiers and then descends (`tiers_ok`).
-/

namespace FatTree.Plain.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

def strs2 : List String := ["4200000100 4200000200", "4200000101 4200000200"]

def strs4 : List String := ["4200001100 4200100000 4200000100 4200000200", "4200001100 4200100000 4200000101 4200000200", "4200001100 4200100001 4200000100 4200000200", "4200001100 4200100001 4200000101 4200000200", "4200001100 4200100002 4200000100 4200000200", "4200001100 4200100002 4200000101 4200000200", "4200001100 4200100003 4200000100 4200000200", "4200001100 4200100003 4200000101 4200000200", "4200001101 4200100000 4200000100 4200000200", "4200001101 4200100000 4200000101 4200000200", "4200001101 4200100001 4200000100 4200000200", "4200001101 4200100001 4200000101 4200000200", "4200001101 4200100002 4200000100 4200000200", "4200001101 4200100002 4200000101 4200000200", "4200001101 4200100003 4200000100 4200000200", "4200001101 4200100003 4200000101 4200000200", "4200002100 4200100000 4200000100 4200000200", "4200002100 4200100000 4200000101 4200000200", "4200002100 4200100001 4200000100 4200000200", "4200002100 4200100001 4200000101 4200000200", "4200002100 4200100002 4200000100 4200000200", "4200002100 4200100002 4200000101 4200000200", "4200002100 4200100003 4200000100 4200000200", "4200002100 4200100003 4200000101 4200000200", "4200002101 4200100000 4200000100 4200000200", "4200002101 4200100000 4200000101 4200000200", "4200002101 4200100001 4200000100 4200000200", "4200002101 4200100001 4200000101 4200000200", "4200002101 4200100002 4200000100 4200000200", "4200002101 4200100002 4200000101 4200000200", "4200002101 4200100003 4200000100 4200000200", "4200002101 4200100003 4200000101 4200000200", "4200003100 4200100000 4200000100 4200000200", "4200003100 4200100000 4200000101 4200000200", "4200003100 4200100001 4200000100 4200000200", "4200003100 4200100001 4200000101 4200000200", "4200003100 4200100002 4200000100 4200000200", "4200003100 4200100002 4200000101 4200000200", "4200003100 4200100003 4200000100 4200000200", "4200003100 4200100003 4200000101 4200000200", "4200003101 4200100000 4200000100 4200000200", "4200003101 4200100000 4200000101 4200000200", "4200003101 4200100001 4200000100 4200000200", "4200003101 4200100001 4200000101 4200000200", "4200003101 4200100002 4200000100 4200000200", "4200003101 4200100002 4200000101 4200000200", "4200003101 4200100003 4200000100 4200000200", "4200003101 4200100003 4200000101 4200000200"]

theorem reC_strings (s : String) (hp : Plain s) (h : reC.find s = true) : s ∈ strs2 := by
  have : s = "4200000100 4200000200" ∨ s = "4200000101 4200000200" := by crush
  simp only [strs2, List.mem_cons, List.not_mem_nil, or_false]
  exact this

set_option maxHeartbeats 1000000 in
theorem reEp_strings (s : String) (hp : Plain s) (h : reEp.find s = true) : s ∈ strs4 := by
  have : s = "4200001100 4200100000 4200000100 4200000200" ∨
    s = "4200001100 4200100000 4200000101 4200000200" ∨
    s = "4200001100 4200100001 4200000100 4200000200" ∨
    s = "4200001100 4200100001 4200000101 4200000200" ∨
    s = "4200001100 4200100002 4200000100 4200000200" ∨
    s = "4200001100 4200100002 4200000101 4200000200" ∨
    s = "4200001100 4200100003 4200000100 4200000200" ∨
    s = "4200001100 4200100003 4200000101 4200000200" ∨
    s = "4200001101 4200100000 4200000100 4200000200" ∨
    s = "4200001101 4200100000 4200000101 4200000200" ∨
    s = "4200001101 4200100001 4200000100 4200000200" ∨
    s = "4200001101 4200100001 4200000101 4200000200" ∨
    s = "4200001101 4200100002 4200000100 4200000200" ∨
    s = "4200001101 4200100002 4200000101 4200000200" ∨
    s = "4200001101 4200100003 4200000100 4200000200" ∨
    s = "4200001101 4200100003 4200000101 4200000200" ∨
    s = "4200002100 4200100000 4200000100 4200000200" ∨
    s = "4200002100 4200100000 4200000101 4200000200" ∨
    s = "4200002100 4200100001 4200000100 4200000200" ∨
    s = "4200002100 4200100001 4200000101 4200000200" ∨
    s = "4200002100 4200100002 4200000100 4200000200" ∨
    s = "4200002100 4200100002 4200000101 4200000200" ∨
    s = "4200002100 4200100003 4200000100 4200000200" ∨
    s = "4200002100 4200100003 4200000101 4200000200" ∨
    s = "4200002101 4200100000 4200000100 4200000200" ∨
    s = "4200002101 4200100000 4200000101 4200000200" ∨
    s = "4200002101 4200100001 4200000100 4200000200" ∨
    s = "4200002101 4200100001 4200000101 4200000200" ∨
    s = "4200002101 4200100002 4200000100 4200000200" ∨
    s = "4200002101 4200100002 4200000101 4200000200" ∨
    s = "4200002101 4200100003 4200000100 4200000200" ∨
    s = "4200002101 4200100003 4200000101 4200000200" ∨
    s = "4200003100 4200100000 4200000100 4200000200" ∨
    s = "4200003100 4200100000 4200000101 4200000200" ∨
    s = "4200003100 4200100001 4200000100 4200000200" ∨
    s = "4200003100 4200100001 4200000101 4200000200" ∨
    s = "4200003100 4200100002 4200000100 4200000200" ∨
    s = "4200003100 4200100002 4200000101 4200000200" ∨
    s = "4200003100 4200100003 4200000100 4200000200" ∨
    s = "4200003100 4200100003 4200000101 4200000200" ∨
    s = "4200003101 4200100000 4200000100 4200000200" ∨
    s = "4200003101 4200100000 4200000101 4200000200" ∨
    s = "4200003101 4200100001 4200000100 4200000200" ∨
    s = "4200003101 4200100001 4200000101 4200000200" ∨
    s = "4200003101 4200100002 4200000100 4200000200" ∨
    s = "4200003101 4200100002 4200000101 4200000200" ∨
    s = "4200003101 4200100003 4200000100 4200000200" ∨
    s = "4200003101 4200100003 4200000101 4200000200" := by
    crush
  simp only [strs4, List.mem_cons, List.not_mem_nil, or_false]
  exact this

/-! ## A rendering made of single ASes determines the path -/

/-- A string without spaces. -/
def NoSp (s : String) : Prop := ' ' ∉ s.toList

theorem noSp_append {a b : String} (ha : NoSp a) (hb : NoSp b) : NoSp (a ++ b) := by
  intro h
  rw [String.toList_append, List.mem_append] at h
  exact h.elim ha hb

theorem noSp_intercalate {sep : String} (hsep : NoSp sep) :
    ∀ {l : List String}, (∀ x ∈ l, NoSp x) → NoSp (sep.intercalate l)
  | [], _ => by intro h; simp at h
  | [x], h => by simpa using h x (by simp)
  | x :: y :: l, h => by
    rw [String.intercalate_cons_cons]
    exact noSp_append (noSp_append (h x (by simp)) hsep)
      (noSp_intercalate hsep (fun z hz => h z (List.mem_cons_of_mem _ hz)))

theorem digit_of_repr {n : Nat} {c : Char} (hc : c ∈ (toString n).toList) : c.isDigit = true := by
  have hc' : c ∈ (Nat.repr n).toList := hc
  rw [Nat.toList_repr] at hc'
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc'

theorem noSp_repr (n : Nat) : NoSp (toString n) := by
  intro h
  have := digit_of_repr h
  revert this; decide

theorem noSp_lit {s : String} (h : s ∈ [",", "{", "}", "(", ")", "[", "]"]) : NoSp s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold NoSp; decide)

theorem noSp_asSet (s : AsSet) : NoSp s.toString := by
  have hbody : NoSp (",".intercalate (s.asns.toList.map toString)) :=
    noSp_intercalate (noSp_lit (by simp)) (by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨n, _, rfl⟩ := hy; exact noSp_repr n)
  unfold AsSet.toString
  split
  · exact hbody
  all_goals exact noSp_append (noSp_append (noSp_lit (by simp)) hbody) (noSp_lit (by simp))

theorem asSet_of_toString {s : AsSet} {n : Nat} (h : s.toString = toString n) :
    s = AsSet.single n := by
  have hd : ∀ c ∈ s.toString.toList, c.isDigit = true := fun c hc => digit_of_repr (h ▸ hc)
  obtain ⟨asns, conf⟩ := s
  unfold AsSet.toString at h hd
  split at h
  · rename_i hc hsz
    simp only at hc hsz
    subst hc
    obtain ⟨a, rfl⟩ := Array.size_eq_one_iff.mp hsz
    simp only [List.map_cons, List.map_nil, String.intercalate_singleton] at h
    have : a = n := Nat.repr_injective h
    subst this; rfl
  · exfalso; have := digit_of_repr (n := n) (c := '{') (by rw [← h]; simp); revert this; decide
  · exfalso; have := digit_of_repr (n := n) (c := '(') (by rw [← h]; simp); revert this; decide
  · exfalso; have := digit_of_repr (n := n) (c := '[') (by rw [← h]; simp); revert this; decide

theorem render_toList (p : AsPath) :
    p.render.toList = [' '].intercalate (p.toList.map fun s => s.toString.toList) := by
  simp [AsPath.render, String.toList_intercalate, List.map_map, Function.comp_def]

/-- A path that renders as a path of single ASes is that path. -/
theorem render_inj {p : AsPath} {ns : List Nat} (hne : ns ≠ [])
    (h : p.render = AsPath.render ⟨ns.map AsSet.single⟩) : p = ⟨ns.map AsSet.single⟩ := by
  have hq : AsPath.render ⟨ns.map AsSet.single⟩ ≠ "" := by
    rw [ne_eq, AsPath.render_eq_empty_iff]; cases ns with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  have hp : p.toList ≠ [] := by
    intro he
    apply hq; rw [← h, AsPath.render_eq_empty_iff]
    cases p; simp_all
  have h2 := congrArg String.toList h
  rw [render_toList, render_toList] at h2
  have h3 := congrArg (List.splitOn ' ') h2
  rw [List.splitOn_intercalate _ (by
        intro l hl; simp only [List.mem_map] at hl; obtain ⟨s, _, rfl⟩ := hl; exact noSp_asSet s)
      (by simpa using hp),
    List.splitOn_intercalate _ (by
        intro l hl; simp only [List.mem_map] at hl; obtain ⟨s, _, rfl⟩ := hl; exact noSp_asSet s)
      (by simpa using hne)] at h3
  obtain ⟨l⟩ := p
  simp only [List.map_map] at h3
  congr 1
  clear h h2 hp hq hne
  induction l generalizing ns with
  | nil => cases ns <;> simp_all
  | cons s l ih =>
    cases ns with
    | nil => simp at h3
    | cons n ns =>
      simp only [List.map_cons, List.cons.injEq, Function.comp_apply] at h3
      obtain ⟨h4, h5⟩ := h3
      have : s = AsSet.single n := by
        apply asSet_of_toString
        rw [AsSet.toString_single] at h4
        exact String.toList_inj.mp h4
      subst this
      simp [ih h5]

/-! ## The tiers of the paths -/

/-- The AS numbers written in a string. -/
def nums (s : String) : List Nat := (s.splitOn " ").map String.toNat!

/-- The tiers of the ASes of a path, from the origin. -/
def segTiers (p : AsPath) : Option (List Nat) :=
  p.toList.reverse.mapM fun s =>
    match s.asns.toList, s.confederation with
    | [a], false => FatTree.tierOfAs network a
    | _, _ => none

theorem pathTiers_eq (i : Fin network.size) (r : Route) :
    FatTree.pathTiers network i r = (do
      let ts ← segTiers r.asPath
      let t ← FatTree.tier (FatTree.hostOf network i)
      pure (ts ++ [t])) := rfl

theorem strs2_ok : ∀ s ∈ strs2, nums s ≠ [] ∧ AsPath.render ⟨(nums s).map AsSet.single⟩ = s ∧
    segTiers ⟨(nums s).map AsSet.single⟩ = some [0, 1] := by native_decide

theorem strs4_ok : ∀ s ∈ strs4, nums s ≠ [] ∧ AsPath.render ⟨(nums s).map AsSet.single⟩ = s ∧
    segTiers ⟨(nums s).map AsSet.single⟩ = some [0, 1, 2, 1] := by native_decide

theorem upThenDown_0 : FatTree.UpThenDown [0] := ⟨[0], [], by decide, by decide, by decide⟩
theorem upThenDown_010 : FatTree.UpThenDown [0, 1, 0] := ⟨[0, 1], [0], by decide, by decide, by decide⟩
theorem upThenDown_01210 : FatTree.UpThenDown [0, 1, 2, 1, 0] :=
  ⟨[0, 1, 2], [1, 0], by decide, by decide, by decide⟩

/-- **Valley-free edge routes.** A route at an edge router whose path renders as the empty
string or as one of `strs2` or `strs4` is valley-free. -/
theorem valleyFree_of_render (i : Fin network.size) (hi : FatTree.IsEdge network i) (r : Route)
    (a : BgpAttrs) (hb : r.bgp = some a)
    (h : a.asPath.render = "" ∨ a.asPath.render ∈ strs2 ∨ a.asPath.render ∈ strs4) :
    FatTree.ValleyFree network i r := by
  have hr : r.asPath = a.asPath := by simp [Route.asPath, hb]
  have ht : FatTree.tier (FatTree.hostOf network i) = some 0 := hi
  rcases h with h | h | h
  · rw [AsPath.render_eq_empty_iff] at h
    refine ⟨[0], ?_, upThenDown_0⟩
    rw [pathTiers_eq, hr, h, ht]; rfl
  · obtain ⟨hne, hren, hseg⟩ := strs2_ok _ h
    have hp := render_inj hne hren.symm
    refine ⟨[0, 1, 0], ?_, upThenDown_010⟩
    rw [pathTiers_eq, hr, hp, hseg, ht]; rfl
  · obtain ⟨hne, hren, hseg⟩ := strs4_ok _ h
    have hp := render_inj hne hren.symm
    refine ⟨[0, 1, 2, 1, 0], ?_, upThenDown_01210⟩
    rw [pathTiers_eq, hr, hp, hseg, ht]; rfl

end FatTree.Plain.K4.Trial
