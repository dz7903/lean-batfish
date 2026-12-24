import experiments.fattree.runs.trial.Defs

/-!
# From the rendering of an AS path to its tiers

The interfaces describe AS paths by their rendering and length. The property asks for the tiers
of the ASes of the path. A path whose rendering has no bracket consists of single ASes
(`asPath_singles`), and its rendering is their decimal strings separated by spaces; the solver
then reads, from the regex of the interface, the range each AS is in, and the tiers of the
ASes of each range are computed on the network (`native_decide`, a fact about the topology).
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

theorem asSet_single_or (s : AsSet) :
    (∃ a, s = AsSet.single a) ∨ ∃ c ∈ ["{", "(", "["], ∃ rest, s.toString = c ++ rest := by
  obtain ⟨asns, conf⟩ := s
  by_cases h : conf = false ∧ asns.size = 1
  · left
    obtain ⟨rfl, h⟩ := h
    obtain ⟨l⟩ := asns
    match l, h with
    | [a], _ => exact ⟨a, rfl⟩
  · right
    unfold AsSet.toString
    split
    · simp_all
    all_goals first
      | exact ⟨"{", by simp, _, String.append_assoc ..⟩
      | exact ⟨"(", by simp, _, String.append_assoc ..⟩
      | exact ⟨"[", by simp, _, String.append_assoc ..⟩

theorem list_singles : ∀ (l : List AsSet), (∀ s ∈ l, ∃ a, s = AsSet.single a) →
    ∃ as : List Nat, l = as.map AsSet.single
  | [], _ => ⟨[], rfl⟩
  | s :: l, h => by
    obtain ⟨a, rfl⟩ := h s (by simp)
    obtain ⟨as, has⟩ := list_singles l (fun t ht => h t (by simp [ht]))
    exact ⟨a :: as, by simp [has]⟩

/-- A path is a list of single ASes, or its rendering has a bracket. -/
theorem asPath_singles (p : AsPath) :
    (∃ as : List Nat, p.toList = as.map AsSet.single) ∨
      ∃ pre post, p.render = pre ++ "{" ++ post ∨ p.render = pre ++ "(" ++ post ∨
        p.render = pre ++ "[" ++ post := by
  by_cases h : ∀ s ∈ p.toList, ∃ a, s = AsSet.single a
  · exact Or.inl (list_singles _ h)
  · right
    simp only [Classical.not_forall, not_exists] at h
    obtain ⟨s, hs, hns⟩ := h
    rcases asSet_single_or s with ⟨a, rfl⟩ | ⟨c, hc, rest, hcs⟩
    · exact absurd rfl (hns a)
    obtain ⟨pre, post, he, -, -⟩ := String.intercalate_split (sep := " ")
      (List.mem_map_of_mem (f := toString) hs)
    have hr : p.render = pre ++ c ++ (rest ++ post) := by
      unfold AsPath.render
      rw [he, AsSet.toString_eq, hcs]
      simp [String.append_assoc]
    refine ⟨pre, rest ++ post, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · exact Or.inl hr
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr hr)

/-- The length and rendering of a path of single ASes. -/
theorem singles_length_render {p : AsPath} {as : List Nat} (h : p.toList = as.map AsSet.single) :
    p.length = as.length ∧ p.render = " ".intercalate (as.map toString) := by
  obtain ⟨l⟩ := p
  simp only at h
  subst h
  constructor
  · simp only [AsPath.length]
    rw [show (Array.filter (fun x => !x.confederation) ⟨List.map AsSet.single as⟩) =
      ⟨List.map AsSet.single as⟩ from ?_]
    · simp
    · apply Array.filter_eq_self.mpr
      intro x hx
      simp only [List.mem_toArray, List.mem_map] at hx
      obtain ⟨a, _, rfl⟩ := hx
      rfl
  · simp only [AsPath.render, List.map_map]
    congr 1


/-! ## The tiers of the ASes -/

def AggrAs (a : Nat) : Prop := 4200000100 ≤ a ∧ a ≤ 4200019109 ∧ a % 1000 / 10 = 10
def CoreAs (a : Nat) : Prop := 4200100000 ≤ a ∧ a < 4200100100
def Aggr0As (a : Nat) : Prop := 4200000100 ≤ a ∧ a < 4200000110

theorem tier_aggr_check : (List.range 19010).all (fun k =>
    !((4200000100 + k) % 1000 / 10 == 10) || FatTree.tierOfAs network (4200000100 + k) == some 1) = true := by
  native_decide

theorem tier_core_check : (List.range 100).all (fun k =>
    FatTree.tierOfAs network (4200100000 + k) == some 2) = true := by
  native_decide

theorem tier_origin : FatTree.tierOfAs network 4200000200 = some 0 := by native_decide

theorem tier_aggr {a : Nat} (h : AggrAs a) : FatTree.tierOfAs network a = some 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have := List.all_eq_true.mp tier_aggr_check (a - 4200000100) (List.mem_range.mpr (by omega))
  rw [show 4200000100 + (a - 4200000100) = a by omega] at this
  simpa [h3] using this

theorem tier_core {a : Nat} (h : CoreAs a) : FatTree.tierOfAs network a = some 2 := by
  obtain ⟨h1, h2⟩ := h
  have := List.all_eq_true.mp tier_core_check (a - 4200100000) (List.mem_range.mpr (by omega))
  rw [show 4200100000 + (a - 4200100000) = a by omega] at this
  simpa using this

theorem tier_aggr0 {a : Nat} (h : Aggr0As a) : FatTree.tierOfAs network a = some 1 :=
  tier_aggr ⟨h.1, by have := h.2; omega, by have := h.1; have := h.2; omega⟩

def reAggrAs : Regex := re% "^42000[01][0-9]10[0-9]$"
def reCoreAs : Regex := re% "^42001000[0-9][0-9]$"
def reAggr0As : Regex := re% "^420000010[0-9]$"
def reOrigin : Regex := re% "^4200000200$"

section
set_option maxHeartbeats 4000000
set_option crush.backend "cvc5"

theorem aggrAs_of (a : Nat) (h : Regex.find reAggrAs (toString a) = true) : AggrAs a := by
  unfold AggrAs; crush
theorem coreAs_of (a : Nat) (h : Regex.find reCoreAs (toString a) = true) : CoreAs a := by
  unfold CoreAs; crush
theorem aggr0As_of (a : Nat) (h : Regex.find reAggr0As (toString a) = true) : Aggr0As a := by
  unfold Aggr0As; crush
theorem origin_of (a : Nat) (h : Regex.find reOrigin (toString a) = true) : a = 4200000200 := by
  crush

theorem parse_e_2 (a1 a2 a3 a4 : Nat)
    (h : Regex.find reE (toString a1 ++ " " ++ (toString a2 ++ " " ++ (toString a3 ++ " " ++ toString a4))) = true) :
    Regex.find reCoreAs (toString a2) = true := by crush
theorem parse_e_3 (a1 a2 a3 a4 : Nat)
    (h : Regex.find reE (toString a1 ++ " " ++ (toString a2 ++ " " ++ (toString a3 ++ " " ++ toString a4))) = true) :
    Regex.find reAggr0As (toString a3) = true := by crush
theorem parse_e_4 (a1 a2 a3 a4 : Nat)
    (h : Regex.find reE (toString a1 ++ " " ++ (toString a2 ++ " " ++ (toString a3 ++ " " ++ toString a4))) = true) :
    Regex.find reOrigin (toString a4) = true := by crush
theorem parse_e_1s (s1 s2 s3 s4 : String) (p1 : Plain s1) (p2 : Plain s2) (p3 : Plain s3)
    (p4 : Plain s4) (h2 : Regex.find reCoreAs s2 = true)
    (h3 : Regex.find reAggr0As s3 = true) (h4 : Regex.find reOrigin s4 = true)
    (h : Regex.find reE (s1 ++ " " ++ (s2 ++ " " ++ (s3 ++ " " ++ s4))) = true) :
    Regex.find reAggrAs s1 = true := by
  cases h1 : Regex.find reAggrAs s1
  · exfalso
    regular
  · rfl

theorem parse_e_1 (a1 a2 a3 a4 : Nat)
    (h : Regex.find reE (toString a1 ++ " " ++ (toString a2 ++ " " ++ (toString a3 ++ " " ++ toString a4))) = true) :
    Regex.find reAggrAs (toString a1) = true :=
  parse_e_1s _ _ _ _ (plain_repr a1) (plain_repr a2) (plain_repr a3) (plain_repr a4) (parse_e_2 a1 a2 a3 a4 h) (parse_e_3 a1 a2 a3 a4 h) (parse_e_4 a1 a2 a3 a4 h) h
end

section
set_option maxHeartbeats 4000000
set_option crush.backend "cvc5"

theorem parse_e0_1s (s1 s2 : String) (p1 : Plain s1) (p2 : Plain s2)
    (h2 : Regex.find reOrigin s2 = true) (h : Regex.find reE0 (s1 ++ " " ++ s2) = true) :
    Regex.find reAggr0As s1 = true := by
  cases h1 : Regex.find reAggr0As s1
  · exfalso
    regular
  · rfl

theorem parse_e0_2 (a1 a2 : Nat) (h : Regex.find reE0 (toString a1 ++ " " ++ toString a2) = true) :
    Regex.find reOrigin (toString a2) = true := by crush

theorem parse_e0_1 (a1 a2 : Nat) (h : Regex.find reE0 (toString a1 ++ " " ++ toString a2) = true) :
    Regex.find reAggr0As (toString a1) = true :=
  parse_e0_1s _ _ (plain_repr a1) (plain_repr a2) (parse_e0_2 a1 a2 h) h

theorem no_bracket_e1 (pre post : String) (hp : Plain (pre ++ "{" ++ post)) :
    Regex.find reE (pre ++ "{" ++ post) = false := by crush
theorem no_bracket_e2 (pre post : String) (hp : Plain (pre ++ "(" ++ post)) :
    Regex.find reE (pre ++ "(" ++ post) = false := by crush
theorem no_bracket_e3 (pre post : String) (hp : Plain (pre ++ "[" ++ post)) :
    Regex.find reE (pre ++ "[" ++ post) = false := by crush
theorem no_bracket_e01 (pre post : String) (hp : Plain (pre ++ "{" ++ post)) :
    Regex.find reE0 (pre ++ "{" ++ post) = false := by crush
theorem no_bracket_e02 (pre post : String) (hp : Plain (pre ++ "(" ++ post)) :
    Regex.find reE0 (pre ++ "(" ++ post) = false := by crush
theorem no_bracket_e03 (pre post : String) (hp : Plain (pre ++ "[" ++ post)) :
    Regex.find reE0 (pre ++ "[" ++ post) = false := by crush
end

/-! ## Valley-free routes at the edge routers -/

theorem upThenDown_e : FatTree.UpThenDown [0, 1, 2, 1, 0] :=
  ⟨[0, 1, 2], [1, 0], rfl, by decide, by decide⟩

theorem upThenDown_e0 : FatTree.UpThenDown [0, 1, 0] :=
  ⟨[0, 1], [0], rfl, by decide, by decide⟩

/-- A route of an edge router outside pod 0 with a shortest path of the interface's shape is
valley-free. -/
theorem valleyFree_e {i : Fin network.size} (ht : FatTree.tier (FatTree.hostOf network i) = some 0)
    {r : Route} {a : BgpAttrs} (hb : r.bgp = some a) (hlen : a.asPath.length = 4)
    (hre : Regex.find reE a.asPath.render = true) : FatTree.ValleyFree network i r := by
  have hp : r.asPath = a.asPath := by simp [Route.asPath, hb]
  have hpl := AsPath.plain_render a.asPath
  rcases asPath_singles a.asPath with ⟨as, has⟩ | ⟨pre, post, h | h | h⟩
  · obtain ⟨hl, hr⟩ := singles_length_render has
    match as, hl.symm.trans hlen with
    | [a1, a2, a3, a4], _ =>
      simp only [List.map_cons, List.map_nil, String.intercalate_cons_cons,
        String.intercalate_singleton] at hr
      rw [hr] at hre
      have h1 := aggrAs_of _ (parse_e_1 _ _ _ _ hre)
      have h2 := coreAs_of _ (parse_e_2 _ _ _ _ hre)
      have h3 := aggr0As_of _ (parse_e_3 _ _ _ _ hre)
      have h4 := origin_of _ (parse_e_4 _ _ _ _ hre)
      subst h4
      refine ⟨[0, 1, 2, 1, 0], ?_, upThenDown_e⟩
      simp [FatTree.pathTiers, hp, has, AsSet.single, tier_aggr h1, tier_core h2, tier_aggr0 h3,
        tier_origin, ht]
  all_goals rw [h] at hre hpl
  · rw [no_bracket_e1 _ _ hpl] at hre; cases hre
  · rw [no_bracket_e2 _ _ hpl] at hre; cases hre
  · rw [no_bracket_e3 _ _ hpl] at hre; cases hre

/-- The same for an edge router of pod 0 other than `edge0_0`. -/
theorem valleyFree_e0 {i : Fin network.size} (ht : FatTree.tier (FatTree.hostOf network i) = some 0)
    {r : Route} {a : BgpAttrs} (hb : r.bgp = some a) (hlen : a.asPath.length = 2)
    (hre : Regex.find reE0 a.asPath.render = true) : FatTree.ValleyFree network i r := by
  have hp : r.asPath = a.asPath := by simp [Route.asPath, hb]
  have hpl := AsPath.plain_render a.asPath
  rcases asPath_singles a.asPath with ⟨as, has⟩ | ⟨pre, post, h | h | h⟩
  · obtain ⟨hl, hr⟩ := singles_length_render has
    match as, hl.symm.trans hlen with
    | [a1, a2], _ =>
      simp only [List.map_cons, List.map_nil, String.intercalate_cons_cons,
        String.intercalate_singleton] at hr
      rw [hr] at hre
      have h1 := aggr0As_of _ (parse_e0_1 _ _ hre)
      have h2 := origin_of _ (parse_e0_2 _ _ hre)
      subst h2
      refine ⟨[0, 1, 0], ?_, upThenDown_e0⟩
      simp [FatTree.pathTiers, hp, has, AsSet.single, tier_aggr0 h1, tier_origin, ht]
  all_goals rw [h] at hre hpl
  · rw [no_bracket_e01 _ _ hpl] at hre; cases hre
  · rw [no_bracket_e02 _ _ hpl] at hre; cases hre
  · rw [no_bracket_e03 _ _ hpl] at hre; cases hre

/-- `edge0_0`'s own route, with the empty path, is valley-free. -/
theorem valleyFree_e00 {i : Fin network.size} (ht : FatTree.tier (FatTree.hostOf network i) = some 0)
    {r : Route} {a : BgpAttrs} (hb : r.bgp = some a) (hre : a.asPath.render = "") :
    FatTree.ValleyFree network i r := by
  have hp : r.asPath = #[] := by simp [Route.asPath, hb, (AsPath.render_eq_empty_iff _).mp hre]
  refine ⟨[0], ?_, ⟨[0], [], rfl, by decide, by decide⟩⟩
  simp [FatTree.pathTiers, hp, ht]

end FatTree.Plain.K20.Sol
