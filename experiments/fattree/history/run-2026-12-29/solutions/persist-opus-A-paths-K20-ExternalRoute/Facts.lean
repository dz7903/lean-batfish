import experiments.fattree.runs.trial.Abs

/-!
# What setters do to routes, and community sets
-/

namespace FT

open LeanBatfish LeanBatfish.Policy

/-! ## Community sets -/

theorem mem_dedupFold (sorted : Array Community) (x : Community) :
    x ∈ (sorted.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) #[]) ↔ x ∈ sorted := by
  rw [← Array.foldl_toList]
  suffices h : ∀ (l : List Community) (acc : Array Community),
      x ∈ l.foldl (fun acc c => if acc.back? == some c then acc else acc.push c) acc ↔ x ∈ acc ∨ x ∈ l by
    rw [h]; simp
  intro l
  induction l with
  | nil => intro acc; simp
  | cons c cs ih =>
    intro acc
    simp only [List.foldl_cons, ih, List.mem_cons]
    split
    · rename_i hb
      have hc : c ∈ acc := by
        simp only [beq_iff_eq] at hb
        exact Array.mem_of_back? hb
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hc
        · exact Or.inr h
    · simp only [Array.mem_push]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h

theorem mem_ofArray (arr : Array Community) (x : Community) :
    x ∈ (CommunitySet.ofArray arr).toArray ↔ x ∈ arr := by
  unfold CommunitySet.ofArray
  simp only
  rw [mem_dedupFold, mem_qsort]

theorem contains_iff (s : CommunitySet) (x : Community) : s.contains x = true ↔ x ∈ s.toArray := by
  unfold CommunitySet.contains
  exact Array.contains_iff_mem

theorem contains_addComms (o : Route) (L : Array Community) (x : Community) :
    (addComms o L).contains x = (o.communities.contains x || L.contains x) := by
  apply Bool.eq_iff_iff.mpr
  rw [contains_iff, Bool.or_eq_true, contains_iff, Array.contains_iff_mem]
  unfold addComms
  rw [mem_ofArray]
  simp [mem_ofArray]

theorem contains_filter (s : CommunitySet) (q : Community → Bool) (x : Community) :
    (s.filter q).contains x = (s.contains x && q x) := by
  apply Bool.eq_iff_iff.mpr
  rw [contains_iff, Bool.and_eq_true, contains_iff]
  unfold CommunitySet.filter
  simp

/-! ## Setters -/

def addOf : Statement → Option (Array Community)
  | .setCommunities (.union es) => match es.toList with
    | [.input, .literal L] => some L
    | _ => none
  | _ => none

def lastAdd : List Statement → Option (Array Community)
  | [] => none
  | s :: ss => match lastAdd ss with
    | some L => some L
    | none => addOf s

/-- What a list of setters leaves unchanged, and the communities it writes. -/
structure SetEff (o out out' : Route) (sets : List Statement) : Prop where
  network : out'.network = out.network
  nextHop : out'.nextHop = out.nextHop
  asPath : out'.asPath = out.asPath
  bgp : out'.bgp.isSome = out.bgp.isSome
  generated : out'.generated = out.generated
  nonRouting : out'.nonRouting = out.nonRouting
  protocol : out'.protocol = out.protocol
  comms : out.bgp.isSome = true →
    out'.communities = match lastAdd sets with
      | some L => addComms o L
      | none => out.communities

theorem applySets_eff (o : Route) : ∀ (sets : List Statement) (out out' : Route),
    applySets o out sets = some out' → SetEff o out out' sets := by
  intro sets
  induction sets with
  | nil =>
    intro out out' h
    simp only [applySets, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by simp [lastAdd]⟩
  | cons s ss ih =>
    intro out out' h
    simp only [applySets, Option.bind_eq_some_iff] at h
    obtain ⟨o1, h1, h2⟩ := h
    have e := ih o1 out' h2
    -- one setter
    have e1 : o1.network = out.network ∧ o1.nextHop = out.nextHop ∧ o1.asPath = out.asPath ∧
        o1.bgp.isSome = out.bgp.isSome ∧ o1.generated = out.generated ∧
        o1.nonRouting = out.nonRouting ∧ o1.protocol = out.protocol ∧
        (out.bgp.isSome = true → o1.communities = match addOf s with
          | some L => addComms o L
          | none => out.communities) := by
      unfold applySet at h1
      split at h1
      · simp only [Option.some.injEq] at h1; subst h1
        refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_⟩
        · cases hb : out.bgp <;> simp [Route.asPath, Route.modifyBgp, hb]
        · cases hb : out.bgp <;> simp [Route.modifyBgp, hb]
        · intro _; cases hb : out.bgp <;> simp [Route.communities, Route.modifyBgp, hb, addOf]
      · simp only [Option.some.injEq] at h1; subst h1
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => by simp [Route.communities, addOf]⟩
      · split at h1
        · simp only [Option.some.injEq] at h1; subst h1
          rename_i arr _ L hes
          refine ⟨rfl, rfl, ?_, ?_, rfl, rfl, rfl, ?_⟩
          · cases hb : out.bgp <;> simp [Route.asPath, Route.modifyBgp, hb]
          · cases hb : out.bgp <;> simp [Route.modifyBgp, hb]
          · intro hb
            simp only [addOf, hes]
            cases hb' : out.bgp with
            | none => rw [hb'] at hb; cases hb
            | some b => simp [Route.communities, Route.modifyBgp, hb']
        · cases h1
      · cases h1
    obtain ⟨n1, nh1, a1, b1, g1, r1, p1, c1⟩ := e1
    refine ⟨e.network.trans n1, e.nextHop.trans nh1, e.asPath.trans a1, e.bgp.trans b1,
      e.generated.trans g1, e.nonRouting.trans r1, e.protocol.trans p1, ?_⟩
    intro hb
    have hb1 : o1.bgp.isSome = true := b1.trans hb
    rw [e.comms hb1]
    simp only [lastAdd]
    cases hl : lastAdd ss with
    | some L => rfl
    | none => simp only; exact c1 hb

end FT
