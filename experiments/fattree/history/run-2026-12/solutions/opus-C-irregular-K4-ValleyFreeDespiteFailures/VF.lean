import experiments.fattree.runs.trial.Interfaces

/-!
# Valley-free routes, from the interfaces

The interfaces give the rendering of a route's AS path, one of a few literal strings. A
rendering made of decimal numbers separated by spaces is the rendering of exactly one path,
whose segments are single ASes (`decode`). The tiers along each such path are checked by
computation (`strs_ok`): they climb, then descend.
-/

namespace FatTree.Irregular.K4.VF

open LeanBatfish LeanBatfish.Model

/-! ## Decoding a rendering -/

theorem renderIn_mem {s : String} : ∀ {ts : List String}, RenderIn s ts → s ∈ ts
  | [], h => h.elim
  | t :: ts, h => by
    simp only [RenderIn] at h
    rcases h with h | h
    · simp [h]
    · exact List.mem_cons_of_mem _ (renderIn_mem h)

theorem digits_of_mem_repr {n : Nat} {c : Char} (h : c ∈ (toString n).toList) : c.isDigit = true := by
  have h' : c ∈ (Nat.repr n).toList := h
  rw [Nat.toList_repr] at h'
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) h'

theorem space_not_mem_repr (n : Nat) : ' ' ∉ (toString n).toList := by
  intro h
  have := digits_of_mem_repr h
  revert this
  decide

theorem mem_intercalate_char {sep : List Char} {ls : List (List Char)} {c : Char}
    (h : c ∈ sep.intercalate ls) : c ∈ sep ∨ ∃ l ∈ ls, c ∈ l := by
  induction ls with
  | nil => simp at h
  | cons a as ih =>
    cases as with
    | nil => simp at h; exact Or.inr ⟨a, by simp, h⟩
    | cons b bs =>
      rw [List.intercalate_cons_cons] at h
      simp only [List.mem_append] at h
      rcases h with (h | h) | h
      · exact Or.inr ⟨a, by simp, h⟩
      · exact Or.inl h
      · rcases ih h with h | ⟨l, hl, hc⟩
        · exact Or.inl h
        · exact Or.inr ⟨l, List.mem_cons_of_mem _ hl, hc⟩

theorem space_not_mem_body (s : AsSet) :
    ' ' ∉ (",".intercalate (s.asns.toList.map toString)).toList := by
  intro h
  rw [String.toList_intercalate] at h
  rcases mem_intercalate_char h with h | ⟨l, hl, hc⟩
  · revert h; decide
  · simp only [List.map_map, List.mem_map, Function.comp] at hl
    obtain ⟨n, _, rfl⟩ := hl
    exact space_not_mem_repr n hc

theorem space_not_mem_seg (s : AsSet) : ' ' ∉ (toString s).toList := by
  have hb := space_not_mem_body s
  show ' ' ∉ s.toString.toList
  unfold AsSet.toString
  split <;> simp only [String.toList_append, List.mem_append, not_or] <;>
    first | exact hb | exact ⟨⟨by decide, hb⟩, by decide⟩

theorem seg_eq_single {s : AsSet} {n : Nat} (h : (toString s).toList = (toString n).toList) :
    s = AsSet.single n := by
  have h' : s.toString = toString n := String.toList_inj.mp h
  obtain ⟨asns, conf⟩ := s
  unfold AsSet.toString at h'
  split at h'
  · rename_i hc hs
    simp only at hc hs
    subst hc
    obtain ⟨l⟩ := asns
    match l, hs with
    | [a], _ =>
      simp only [List.map_cons, List.map_nil] at h'
      have : a = n := Nat.repr_inj.mp (by simpa using h')
      subst this
      rfl
  all_goals exfalso; have hm := congrArg String.toList h'; simp only [String.toList_append] at hm
  · have hc := digits_of_mem_repr (n := n) (c := '{') (by rw [← hm]; simp); revert hc; decide
  · have hc := digits_of_mem_repr (n := n) (c := '(') (by rw [← hm]; simp); revert hc; decide
  · have hc := digits_of_mem_repr (n := n) (c := '[') (by rw [← hm]; simp); revert hc; decide

theorem map_eq_singles : ∀ (l : List AsSet) (ns : List Nat),
    l.map ((fun s => s.toList) ∘ toString) = ns.map ((fun s => s.toList) ∘ toString) →
    l = ns.map AsSet.single
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: l, n :: ns, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [seg_eq_single h.1, map_eq_singles l ns h.2]
    rfl

/-- **Decoding**: a path that renders as decimal numbers separated by spaces is the path of
those ASes. -/
theorem decode (p : AsPath) (ns : List Nat) (hns : ns ≠ [])
    (h : p.render = " ".intercalate (ns.map toString)) : p = (ns.map AsSet.single).toArray := by
  have hl := congrArg String.toList h
  simp only [AsPath.render, String.toList_intercalate, List.map_map] at hl
  have hsp : " ".toList = [' '] := rfl
  rw [hsp] at hl
  have h2 : ∀ l ∈ ns.map ((fun s => s.toList) ∘ toString), ' ' ∉ l := by
    intro l hl
    simp only [List.mem_map, Function.comp] at hl
    obtain ⟨n, _, rfl⟩ := hl
    exact space_not_mem_repr n
  have h1 : ∀ l ∈ p.toList.map ((fun s => s.toList) ∘ toString), ' ' ∉ l := by
    intro l hl
    simp only [List.mem_map, Function.comp] at hl
    obtain ⟨s, _, rfl⟩ := hl
    exact space_not_mem_seg s
  have hne2 : ns.map ((fun s => s.toList) ∘ toString) ≠ [] := by simpa using hns
  have hne1 : p.toList.map ((fun s => s.toList) ∘ toString) ≠ [] := by
    intro he
    rw [he] at hl
    cases ns with
    | nil => exact hns rfl
    | cons n ns =>
      have hn : (toString n).toList ≠ [] := by
        intro h0
        have : (Nat.repr n).toList = [] := h0
        rw [Nat.toList_repr] at this
        exact Nat.toDigits_ne_nil this
      cases ns with
      | nil => first | (simp at hl; done) | (simp at hl; exact hn hl.symm)
      | cons m ms =>
        simp only [List.map_cons, List.intercalate_cons_cons, Function.comp] at hl
        have := congrArg List.length hl
        simp at this
  have := congrArg (List.splitOn ' ') hl
  rw [List.splitOn_intercalate ' ' h1 hne1, List.splitOn_intercalate ' ' h2 hne2] at this
  have hp := map_eq_singles p.toList ns this
  cases p
  simp only at hp
  rw [hp]

/-! ## The tiers along a path -/

/-- The tiers along a path at router `i` (`FatTree.pathTiers`, of the path alone). -/
def pathTiersP (i : Fin network.size) (p : AsPath) : Option (List Nat) := do
  let ts ← p.toList.reverse.mapM fun s =>
    match s.asns.toList, s.confederation with
    | [a], false => tierOfAs network a
    | _, _ => none
  let t ← tier (hostOf network i)
  pure (ts ++ [t])

theorem pathTiers_eq (i : Fin network.size) (r : Route) :
    pathTiers network i r = pathTiersP i r.asPath := rfl

/-- Whether a list of tiers climbs, then descends. -/
def upDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem upThenDown_of {l : List Nat} (h : upDownB l = true) : UpThenDown l := by
  simp only [upDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

/-- The check of a rendering at router `i`: the empty rendering, or decimal numbers separated
by spaces whose path climbs, then descends. -/
def vfStr (i : Fin network.size) (s : String) : Bool :=
  if s = "" then (pathTiersP i #[]).any upDownB
  else match (s.splitOn " ").mapM String.toNat? with
    | some ns => decide (ns ≠ []) && decide (" ".intercalate (ns.map toString) = s) &&
        (pathTiersP i (ns.map AsSet.single).toArray).any upDownB
    | none => false

theorem strs_ok : ∀ i : Fin network.size, ∀ s ∈ strs i.val, vfStr i s = true := by
  native_decide

theorem empty_ok : ∀ i : Fin network.size, (pathTiersP i #[]).any upDownB = true := by
  native_decide

theorem vf_of_path {i : Fin network.size} {r : Route} {p : AsPath} (hp : r.asPath = p)
    (h : (pathTiersP i p).any upDownB = true) : ValleyFree network i r := by
  rw [ValleyFree, pathTiers_eq, hp]
  cases ht : pathTiersP i p with
  | none => rw [ht] at h; cases h
  | some l =>
    rw [ht] at h
    exact ⟨l, rfl, upThenDown_of (by simpa using h)⟩

/-- **Every route of the interfaces is valley-free.** -/
theorem valleyFree_of_B {i : Fin network.size} {r : Route} (h : B i.val r) :
    ValleyFree network i r := by
  cases hb : r.bgp with
  | none => exact vf_of_path (by simp [Route.asPath, hb]) (empty_ok i)
  | some a =>
    have hA := B_some' h hb
    have hs := renderIn_mem hA.2.2.1
    have hc := strs_ok i _ hs
    have hp : r.asPath = a.asPath := by simp [Route.asPath, hb]
    unfold vfStr at hc
    split at hc
    · rename_i he
      exact vf_of_path (hp.trans ((AsPath.render_eq_empty_iff _).mp he)) hc
    · split at hc
      · rename_i ns hns
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨⟨hne, heq⟩, hok⟩ := hc
        exact vf_of_path (hp.trans (decode a.asPath ns hne heq.symm)) hok
      · cases hc
  where
  B_some' {u : Nat} {r : Route} {a : BgpAttrs} (h : B u r) (ha : r.bgp = some a) : A u a := by
    unfold B at h
    split at h <;> simp_all

end FatTree.Irregular.K4.VF
