import experiments.fattree.runs.trial.Live

/-!
# Every edge router keeps an open path from a core despite one failure
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Model

/-- The sender of link `l` of router `i`, if a route for `S` crosses it. -/
def openFrom (S : List Nat) (i : Fin network.size) (l : BgpLink) : Option (Fin network.size) :=
  if hk : l.sender < network.size then
    match crossing S i ⟨l.sender, hk⟩ l with
    | some (some _) => some ⟨l.sender, hk⟩
    | _ => none
  else none

/-- The open paths core → aggregation → edge router `e`, as (aggregation, core). -/
def paths (S : List Nat) (e : Fin network.size) : List (Fin network.size × Fin network.size) :=
  (network.routers[e].bgpLinks.toList.filterMap (openFrom S e)).flatMap fun a =>
    (network.routers[a].bgpLinks.toList.filterMap (openFrom S a)).filterMap fun c =>
      if tierOf c = 2 then some (a, c) else none

/-- A path avoids the failed link `f` (in both directions). -/
def avoidsLink (e : Fin network.size) (f : Fin network.size × Fin network.size)
    (q : Fin network.size × Fin network.size) : Bool :=
  !(decide ((q.1, e) = f) || decide ((e, q.1) = f) || decide ((q.2, q.1) = f) ||
    decide ((q.1, q.2) = f))

def pathCheck (S : List Nat) (e : Fin network.size) : Bool :=
  let ps := paths S e
  ((List.finRange network.size).all fun u => (List.finRange network.size).all fun v =>
    ps.any (avoidsLink e (u, v))) &&
  ((List.finRange network.size).all fun w => ps.any fun q => q.2 != w)

theorem pathCheck_all : ∀ S ∈ allS, ∀ e : Fin network.size, tierOf e = 0 → pathCheck S e = true := by
  native_decide

theorem openFrom_spec {S : List Nat} {i a : Fin network.size} {l : BgpLink}
    (h : openFrom S i l = some a) :
    ∃ hk : l.sender < network.size, a = ⟨l.sender, hk⟩ ∧ ∃ a0, crossing S i ⟨l.sender, hk⟩ l = some (some a0) := by
  unfold openFrom at h
  split at h
  · rename_i hk
    refine ⟨hk, ?_⟩
    split at h
    · rename_i a0 hc
      simp only [Option.some.injEq] at h
      exact ⟨h.symm, a0, hc⟩
    · cases h
  · cases h

theorem mem_paths {S : List Nat} {e a c : Fin network.size} (h : (a, c) ∈ paths S e) :
    (∃ la ∈ network.routers[e].bgpLinks, ∃ hk : la.sender < network.size, a = ⟨la.sender, hk⟩ ∧
      ∃ a0, crossing S e ⟨la.sender, hk⟩ la = some (some a0)) ∧
    (∃ lc ∈ network.routers[a].bgpLinks, ∃ hk : lc.sender < network.size, c = ⟨lc.sender, hk⟩ ∧
      ∃ a0, crossing S a ⟨lc.sender, hk⟩ lc = some (some a0)) ∧ tierOf c = 2 := by
  simp only [paths, List.mem_flatMap, List.mem_filterMap] at h
  obtain ⟨a', ⟨la, hla, hoa⟩, c', ⟨lc, hlc, hoc⟩, hq⟩ := h
  split at hq
  · rename_i ht
    simp only [Option.some.injEq, Prod.mk.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    exact ⟨⟨la, Array.mem_toList_iff.mp hla, openFrom_spec hoa⟩,
      ⟨lc, Array.mem_toList_iff.mp hlc, openFrom_spec hoc⟩, ht⟩
  · cases hq

theorem path_exists {S : List Nat} (hS : S ∈ allS) (F : List (Fin network.size × Fin network.size))
    (W : List (Fin network.size)) (hFW : F.length + W.length ≤ 1) (e : Fin network.size)
    (he : tierOf e = 0) :
    ∃ a c, (a, c) ∈ paths S e ∧ c ∉ W ∧ (a, e) ∉ bothWays network F ∧
      (c, a) ∉ bothWays network F := by
  have hc := pathCheck_all S hS e he
  simp only [pathCheck, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    List.any_eq_true] at hc
  obtain ⟨hL, hW⟩ := hc
  match F, W, hFW with
  | [], [], _ =>
    obtain ⟨⟨a, c⟩, hq, _⟩ := hW e
    exact ⟨a, c, hq, by simp, by simp [bothWays], by simp [bothWays]⟩
  | [], [w], _ =>
    obtain ⟨⟨a, c⟩, hq, hne⟩ := hW w
    refine ⟨a, c, hq, ?_, by simp [bothWays], by simp [bothWays]⟩
    simp only [bne_iff_ne, ne_eq] at hne
    simpa using hne
  | [f], [], _ =>
    obtain ⟨⟨a, c⟩, hq, hav⟩ := hL f.1 f.2
    simp only [avoidsLink, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hav
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hav
    refine ⟨a, c, hq, by simp, ?_, ?_⟩
    · simp only [bothWays, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      refine ⟨fun h => h1 (by rw [h]), fun h => h2 ?_⟩
      obtain ⟨f1, f2⟩ := f
      simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
    · simp only [bothWays, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      refine ⟨fun h => h3 (by rw [h]), fun h => h4 ?_⟩
      obtain ⟨f1, f2⟩ := f
      simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.2, h.1⟩
  | _ :: _ :: _, _, h => exfalso; simp only [List.length_cons] at h; omega
  | _ :: _, _ :: _, h => exfalso; simp only [List.length_cons] at h; omega
  | [], _ :: _ :: _, h => exfalso; simp only [List.length_cons, List.length_nil] at h; omega

end FatTree.Exits.K4.Trial
