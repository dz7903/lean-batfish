import experiments.fattree.runs.trial.Decode

/-!
# Every route of an interface is valley-free at its router
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The tier of the routers of a kind. -/
def tierOfKind : Nat → Nat
  | 0 | 1 | 2 => 0
  | 3 | 4 | 8 => 1
  | _ => 2

/-- The kinds of the routers and their tiers, by computation on the hostnames. -/
theorem kinds_check : (List.finRange network.size).all (fun i =>
    tier (hostOf network i) == some (tierOfKind (kindOf i.val)) &&
      [0, 1, 2, 3, 4, 5, 7, 8].contains (kindOf i.val)) = true := by
  native_decide

theorem host_tier (i : Fin network.size) :
    tier (hostOf network i) = some (tierOfKind (kindOf i.val)) ∧
      kindOf i.val ∈ [0, 1, 2, 3, 4, 5, 7, 8] := by
  have := List.all_eq_true.mp kinds_check i (List.mem_finRange i)
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at this
  exact this

theorem mapM_single (f : AsSet → Option Nat) (hf : ∀ a, f (AsSet.single a) = tierOfAs network a)
    (l : List Nat) : (l.map AsSet.single).mapM f = l.mapM (tierOfAs network) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.mapM_cons, ih, hf]

theorem pathTiers_of0 {i : Fin network.size} {r : Route} {ts : List Nat} {t : Nat}
    (h : Tiered r.asPath ts) (ht : tier (hostOf network i) = some t) :
    pathTiers network i r = some (ts ++ [t]) := by
  obtain ⟨l, hl, hts⟩ := h
  unfold pathTiers
  rw [hl, ht]
  simp only [List.map_reverse.symm]
  rw [mapM_single _ (fun a => by simp [AsSet.single]), hts]
  rfl

theorem pathTiers_of {i : Fin network.size} {r : Route} {ts : List Nat}
    (h : Tiered r.asPath ts) :
    pathTiers network i r = some (ts ++ [tierOfKind (kindOf i.val)]) :=
  pathTiers_of0 h (host_tier i).1

theorem upThenDown_of (up down : List Nat) (l : List Nat) (h : l = up ++ down)
    (hu : up.Pairwise (· ≤ ·) := by decide) (hd : down.Pairwise (· ≥ ·) := by decide) :
    UpThenDown l := ⟨up, down, h, hu, hd⟩

set_option maxRecDepth 10000 in
/-- **The interfaces are valley-free.** -/
theorem vf_of_iface (i : Fin network.size) (r : Route) (h : Iface (kindOf i.val) r) :
    ValleyFree network i r := by
  have hk := (host_tier i).2
  generalize hki : kindOf i.val = k at h hk
  have pt := fun {ts : List Nat} (h : Tiered r.asPath ts) => (hki ▸ pathTiers_of (i := i) h)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- the origin
    obtain ⟨_, _, hr, _⟩ := h
    have : r.asPath = ⟨[].map AsSet.single⟩ := (AsPath.render_eq_empty_iff _).mp hr
    exact ⟨_, pt (ts := []) ⟨[], this, rfl⟩, upThenDown_of [0] [] _ rfl⟩
  · obtain ⟨_, ⟨hl, hr⟩ | ⟨hl, hr⟩⟩ := h
    · exact ⟨_, pt (dec_AO hr hl), upThenDown_of [0, 1] [0] _ rfl⟩
    · exact ⟨_, pt (dec_DO hr hl), upThenDown_of [0, 1, 1, 1, 1] [0] _ rfl⟩
  · obtain ⟨_, ⟨hl, hr⟩ | ⟨hl, hr⟩⟩ := h
    · exact ⟨_, pt (dec_ACAO hr hl), upThenDown_of [0, 1, 2] [1, 0] _ rfl⟩
    · exact ⟨_, pt (dec_ACDO hr hl), upThenDown_of [0, 1, 1, 1, 1, 2] [1, 0] _ rfl⟩
  · obtain ⟨_, _, hr, _⟩ := h
    have hr' : tO.find r.asPath.render = true := by rw [hr]; native_decide
    exact ⟨_, pt (dec_O hr'), upThenDown_of [0, 1] [] _ rfl⟩
  · obtain ⟨_, _, hl, hr⟩ := h
    exact ⟨_, pt (dec_CAO hr hl), upThenDown_of [0, 1, 2] [1] _ rfl⟩
  · obtain ⟨_, hl, hr⟩ := h
    exact ⟨_, pt (dec_AO hr hl), upThenDown_of [0, 1, 2] [] _ rfl⟩
  · obtain ⟨_, hl, hr⟩ := h
    exact ⟨_, pt (dec_DO hr hl), upThenDown_of [0, 1, 1, 1, 1, 2] [] _ rfl⟩
  · obtain ⟨_, _, hl, hr⟩ := h
    exact ⟨_, pt (dec_CDO hr hl), upThenDown_of [0, 1, 1, 1, 1, 2] [1] _ rfl⟩

end FatTree.Open.K20.Sol
