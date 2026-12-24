import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Generic lemmas for the proof
-/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- A router sends, over a session without add-path that advertises inactive routes, the
export of each of its best paths. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-! ## `localBest` keeps a route of each network -/

theorem mem_set!_or {xs : Array Route} {i : Nat} {b y : Route} (hy : y ∈ xs) :
    y ∈ xs.set! i b ∨ (∃ h : i < xs.size, y = xs[i]) := by
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
  by_cases hij : i = j
  · subst hij; exact Or.inr ⟨hj, rfl⟩
  · left
    have hj' : j < (xs.setIfInBounds i b).size := by simp [hj]
    have : (xs.setIfInBounds i b)[j] = xs[j] := Array.getElem_setIfInBounds_ne hj hij
    show xs[j] ∈ xs.setIfInBounds i b
    rw [← this]
    exact Array.getElem_mem hj'

theorem mem_set!_self {xs : Array Route} {i : Nat} {b : Route} (h : i < xs.size) :
    b ∈ xs.set! i b := by
  have h' : i < (xs.setIfInBounds i b).size := by simp [h]
  show b ∈ xs.setIfInBounds i b
  have := Array.getElem_mem h'
  rwa [Array.getElem_setIfInBounds_self h'] at this

theorem fold_wit (f : Array Route → Route → Array Route)
    (hf : ∀ acc a, (∀ y ∈ acc, ∃ y' ∈ f acc a, y'.network = y.network) ∧
      ∃ y' ∈ f acc a, y'.network = a.network) :
    ∀ (l : List Route) (acc : Array Route) (z : Route),
      ((∃ y ∈ acc, y.network = z.network) ∨ z ∈ l) → ∃ y ∈ l.foldl f acc, y.network = z.network := by
  intro l
  induction l with
  | nil =>
    intro acc z hz
    rcases hz with h | h
    · exact h
    · cases h
  | cons a as ih =>
    intro acc z hz
    simp only [List.foldl_cons]
    apply ih
    rcases hz with ⟨y, hy, hyn⟩ | h
    · obtain ⟨y', hy', hn'⟩ := (hf acc a).1 y hy
      exact Or.inl ⟨y', hy', hn'.trans hyn⟩
    · rcases List.mem_cons.mp h with h | h
      · subst h; exact Or.inl (hf acc z).2
      · exact Or.inr h

theorem localBest_net {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine fold_wit _ ?_ rs.toList #[] x (Or.inr (Array.mem_toList_iff.mpr hx))
  intro acc a
  simp only []
  split
  · exact ⟨fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩, ⟨a, by simp, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    split
    · refine ⟨fun y hy => ?_, ⟨a, mem_set!_self hlt, rfl⟩⟩
      rcases mem_set!_or (i := i) (b := a) hy with h | ⟨_, h⟩
      · exact ⟨y, h, rfl⟩
      · exact ⟨a, mem_set!_self hlt, by rw [h]; exact hpi.1.symm⟩
    · exact ⟨fun y hy => ⟨y, hy, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩⟩

/-! ## Valley-free, decided -/

def upDownB (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem upThenDown_of {l : List Nat} (h : upDownB l = true) : FatTree.UpThenDown l := by
  simp only [upDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

def vfB (N : Network) (i : Fin N.size) (r : Route) : Bool :=
  match FatTree.pathTiers N i r with
  | some l => upDownB l
  | none => false

theorem valleyFree_of {N : Network} {i : Fin N.size} {r : Route} (h : vfB N i r = true) :
    FatTree.ValleyFree N i r := by
  unfold vfB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upThenDown_of h⟩
  · cases h

/-! ## Gathering times -/

theorem gather {n : Nat} {P : Fin n → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ i t, T ≤ t → P i t := by
  have : ∀ k, ∃ T, ∀ i : Fin n, i.val < k → ∀ t, T ≤ t → P i t := by
    intro k
    induction k with
    | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨T, hT⟩ := ih
      by_cases hk : k < n
      · obtain ⟨T', hT'⟩ := h ⟨k, hk⟩
        refine ⟨max T T', fun i hi t ht => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · exact hT i hi t (by omega)
        · have : i = ⟨k, hk⟩ := Fin.ext hi
          subst this; exact hT' t (by omega)
      · exact ⟨T, fun i hi t ht => hT i (by omega) t ht⟩
  obtain ⟨T, hT⟩ := this n
  exact ⟨T, fun i t ht => hT i i.isLt t ht⟩

end FatTree.Open.K20.Trial
