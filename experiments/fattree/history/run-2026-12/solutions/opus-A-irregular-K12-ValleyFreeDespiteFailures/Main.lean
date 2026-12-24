import experiments.fattree.runs.trial.Live

/-!
# Assembly: every edge router has an intact path, and the requirement holds eventually
-/

namespace FatTree.Irregular.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

attribute [local irreducible] FatTree.Irregular.K12.network

theorem mem_bothWays {F : List (Fin N.size × Fin N.size)} {a b : Fin N.size} :
    (a, b) ∈ bothWays N F ↔ (a, b) ∈ F ∨ (b, a) ∈ F := by
  simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨i, j⟩, hm, h | h⟩
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inl hm
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact Or.inr hm
  · rintro (h | h)
    · exact ⟨(a, b), h, Or.inl rfl⟩
    · exact ⟨(b, a), h, Or.inr rfl⟩

theorem self_not_failed (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2)
    (v : Fin N.size) : (v, v) ∉ bothWays N F := by
  intro h
  rw [mem_bothWays, or_self] at h
  obtain ⟨l, hl, hs⟩ := hF _ h
  have hn := noSelfLinks_eq
  simp only [noSelfLinks, Array.all_eq_true', bne_iff_ne, ne_eq] at hn
  apply hn _ (router_mem v) l hl
  rw [index_eq]
  exact hs

theorem disj_of {P Q : List (Fin N.size × Fin N.size)} (h : disjB P Q = true) : Disj P Q := by
  intro x hx
  obtain ⟨u, v⟩ := x
  simp only [disjB, List.all_eq_true] at h
  have := h _ hx
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
  obtain ⟨h1, h2⟩ := this
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have : Q.contains (u, v) = true := List.contains_iff_mem.mpr hm
    rw [this] at h1; cases h1
  · have : Q.contains (v, u) = true := List.contains_iff_mem.mpr hm
    rw [this] at h2; cases h2

theorem isEdgeB_of {i : Fin N.size} (h : IsEdge N i) : isEdgeB i = true := by
  unfold IsEdge at h
  simp [isEdgeB, h]

section

variable {ψ : Schedule N.size} {env : N.system.Env}
variable (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2)
  (hψ : ψ.FairExcept (bothWays N F)) (henv : ∀ t i, Quiet N i (env t i))

include hF hψ henv

theorem chain (e : Fin N.size) : ∀ (P : List (Fin N.size × Fin N.size)) (u : Fin N.size),
    chainOK e u P = true → (∀ x ∈ P, x ∉ bothWays N F) → EvGood ψ env u → EvGood ψ env e
  | [], u, h, _, hu => by
    simp only [chainOK, beq_iff_eq] at h
    subst h; exact hu
  | (a, b) :: rest, u, h, hP, hu => by
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hau, hab⟩, hrest⟩ := h
    subst hau
    have hb := good_link henv a b hab (hψ.2 a b (hP _ List.mem_cons_self))
      (hψ.2 b b (self_not_failed F hF b)) (hψ.1 b) hu
    exact chain e rest b hrest (fun x hx => hP x (List.mem_cons_of_mem _ hx)) hb

theorem edge_good (hk : F.length ≤ 5) (e : Fin N.size) (he : isEdgeB e = true) :
    EvGood ψ env e := by
  have h00 : EvGood ψ env e00 :=
    good_e00 henv (hψ.2 _ _ (self_not_failed F hF e00)) (hψ.1 _)
  by_cases h0 : e = e00
  · subst h0; exact h00
  have hok := edgesOK_eq
  simp only [edgesOK, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at hok
  have hpe : pathsOK e = true := by
    rcases hok e with (h | h) | h
    · rw [he] at h; cases h
    · exact absurd h h0
    · exact h
  simp only [pathsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpe
  obtain ⟨⟨hlen, hch⟩, hpw⟩ := hpe
  obtain ⟨P, hP, hPx⟩ := pigeon F (pathsTo e) (hpw.imp fun h => disj_of h) (by omega)
  refine chain F hF hψ henv e P e00 (hch P hP) (fun x hx hm => ?_) h00
  obtain ⟨a, b⟩ := x
  rcases mem_bothWays.mp hm with h | h
  · exact (hPx _ hx).1 h
  · exact (hPx _ hx).2 h

end

theorem all_ev {Q : Fin N.size → Nat → Prop} (h : ∀ i, ∃ T, ∀ t, T ≤ t → Q i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, Q i t := by
  have : ∀ l : List (Fin N.size), ∃ T, ∀ t, T ≤ t → ∀ i ∈ l, Q i t := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ _ _ hi => by cases hi⟩
    | cons a l ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨Ta, hTa⟩ := h a
      refine ⟨max T Ta, fun t ht i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hTa t (by omega)
      · exact hT t (by omega) i hi
  obtain ⟨T, hT⟩ := this (List.finRange N.size)
  exact ⟨T, fun t ht i => hT t ht i (List.mem_finRange i)⟩

theorem main (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2)
    (hk : F.length ≤ 5) :
    N.system.EventuallyStableExcept (bothWays N F) (Quiet N) N.init
      (ValleyFreeDespiteFailures.Requirement N) := by
  intro ψ hψ env henv
  have hev : ∀ i, ∃ T, ∀ t, T ≤ t → (IsEdge N i → Good (R ψ env t i)) := by
    intro i
    by_cases he : isEdgeB i = true
    · obtain ⟨T, hT⟩ := edge_good F hF hψ henv hk i he
      exact ⟨T, fun t ht _ => hT t ht⟩
    · exact ⟨0, fun _ _ hi => absurd (isEdgeB_of hi) he⟩
  obtain ⟨T, hT⟩ := all_ev hev
  refine ⟨T, fun t ht => ⟨fun i hi => ?_, fun i r hr => ?_⟩⟩
  · obtain ⟨r, hr, hrn, _⟩ := hT t ht i hi
    exact ⟨r, hr, hrn⟩
  · exact selects_valleyFree (inv_run ψ env henv t i) hr

end FatTree.Irregular.K12.Trial
