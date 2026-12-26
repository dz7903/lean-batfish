import experiments.fattree.runs.trial.Graph

/-!
# Connectivity of the CB-graph when links fail and announcements are missing

Each edge router ends at least four paths core → aggregation → edge whose routers are all
distinct (`certOk`, checked by computation). A failed link touches at most one of them, and
so does a core without an announcement; with at most three failures, one path is intact, and
its root and edges are in the CB-graph that avoids the failed links.
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- Two paths share no router, and neither runs through `e`. -/
def Apart (e : Fin n) (x y : Fin n × Fin n) : Prop :=
  x.1 ≠ e ∧ x.2 ≠ e ∧ x.1 ≠ x.2 ∧ y.1 ≠ e ∧ y.2 ≠ e ∧ y.1 ≠ y.2 ∧
  x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2

theorem distinctPaths_mem {e : Fin n} :
    ∀ {l : List (Fin n × Fin n)}, distinctPaths e l = true →
      ∀ x ∈ l, x.1 ≠ e ∧ x.2 ≠ e ∧ x.1 ≠ x.2
  | [], _ => by simp
  | (c, a) :: rest, h => by
    simp only [distinctPaths, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨by simp_all, by simp_all, by simp_all⟩
    · exact distinctPaths_mem h.2 x hx

theorem distinctPaths_pairwise {e : Fin n} :
    ∀ {l : List (Fin n × Fin n)}, distinctPaths e l = true → l.Pairwise (Apart e)
  | [], _ => .nil
  | (c, a) :: rest, h => by
    have hm := distinctPaths_mem h
    simp only [distinctPaths, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at h
    refine .cons (fun y hy => ?_) (distinctPaths_pairwise h.2)
    have h1 := hm (c, a) (by simp)
    have h2 := hm y (List.mem_cons_of_mem _ hy)
    have h3 := h.1.2 y hy
    refine ⟨h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, ?_⟩
    simp_all

/-- A failure: a failed link or a core without an announcement. -/
abbrev Failure := (Fin n × Fin n) ⊕ Fin n

/-- The failure `y` touches the path `x` to `e`. -/
def touches (e : Fin n) : Failure → Fin n × Fin n → Bool
  | .inl f, (c, a) => sameLink (c, a) f || sameLink (a, e) f
  | .inr w, (c, _) => w == c

theorem touches_apart (e : Fin n) (y : Failure) (x x' : Fin n × Fin n) (h : Apart e x x')
    (hx : touches e y x = true) (hx' : touches e y x' = true) : False := by
  obtain ⟨c, a⟩ := x
  obtain ⟨c', a'⟩ := x'
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  cases y with
  | inl f =>
    obtain ⟨f1, f2⟩ := f
    simp only [touches, sameLink, Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq] at hx hx'
    rcases hx with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;>
    rcases hx' with ((⟨h, h'⟩ | ⟨h, h'⟩) | (⟨h, h'⟩ | ⟨h, h'⟩)) <;> simp_all
  | inr w =>
    simp only [touches, beq_iff_eq] at hx hx'
    subst hx; exact h7 hx'

theorem conn_edge {L : List (Fin n × Fin n)} {W : List (Fin n)} {F' F₀ : List (Fin n × Fin n)}
    {e : Fin n} {cert : List (Fin n × Fin n)} (hc : certOk L e cert = true)
    (hself : ∀ x ∈ F', x.1 ≠ x.2) (hk : F₀.length + W.length ≤ 3)
    (hF : ∀ x ∈ F', ∃ y ∈ F₀, sameLink x y = true) :
    Connected (avoiding Root.links F' (roots W)) (avoiding Edge.links F' (edgesOf L)) e .route := by
  simp only [certOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨hlen, hdist⟩, hall⟩ := hc
  let ys : List Failure := F₀.map .inl ++ W.map .inr
  obtain ⟨⟨c, a⟩, hmem, hun⟩ := exists_untouched (touches e) (touches_apart e) ys cert
    (distinctPaths_pairwise hdist) (by simp [ys]; omega)
  have hca := hall (c, a) hmem
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hca
  obtain ⟨⟨hcore, hcaL⟩, haeL⟩ := hca
  have hcW : c ∉ W := fun hw => by
    have := hun (.inr c) (by simp [ys, hw])
    simp [touches] at this
  have hnot : ∀ x, x ∈ F' → (x = (c, a) ∨ x = (a, e)) → False := by
    intro x hx hxe
    obtain ⟨y, hy, hxy⟩ := hF x hx
    have := hun (.inl y) (by simp [ys, hy])
    simp only [touches, Bool.or_eq_false_iff] at this
    rcases hxe with rfl | rfl
    · rw [this.1] at hxy; cases hxy
    · rw [this.2] at hxy; cases hxy
  have hconn : ∀ v, Connected (avoiding Root.links F' (roots W))
      (avoiding Edge.links F' (edgesOf L)) v .conn := by
    intro v
    refine .root (⟨v, [], P.conn⟩ : Root n P) (mem_avoiding.mpr ⟨?_, ?_⟩) (by simp)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
    · simp [Root.links]
  have hroot : Connected (avoiding Root.links F' (roots W))
      (avoiding Edge.links F' (edgesOf L)) c .route := by
    refine .root (⟨c, [P.conn], P.route⟩ : Root n P) (mem_avoiding.mpr ⟨?_, ?_⟩)
      (fun j hj => by simp at hj; subst hj; exact hconn c)
    · refine List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨List.mem_finRange c, ?_⟩, rfl⟩)
      simp [hcore, hcW]
    · simp only [Root.links, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.mem_singleton]
      rintro x rfl hx; exact hself _ hx rfl
  have hmid : Connected (avoiding Root.links F' (roots W))
      (avoiding Edge.links F' (edgesOf L)) a .route := by
    refine .edge (⟨c, P.route, a, [P.conn], P.route⟩ : Edge n P)
      (mem_avoiding.mpr ⟨?_, ?_⟩) hroot (fun j hj => by simp at hj; subst hj; exact hconn a)
    · simp only [edgesOf, List.mem_map]; exact ⟨(c, a), hcaL, rfl⟩
    · simp only [Edge.links, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) hx
      · exact hnot _ hx (.inl rfl)
      · exact hself _ hx rfl
  refine .edge (⟨a, P.route, e, [P.conn], P.route⟩ : Edge n P)
    (mem_avoiding.mpr ⟨?_, ?_⟩) hmid (fun j hj => by simp at hj; subst hj; exact hconn e)
  · simp only [edgesOf, List.mem_map]; exact ⟨(a, e), haeL, rfl⟩
  · simp only [Edge.links, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) hx
    · exact hnot _ hx (.inr rfl)
    · exact hself _ hx rfl

end FatTree.Exits.K20.Trial
