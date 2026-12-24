import experiments.fattree.runs.trial.Chain
import experiments.fattree.spec.Properties.ReachDespiteFailures

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

variable {P : Params}

/-- A chain of routers from `v`, each reading the previous one over a working link. -/
def ChainOK (P : Params) (F : List (Fin P.N.size × Fin P.N.size)) :
    Fin P.N.size → Nat → List (Fin P.N.size) → Prop
  | _, _, [] => True
  | v, L, u :: rest => u ≠ P.e00 ∧ (∃ l ∈ P.N.routers[u.val].bgpLinks, l.sender = v.val) ∧
      L ≤ P.D u.val ∧ (v, u) ∉ FatTree.bothWays P.N F ∧ ChainOK P F u (L + 1) rest

theorem chain_ev (hH : Hyps P) {F : List (Fin P.N.size × Fin P.N.size)}
    (hF : ∀ l ∈ F, FatTree.Link P.N l.1 l.2)
    {ψ : Schedule P.N.size} (hψ : ψ.FairExcept (FatTree.bothWays P.N F))
    {env : P.N.system.Env} (henv : ∀ t i, FatTree.Quiet P.N i (env t i)) :
    ∀ (vs : List (Fin P.N.size)) (v : Fin P.N.size) (L : Nat), ChainOK P F v L vs →
      (∃ T, ∀ t, T ≤ t → Short P L (P.N.system.run ψ env P.N.init t v)) →
      ∃ T, ∀ t, T ≤ t → Short P (L + vs.length) (P.N.system.run ψ env P.N.init t (vs.getLastD v))
  | [], v, L, _, h => by simpa using h
  | u :: rest, v, L, ⟨hu, ⟨l, hl, hs⟩, hLD, hnot, hrest⟩, h => by
    have hu' := ev_hop hH hF hψ henv hu hl hs (hψ.2 v u hnot) hLD h
    have := chain_ev hH hF hψ henv rest u (L + 1) hrest hu'
    simp only [List.getLastD_cons, List.length_cons]
    rw [show L + (rest.length + 1) = L + 1 + rest.length by omega]
    exact this

/-- The consecutive pairs of a list. -/
def pairs {α : Type} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: pairs (b :: rest)
  | _ => []

/-- The index of the first path of `ps` that has the link between `a` and `b`. -/
def planeOfL {n : Nat} (e0 : Fin n) (ps : List (List (Fin n))) (a b : Fin n) : Option Nat :=
  ps.findIdx? fun path =>
    (pairs (e0 :: path)).any fun ab => (ab.1 == a && ab.2 == b) || (ab.1 == b && ab.2 == a)

/-- The plane of a link for edge router `e`: the first `j` whose path has it. -/
def planeOf (P : Params) (pathFor : Fin P.N.size → Nat → List (Fin P.N.size)) (e a b : Fin P.N.size) :
    Option Nat :=
  planeOfL P.e00 ((List.range 20).map (pathFor e)) a b

theorem planeOf_symm (pathFor : Fin P.N.size → Nat → List (Fin P.N.size)) (e a b : Fin P.N.size) :
    planeOf P pathFor e a b = planeOf P pathFor e b a := by
  unfold planeOf planeOfL
  congr 1
  funext path
  congr 1
  funext ab
  rw [Bool.or_comm]

/-- A chain without failures, as computation checks it. -/
def TopoOK (P : Params) : Fin P.N.size → Nat → List (Fin P.N.size) → Prop
  | _, _, [] => True
  | v, L, u :: rest => u ≠ P.e00 ∧ (∃ l ∈ P.N.routers[u.val].bgpLinks, l.sender = v.val) ∧
      L ≤ P.D u.val ∧ TopoOK P u (L + 1) rest

theorem chainOK_of {F : List (Fin P.N.size × Fin P.N.size)} :
    ∀ (vs : List (Fin P.N.size)) (v : Fin P.N.size) (L : Nat), TopoOK P v L vs →
      (∀ ab ∈ pairs (v :: vs), ab ∉ F ∧ (ab.2, ab.1) ∉ F) → ChainOK P F v L vs
  | [], _, _, _, _ => trivial
  | u :: rest, v, L, ⟨h1, h2, h3, h4⟩, hp => by
    refine ⟨h1, h2, h3, ?_, chainOK_of rest u (L + 1) h4 fun ab hab => hp ab ?_⟩
    · intro hm
      obtain ⟨n1, n2⟩ := hp (v, u) (by simp [pairs])
      rcases mem_bothWays.mp hm with h | h
      · exact n1 h
      · exact n2 h
    · cases rest with
      | nil => simp [pairs] at hab
      | cons w rest' => simp only [pairs] at hab ⊢; exact List.mem_cons_of_mem _ hab

/-- The topology the proof needs, for edge router `e`: 20 plane paths from `edge0_0`, each
ending at `e`, each a valid chain, and each link in exactly the plane whose path has it. -/
def EdgePaths (P : Params) (pathFor : Fin P.N.size → Nat → List (Fin P.N.size)) (e : Fin P.N.size) :
    Prop :=
  ∀ j, j ≤ 19 → TopoOK P P.e00 0 (pathFor e j) ∧ (pathFor e j).getLastD P.e00 = e ∧
    ∀ ab ∈ pairs (P.e00 :: pathFor e j), planeOf P pathFor e ab.1 ab.2 = some j

theorem edge_ev (hH : Hyps P) (pathFor : Fin P.N.size → Nat → List (Fin P.N.size))
    {F : List (Fin P.N.size × Fin P.N.size)} (hF : ∀ l ∈ F, FatTree.Link P.N l.1 l.2)
    (hk : F.length ≤ 19)
    {ψ : Schedule P.N.size} (hψ : ψ.FairExcept (FatTree.bothWays P.N F))
    {env : P.N.system.Env} (henv : ∀ t i, FatTree.Quiet P.N i (env t i))
    (e : Fin P.N.size) (he : EdgePaths P pathFor e) :
    ∃ T, ∀ t, T ≤ t → ∃ L, Short P L (P.N.system.run ψ env P.N.init t e) := by
  obtain ⟨j, hj, hjn⟩ := exists_not_mem 19 (F.filterMap fun ab => planeOf P pathFor e ab.1 ab.2)
    (by have := List.length_filterMap_le (fun ab => planeOf P pathFor e ab.1 ab.2) F; omega)
  obtain ⟨htopo, hlast, hplane⟩ := he j hj
  have hchain : ChainOK P F P.e00 0 (pathFor e j) := by
    refine chainOK_of _ _ _ htopo fun ab hab => ⟨fun hm => ?_, fun hm => ?_⟩
    · exact hjn (List.mem_filterMap.mpr ⟨ab, hm, hplane ab hab⟩)
    · refine hjn (List.mem_filterMap.mpr ⟨(ab.2, ab.1), hm, ?_⟩)
      rw [planeOf_symm]; exact hplane ab hab
  obtain ⟨T, hT⟩ := chain_ev hH hF hψ henv _ _ _ hchain (ev_e00 hH hF hψ henv)
  rw [hlast] at hT
  exact ⟨T, fun t ht => ⟨_, hT t ht⟩⟩

/-- **The theorem, for any network with the facts checked.** -/
theorem reach_of (hH : Hyps P) (hdst : P.dst = FatTree.dst)
    (pathFor : Fin P.N.size → Nat → List (Fin P.N.size))
    (hpaths : ∀ e, FatTree.IsEdge P.N e → e ≠ P.e00 → EdgePaths P pathFor e)
    (F : List (Fin P.N.size × Fin P.N.size)) (hF : ∀ l ∈ F, FatTree.Link P.N l.1 l.2)
    (hk : F.length ≤ 19) :
    P.N.system.EventuallyStableExcept (FatTree.bothWays P.N F) (FatTree.Quiet P.N) P.N.init
      (FatTree.ReachDespiteFailures.Requirement P.N) := by
  intro ψ hψ env henv
  have hall : ∀ i : Fin P.N.size, ∃ T, ∀ t, T ≤ t →
      (FatTree.IsEdge P.N i → ∃ r, FatTree.Selects (P.N.system.run ψ env P.N.init t i) r) := by
    intro i
    have short_sel : ∀ L x, Short P L x → ∃ r, FatTree.Selects x r := by
      rintro L x ⟨⟨y, hy, hyd⟩, _⟩
      exact ⟨y, hy, by rw [hyd, hdst]⟩
    by_cases hi : i = P.e00
    · subst hi
      obtain ⟨T, hT⟩ := ev_e00 hH hF hψ henv
      exact ⟨T, fun t ht _ => short_sel _ _ (hT t ht)⟩
    · by_cases hie : FatTree.IsEdge P.N i
      · obtain ⟨T, hT⟩ := edge_ev hH pathFor hF hk hψ henv i (hpaths i hie hi)
        exact ⟨T, fun t ht _ => by obtain ⟨L, h⟩ := hT t ht; exact short_sel _ _ h⟩
      · exact ⟨0, fun _ _ h => absurd h hie⟩
  obtain ⟨T, hT⟩ := eventually_all hall
  exact ⟨T, fun t ht i hi => hT t ht i hi⟩

end FatTreeProof
