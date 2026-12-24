import experiments.fattree.runs.trial.Run
import experiments.fattree.spec.Spec

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

variable {P : Params}

theorem mem_bothWays {N : Network} {F : List (Fin N.size × Fin N.size)} {a b : Fin N.size} :
    (a, b) ∈ FatTree.bothWays N F ↔ (a, b) ∈ F ∨ (b, a) ∈ F := by
  unfold FatTree.bothWays
  simp only [List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hxy
    · exact Or.inr hxy
  · rintro (h | h)
    · exact ⟨(a, b), h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(b, a), h, Or.inr ⟨rfl, rfl⟩⟩

section Run

variable (hH : Hyps P) {F : List (Fin P.N.size × Fin P.N.size)}
  (hF : ∀ l ∈ F, FatTree.Link P.N l.1 l.2)
  {ψ : Schedule P.N.size} (hψ : ψ.FairExcept (FatTree.bothWays P.N F))
  {env : P.N.system.Env} (henv : ∀ t i, FatTree.Quiet P.N i (env t i))

include hH henv in
theorem inv_run : ∀ t i, Inv P i.val (P.N.system.run ψ env P.N.init t i) :=
  System.run_invariant_adm P.N.system (FatTree.Quiet P.N) (fun i x => Inv P i.val x) P.N.init
    (fun i => inv_empty i.val)
    (fun i Y x hx hY => by
      have : x = #[] := hx
      subst this
      exact inv_update hH i Y hY) ψ env henv

include hH hF hψ in
theorem self_fresh (i : Fin P.N.size) : ψ.Fresh i i := by
  refine hψ.2 i i ?_
  intro h
  rcases mem_bothWays.mp h with h | h <;>
  · obtain ⟨l, hl, hs⟩ := hF _ h
    exact ((hH.routers i).links l hl).ne hs

include hH hF hψ henv in
theorem ev_init (i : Fin P.N.size) :
    ∃ T, ∀ t, T ≤ t → Init P i (P.N.system.run ψ env P.N.init t i) :=
  eventually_update P.N.system ψ env P.N.init (hψ.1 i) (C := fun _ => True) ⟨0, fun _ _ => trivial⟩
    (fun s _ => by
      have : env s i = #[] := henv s i
      rw [this]
      exact init_update hH i _)

include hH hF hψ henv in
theorem ev_e00 : ∃ T, ∀ t, T ≤ t → Short P 0 (P.N.system.run ψ env P.N.init t P.e00) := by
  have hread := eventually_read P.N.system ψ env P.N.init (self_fresh hH hF hψ P.e00)
    (ev_init hH hF hψ henv P.e00)
  refine eventually_update P.N.system ψ env P.N.init (hψ.1 P.e00) hread (fun s hs => ?_)
  have : env s P.e00 = #[] := henv s P.e00
  rw [this]
  exact short_e00 hH _ (fun j => inv_run hH henv _ j) hs

include hH hF hψ henv in
theorem ev_hop {i : Fin P.N.size} (hi : i ≠ P.e00) {l : BgpLink}
    (hl : l ∈ P.N.routers[i.val].bgpLinks) {k : Fin P.N.size} (hk : l.sender = k.val)
    (hfresh : ψ.Fresh i k) {L : Nat} (hLD : L ≤ P.D i.val)
    (hK : ∃ T, ∀ t, T ≤ t → Short P L (P.N.system.run ψ env P.N.init t k)) :
    ∃ T, ∀ t, T ≤ t → Short P (L + 1) (P.N.system.run ψ env P.N.init t i) := by
  have h1 := eventually_read P.N.system ψ env P.N.init (self_fresh hH hF hψ i)
    (ev_init hH hF hψ henv i)
  have h2 := eventually_read P.N.system ψ env P.N.init hfresh hK
  refine eventually_update P.N.system ψ env P.N.init (hψ.1 i) (eventually_and h1 h2)
    (fun s ⟨hs1, hs2⟩ => ?_)
  have : env s i = #[] := henv s i
  rw [this]
  refine short_hop hH i _ (fun j => inv_run hH henv _ j) hs1 hi hl ?_ hLD
  rw [hk]
  have e : ∀ Y : Fin P.N.size → RouterState, P.N.states Y k.val = Y k := fun Y => states_fin Y k
  exact (e _).symm ▸ hs2

end Run

end FatTreeProof
