import experiments.fattree.runs.trial.Chain

namespace FatTree.Open.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

def edgeOk (N : Network) (U : Nat → Array Route) (o : Nat) (paths : Nat → List (List Nat)) : Bool :=
  allFin N.size fun i => tier (hostOf N i) != some 0 || i.val == o ||
    (decide (5 < (paths i.val).length) && pwDisj (paths i.val) &&
      (paths i.val).all fun P => P.head? == some o && P.getLast? == some i.val && chainOk N U P)

def noSelfB (N : Network) : Bool :=
  allFin N.size fun i => N.routers[i].bgpLinks.all (·.sender != i.val)

section
variable {N : Network} {U : Nat → Array Route} {ψ : Schedule N.size} {env : N.system.Env}

theorem ea_edges (S : Setup N U ψ env) (F : List (Fin N.size × Fin N.size))
    (hlen : F.length ≤ 5)
    (hfr : ∀ u v, (u, v) ∉ bothWays N F → ψ.Fresh v u) (hself : ∀ i : Fin N.size, ψ.Fresh i i)
    (o : Fin N.size) (horig : originB N U o = true) (paths : Nat → List (List Nat))
    (hedge : edgeOk N U o paths = true) :
    ∀ i, IsEdge N i → N.system.EA ψ env N.init i Has := by
  intro i hi
  have h := allFin_spec hedge i
  have hi : tier (hostOf N i) = some 0 := hi
  simp only [hi, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have hoea := ea_origin S o horig (hself o)
  rcases h with h | ⟨⟨hl, hd⟩, hall⟩
  · have : i = o := Fin.ext h
    subst this; exact hoea
  · obtain ⟨P, hP, hfree⟩ := exists_free _ hd (vals F) (by simp [vals]; omega)
    have hPc := hall P hP
    obtain ⟨⟨hhead, hlast⟩, hch⟩ := hPc
    match P, hhead with
    | a :: P', hhead =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact chain_ea S F hfr hself P' o hch hfree hoea i hlast

end

end FatTree.Open.K12.Sol
