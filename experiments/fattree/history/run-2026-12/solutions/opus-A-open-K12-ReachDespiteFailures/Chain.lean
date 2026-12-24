import experiments.fattree.runs.trial.Steps2
import experiments.fattree.runs.trial.Pigeon

namespace FatTree.Open.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

/-- The hypotheses the liveness argument works under. -/
structure Setup (N : Network) (U : Nat → Array Route) (ψ : Schedule N.size) (env : N.system.Env) :
    Prop where
  hstep : N.stepCheck = true
  hblock : N.routers.all (fun r => N.blockRouterCheck blk U (fun _ _ => #[]) r) = true
  hidx : idxOk N = true
  hwan : N.routers.all wanB = true
  henv : ∀ t i, FatTree.Open N i (env t i)
  hlive : ∀ i, ψ.Live i

section
variable {N : Network} {U : Nat → Array Route} {ψ : Schedule N.size} {env : N.system.Env}

theorem Setup.inv (S : Setup N U ψ env) : ∀ t i, Inv U i (N.system.run ψ env N.init t i) :=
  inv_run U S.hstep S.hblock S.hidx S.hwan ψ env S.henv

theorem ea_boot (S : Setup N U ψ env) (i : Fin N.size) :
    N.system.EA ψ env N.init i (Boot N.routers[i]) :=
  N.system.ea_of_deps (FatTree.Open N) ψ env S.henv N.init (Inv U) S.inv i (S.hlive i) []
    (by simp) (by simp) _ (fun Y x hx _ _ => boot_update S.hstep i Y x hx)

theorem ea_origin (S : Setup N U ψ env) (o : Fin N.size) (horig : originB N U o = true)
    (hself : ψ.Fresh o o) : N.system.EA ψ env N.init o Has :=
  N.system.ea_of_deps (FatTree.Open N) ψ env S.henv N.init (Inv U) S.inv o (S.hlive o)
    [(o, Boot N.routers[o])]
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; exact hself)
    (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; exact ea_boot S o)
    Has (fun Y x hx hY hD => has_origin U S.hstep S.hblock S.hidx S.hwan o horig Y x hx hY
      (hD _ (List.Mem.head _)))

theorem ea_link (S : Setup N U ψ env) (k i : Fin N.size) (hl : linkB N U k i = true)
    (hn : normalB N U i = true) (hself : ψ.Fresh i i) (hki : ψ.Fresh i k)
    (hk : N.system.EA ψ env N.init k Has) : N.system.EA ψ env N.init i Has :=
  N.system.ea_of_deps (FatTree.Open N) ψ env S.henv N.init (Inv U) S.inv i (S.hlive i)
    [(i, Boot N.routers[i]), (k, Has)]
    (by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact hself
      · exact hki)
    (by
      intro d hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · exact ea_boot S i
      · exact hk)
    Has (fun Y x hx hY hD => has_normal U S.hstep S.hblock S.hidx S.hwan i hn Y x hx hY
      (hD _ (List.Mem.head _)) k hl (hD _ (List.Mem.tail _ (List.Mem.head _))))

def chainOk (N : Network) (U : Nat → Array Route) : List Nat → Bool
  | a :: b :: rest => (decide (b < N.size) && linkB N U a b && normalB N U b) && chainOk N U (b :: rest)
  | _ => true

def vals (F : List (Fin N.size × Fin N.size)) : List (Nat × Nat) := F.map fun l => (l.1.val, l.2.val)

theorem not_mem_bothWays {F : List (Fin N.size × Fin N.size)} {a b : Fin N.size}
    (h : (vals F).any (fun l => norm l == norm (a.val, b.val)) = false) :
    (a, b) ∉ bothWays N F := by
  intro hm
  unfold bothWays at hm
  obtain ⟨⟨u, v⟩, hl, hm⟩ := List.mem_flatMap.mp hm
  have hl' : (u.val, v.val) ∈ vals F := List.mem_map.mpr ⟨_, hl, rfl⟩
  have : norm (u.val, v.val) = norm (a.val, b.val) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp only [norm, Nat.min_comm, Nat.max_comm]
  have := List.any_eq_false.mp h _ hl'
  simp_all

theorem chain_ea (S : Setup N U ψ env) (F : List (Fin N.size × Fin N.size))
    (hfr : ∀ u v, (u, v) ∉ bothWays N F → ψ.Fresh v u) (hself : ∀ i : Fin N.size, ψ.Fresh i i) :
    ∀ (P : List Nat) (a : Fin N.size), chainOk N U (a.val :: P) = true →
      hits (vals F) (a.val :: P) = false → N.system.EA ψ env N.init a Has →
      ∀ b : Fin N.size, (a.val :: P).getLast? = some b.val → N.system.EA ψ env N.init b Has := by
  intro P
  induction P with
  | nil =>
    intro a _ _ ha b hb
    simp only [List.getLast?_singleton, Option.some.injEq] at hb
    have : a = b := Fin.ext hb
    subst this; exact ha
  | cons c P ih =>
    intro a hc hh ha b hb
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hcs, hl⟩, hn⟩, hc⟩ := hc
    let c' : Fin N.size := ⟨c, hcs⟩
    have hh' : hits (vals F) (c :: P) = false ∧
        (vals F).any (fun l => norm l == norm (a.val, c)) = false := by
      simp only [hits, edges, List.any_cons, Bool.or_eq_false_iff] at hh
      exact ⟨by simpa [hits] using hh.2, hh.1⟩
    have hfresh : ψ.Fresh c' a := hfr a c' (not_mem_bothWays (b := c') hh'.2)
    have hc'ea := ea_link S a c' hl hn (hself c') hfresh ha
    exact ih c' hc hh'.1 hc'ea b (by simpa [List.getLast?_cons_cons] using hb)

end

end FatTree.Open.K12.Sol
