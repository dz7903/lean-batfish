import experiments.fattree.runs.trial.Live

/-!
# Runs: the invariant at every time, and routes for `p` from some time on
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

theorem run_succ_gen {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X : S.States) (t : Nat)
    (i : Fin n) :
    S.run ψ env X (t + 1) i = if ψ.active (t + 1) i then
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else S.run ψ env X t i := by
  rw [System.run]

section
variable (ψ : Schedule N.size) (env : N.system.Env)

abbrev R (t : Nat) : Fin N.size → RouterState := N.system.run ψ env N.init t

theorem run_succ (t : Nat) (i : Fin N.size) :
    R ψ env (t + 1) i = if ψ.active (t + 1) i then
      N.system.update i (fun k => R ψ env (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else R ψ env t i := by
  exact run_succ_gen N.system ψ env N.init t i

/-- A property of a router's state that every update from time `t0` on gives, and that holds at
`t0`, holds from `t0` on. -/
theorem persist (i : Fin N.size) (Q : RouterState → Prop) (t0 : Nat) (h0 : Q (R ψ env t0 i))
    (hupd : ∀ t, t0 ≤ t → ψ.active (t + 1) i = true →
      Q (N.system.update i (fun k => R ψ env (ψ.dataTime (t + 1) i k) k) (env (t + 1) i))) :
    ∀ t, t0 ≤ t → Q (R ψ env t i) := by
  intro t ht
  induction t with
  | zero => have : t0 = 0 := by omega
            subst this; exact h0
  | succ t ih =>
    rcases Nat.lt_or_ge t t0 with hlt | hge
    · have : t0 = t + 1 := by omega
      subst this; exact h0
    · rw [run_succ]
      split
      · exact hupd t hge ‹_›
      · exact ih hge

end


section
variable {S : List Nat} (hms : maskOf S ∈ masks) {p : Prefix} (hp : External p)
  (ψ : Schedule N.size) (hfair : ψ.Fair) (env : N.system.Env)
  (henv : ∀ t i, Announced N p S [] i (env t i))
include hms hp henv hfair

/-- **The invariant holds at every time.** -/
theorem inv_always : ∀ t (i : Fin N.size), Inv S p i (R ψ env t i) := by
  intro t i
  exact System.run_invariant_adm N.system (Announced N p S []) (fun i x => Inv S p i x) N.init
    (fun i => inv_empty S p i) (fun i Y x hx hY => update_inv hms hp i Y x hx hY) ψ env henv t i

/-- The states router `i` reads when it updates at time `t + 1`. -/
abbrev reads (t : Nat) (i : Fin N.size) : Fin N.size → RouterState :=
  fun k => R ψ env (ψ.dataTime (t + 1) i k) k

theorem update_step (t : Nat) (i : Fin N.size) : ∃ st,
    N.routers[i].step N.routers (N.states (reads ψ env t i)) (env (t + 1) i) = .ok st ∧
    N.system.update i (reads ψ env t i) (env (t + 1) i) = st :=
  LeanBatfish.NF2.Model.update_ok N stepCheck_ok i _ _ (announced_nh (henv (t + 1) i))


theorem conn_eventually (i : Fin N.size) : ∃ a, ∀ t, a ≤ t → Conn i (R ψ env t i) := by
  obtain ⟨a, ha0, ha⟩ := hfair.1 i 0
  obtain ⟨t0, rfl⟩ : ∃ t0, a = t0 + 1 := ⟨a - 1, by omega⟩
  refine ⟨t0 + 1, persist ψ env i (Conn i) (t0 + 1) ?_ ?_⟩
  · rw [run_succ, if_pos ha]
    obtain ⟨st, hst, hup⟩ := update_step hms hp ψ hfair env henv t0 i
    rw [hup]; exact step_conn i hp hst
  · intro t _ _
    obtain ⟨st, hst, hup⟩ := update_step hms hp ψ hfair env henv t i
    rw [hup]; exact step_conn i hp hst

/-- A router whose updates from some time on always have a candidate for `p` holds a route for
`p` from some time on. -/
theorem eventually_of_cand (i : Fin N.size) (D : Nat)
    (hcand : ∀ t, D ≤ t → ∀ bp cands, N.routers[i].bgp = some bp →
      N.routers[i].bgpCandidates N.routers bp (N.states (reads ψ env t i)) (N.states (reads ψ env t i) i)
        (Rib.ofRoutes (N.states (reads ψ env t i) i).main) (env (t + 1) i) = .ok cands →
      ∃ y ∈ cands, y.network = p) :
    ∃ T, ∀ t, T ≤ t → HasRoute p (R ψ env t i) := by
  have hstep : ∀ t, D ≤ t → HasRoute p (N.system.update i (reads ψ env t i) (env (t + 1) i)) := by
    intro t ht
    obtain ⟨st, hst, hup⟩ := update_step hms hp ψ hfair env henv t i
    rw [hup]
    exact step_route hms hp i _ _ (henv (t + 1) i) (fun k => inv_always hms hp ψ hfair env henv _ k) hst
      (hcand t ht)
  obtain ⟨b, hb, hba⟩ := hfair.1 i D
  obtain ⟨t0, rfl⟩ : ∃ t0, b = t0 + 1 := ⟨b - 1, by omega⟩
  refine ⟨t0 + 1, persist ψ env i (HasRoute p) (t0 + 1) ?_ ?_⟩
  · rw [run_succ, if_pos hba]; exact hstep t0 (by omega)
  · intro t ht _; exact hstep t (by omega)


theorem states_reads (t : Nat) (i k : Fin N.size) :
    N.states (reads ψ env t i) k = R ψ env (ψ.dataTime (t + 1) i k) k := by
  rw [states_eq _ k k.isLt]

/-- Fair reads: from some time on, what `i` reads of `k` is at least as recent as `a`. -/
theorem fresh (i k : Fin N.size) (a : Nat) : ∃ D, ∀ t, D ≤ t → a ≤ ψ.dataTime (t + 1) i k := by
  obtain ⟨D, hD⟩ := hfair.2 i k a
  exact ⟨D, fun t ht => hD (t + 1) (by omega)⟩

/-- **Cores** hold a route for `p` from some time on. -/
theorem core_eventually (i : Fin N.size) (hrole : roleOf i = 2) :
    ∃ T, ∀ t, T ≤ t → HasRoute p (R ψ env t i) := by
  obtain ⟨a, ha⟩ := conn_eventually hms hp ψ hfair env henv i
  obtain ⟨D, hD⟩ := fresh hms hp ψ hfair env henv i i a
  refine eventually_of_cand hms hp ψ hfair env henv i D (fun t ht bp cands _ hc => ?_)
  have hX := states_reads hms hp ψ hfair env henv t i i
  exact cand_core hms hp i hrole _ _ (henv (t + 1) i)
    (by rw [hX]; exact (inv_always hms hp ψ hfair env henv _ i).1)
    (by rw [hX]; exact ha _ (hD t ht)) bp cands hc

/-- Over a live link from a router that holds a route for `p` from some time on, the receiver
holds one from some time on. -/
theorem link_eventually (i : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks)
    (hlive : (masks.all fun ms => liveCheck ms i l) = true) (hsl : l.sender < N.size)
    (hk : ∃ T, ∀ t, T ≤ t → HasRoute p (R ψ env t ⟨l.sender, hsl⟩)) :
    ∃ T, ∀ t, T ≤ t → HasRoute p (R ψ env t i) := by
  obtain ⟨a, ha⟩ := conn_eventually hms hp ψ hfair env henv i
  obtain ⟨Tk, hTk⟩ := hk
  obtain ⟨D1, hD1⟩ := fresh hms hp ψ hfair env henv i i a
  obtain ⟨D2, hD2⟩ := fresh hms hp ψ hfair env henv i ⟨l.sender, hsl⟩ Tk
  refine eventually_of_cand hms hp ψ hfair env henv i (max D1 D2) (fun t ht bp cands _ hc => ?_)
  have hX := states_reads hms hp ψ hfair env henv t i i
  have hXk := states_reads hms hp ψ hfair env henv t i ⟨l.sender, hsl⟩
  exact cand_link hms i hl hlive _ _
    (by show HasRoute p (N.states (reads ψ env t i) (⟨l.sender, hsl⟩ : Fin N.size))
        rw [hXk]; exact hTk _ (hD2 t (by omega)))
    (by show Inv S p (⟨l.sender, hsl⟩ : Fin N.size) (N.states (reads ψ env t i) (⟨l.sender, hsl⟩ : Fin N.size))
        rw [hXk]; exact inv_always hms hp ψ hfair env henv _ _)
    (by rw [hX]; exact (inv_always hms hp ψ hfair env henv _ i).1)
    (by rw [hX]; exact ha _ (hD1 t (by omega))) bp cands hc

/-- **Every router** holds a route for `p` from some time on. -/
theorem all_eventually (i : Fin N.size) : ∃ T, ∀ t, T ≤ t → HasRoute p (R ψ env t i) := by
  -- by tier: cores, then aggregation routers, then edge routers
  have hcore : ∀ k : Fin N.size, roleOf k = 2 → ∃ T, ∀ t, T ≤ t → HasRoute p (R ψ env t k) :=
    fun k hk => core_eventually hms hp ψ hfair env henv k hk
  have hstep : ∀ (r : Nat), (∀ k : Fin N.size, roleOf k = r + 1 → ∃ T, ∀ t, T ≤ t → HasRoute p (R ψ env t k)) →
      ∀ k : Fin N.size, roleOf k = r → r ≠ 2 → ∃ T, ∀ t, T ≤ t → HasRoute p (R ψ env t k) := by
    intro r ih k hk hr
    have h := live_links k (by rw [hk]; exact hr)
    obtain ⟨l, hl, hl2⟩ := Array.any_eq_true'.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at hl2
    obtain ⟨hrole, hlive⟩ := hl2
    have hsl := (link_shape hl).1
    exact link_eventually hms hp ψ hfair env henv k hl hlive hsl (ih ⟨l.sender, hsl⟩ (by rw [← hk]; exact hrole))
  have h1 : ∀ k : Fin N.size, roleOf k = 1 → ∃ T, ∀ t, T ≤ t → HasRoute p (R ψ env t k) :=
    fun k hk => hstep 1 hcore k hk (by decide)
  have h0 : ∀ k : Fin N.size, roleOf k = 0 → ∃ T, ∀ t, T ≤ t → HasRoute p (R ψ env t k) :=
    fun k hk => hstep 0 h1 k hk (by decide)
  have hr := roleOf_mem i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h
  · exact h0 i h
  · exact h1 i h
  · exact hcore i h

theorem all_eventually_list : ∀ L : List (Fin N.size), ∃ T, ∀ t, T ≤ t → ∀ i ∈ L, HasRoute p (R ψ env t i) := by
  intro L
  induction L with
  | nil => exact ⟨0, fun _ _ i hi => by simp at hi⟩
  | cons i L ih =>
    obtain ⟨T1, h1⟩ := all_eventually hms hp ψ hfair env henv i
    obtain ⟨T2, h2⟩ := ih
    refine ⟨max T1 T2, fun t ht k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact h1 t (by omega)
    · exact h2 t (by omega) k hk

end

end FatTreeProof
