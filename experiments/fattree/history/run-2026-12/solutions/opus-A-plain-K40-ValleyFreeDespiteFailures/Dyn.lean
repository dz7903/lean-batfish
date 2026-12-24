import experiments.fattree.runs.trial.OStage

/-! Runs: what eventually holds forever. -/

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

attribute [local irreducible] oIdx network

section
variable {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X0 : S.States)

theorem run_succ (t : Nat) (i : Fin n) :
    S.run ψ env X0 (t + 1) i = if ψ.active (t + 1) i then
      S.update i (fun k => S.run ψ env X0 (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else S.run ψ env X0 t i := by
  rw [System.run]

/-- A property every update after `T0` establishes holds eventually forever. -/
theorem eventually_of_updates (i : Fin n) (P : S.State → Prop) (T0 : Nat)
    (h : ∀ t, T0 ≤ t → ψ.active (t + 1) i = true →
      P (S.update i (fun k => S.run ψ env X0 (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)))
    (hlive : ψ.Live i) : ∃ T, ∀ t, T ≤ t → P (S.run ψ env X0 t i) := by
  obtain ⟨t', ht', hact⟩ := hlive T0
  have key : ∀ d, P (S.run ψ env X0 (t' + d) i) := by
    intro d
    induction d with
    | zero =>
      obtain ⟨s, hs⟩ : ∃ s, t' = s + 1 := ⟨t' - 1, by omega⟩
      rw [Nat.add_zero, hs, run_succ, if_pos (hs ▸ hact)]
      exact h s (by omega) (hs ▸ hact)
    | succ d ih =>
      rw [show t' + (d + 1) = (t' + d) + 1 by omega, run_succ]
      split
      · exact h _ (by omega) ‹_›
      · exact ih
  refine ⟨t', fun t ht => ?_⟩
  have := key (t - t')
  rwa [show t' + (t - t') = t by omega] at this

/-- What eventually holds forever of a router is eventually what others read of it, over a
working link. -/
theorem reads_eventually (i k : Fin n) (P : S.State → Prop) (T : Nat)
    (hP : ∀ t, T ≤ t → P (S.run ψ env X0 t k)) (hf : ψ.Fresh i k) :
    ∃ T', ∀ s, T' ≤ s → P (S.run ψ env X0 (ψ.dataTime s i k) k) := by
  obtain ⟨t', ht'⟩ := hf T
  exact ⟨t', fun s hs => hP _ (ht' s hs)⟩

end

section
variable (ψ : Schedule network.size) (env : network.system.Env)
  (henv : ∀ t i, Quiet network i (env t i))

abbrev R (t : Nat) (i : Fin network.size) : RouterState := network.system.run ψ env network.init t i

include henv in
theorem inv_run : ∀ t (i : Fin network.size), Inv i (R ψ env t i) :=
  network.system.run_invariant_adm (Quiet network) (fun i x => Inv i x) network.init
    (fun i => inv_empty i)
    (fun i Y x hx hY => by
      have : x = #[] := hx
      subst this
      exact inv_update Y hY i) ψ env henv

/-- The router eventually selects only routes as long as its distance, forever. -/
def EvStage (i : Fin network.size) : Prop := ∃ T, ∀ t, T ≤ t → Stage i (R ψ env t i)

include henv in
theorem ev_o (i : Fin network.size) (hi : (i : Nat) = oIdx) (hlive : ∀ k, ψ.Live k)
    (hself : ψ.Fresh i i) : EvStage ψ env i := by
  obtain ⟨T1, h1⟩ := eventually_of_updates network.system ψ env network.init i
    (fun x => ∃ y ∈ x.main, y.network = dst) 0
    (fun t _ _ => by rw [henv]; exact omain_update _ i hi) (hlive i)
  obtain ⟨T2, h2⟩ := reads_eventually network.system ψ env network.init i i
    (fun x => ∃ y ∈ x.main, y.network = dst) T1 h1 hself
  exact eventually_of_updates network.system ψ env network.init i (Stage i) T2
    (fun t ht _ => by
      rw [henv]
      exact o_stage _ (fun k => inv_run ψ env henv _ k) i hi (h2 (t + 1) (by omega)))
    (hlive i)

include henv in
theorem ev_step (i j : Fin network.size) (ho : (i : Nat) ≠ oIdx) {l : BgpLink}
    (hl : l ∈ (network.routers[(i : Nat)]).bgpLinks) (hlj : l.sender = j)
    (hd : dist i = dist j + 1) (hlive : ∀ k, ψ.Live k) (hself : ψ.Fresh i i)
    (hfresh : ψ.Fresh i j) (hj : EvStage ψ env j) : EvStage ψ env i := by
  obtain ⟨T1, h1⟩ := eventually_of_updates network.system ψ env network.init i
    (fun x => ∀ l ∈ (network.routers[(i : Nat)]).bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) 0
    (fun t _ _ => by
      rw [henv]; exact conn_update _ (fun k => inv_run ψ env henv _ k) i) (hlive i)
  obtain ⟨T2, h2⟩ := reads_eventually network.system ψ env network.init i i
    (fun x => ∀ l ∈ (network.routers[(i : Nat)]).bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) T1 h1 hself
  obtain ⟨T3, h3⟩ := hj
  obtain ⟨T4, h4⟩ := reads_eventually network.system ψ env network.init i j (Stage j) T3 h3 hfresh
  exact eventually_of_updates network.system ψ env network.init i (Stage i) (T2 + T4)
    (fun t ht _ => by
      rw [henv]
      refine stage_update _ (fun k => inv_run ψ env henv _ k) i ho hl (by rw [hlj]; exact hd)
        (h2 (t + 1) (by omega) l hl) ?_
      have := h4 (t + 1) (by omega)
      rw [hlj, states_eq _ j.isLt]
      exact this)
    (hlive i)

end

end FatTree.Plain.K40.Proof
