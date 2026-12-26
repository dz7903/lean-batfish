import experiments.fattree.runs.trial.Cert

/-!
# Soundness of the certificate

`sound`: when the network passes `globalB` and a certificate for destination `d` passes
`certB`, every edge router selects a BGP route for `d`, eventually forever, under every fair
schedule.
-/

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning LeanBatfish.Policy LeanBatfish.Theory

theorem getElem!_routers {N : Network} {i : Nat} (hi : i < N.size) :
    N.routers[i]! = N.routers[i] := by
  simp [getElem!_pos, hi]

theorem routerG_of_global {N : Network} (h : globalB N = true) (i : Fin N.size) :
    RouterG i N.routers[i] ∧ ∀ l ∈ N.routers[i].bgpLinks, l.session.reverse.additionalPaths = false := by
  simp only [globalB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.2 i i.isLt
  rw [getElem!_routers i.isLt] at this
  simp only [Bool.and_eq_true, Array.all_eq_true', Bool.not_eq_true'] at this
  exact ⟨RouterG.of this.1, this.2⟩

theorem stepCheck_of_global {N : Network} (h : globalB N = true) : LeanBatfish.Policy.Ext.S.Model.stepCheckX N = true := by
  simp only [globalB, Bool.and_eq_true] at h
  exact h.1

theorem block_states {N : Network} {b : Prefix → Bool} {U : Nat → Array Route}
    {Y : Fin N.size → RouterState} (hY : ∀ k : Fin N.size, KeepsBlock b (U k) (Y k)) :
    ∀ k : Nat, KeepsBlock b (U k) (N.states Y k) := by
  intro k
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

theorem states_fin {N : Network} (Y : Fin N.size → RouterState) (i : Fin N.size) :
    N.states Y i.val = Y i := by
  unfold Network.states
  simp

theorem states_fin' {N : Network} (Y : Fin N.size → N.system.State) (i : Fin N.size) :
    N.states Y i.val = Y i := states_fin Y i

/-- Eventually forever, for every router. -/
theorem ev_all {n : Nat} (P : Fin n → Nat → Prop) (h : ∀ i, ∃ T, ∀ t, T ≤ t → P i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, P i t := by
  suffices ∀ m, ∃ T, ∀ t, T ≤ t → ∀ i : Fin n, i.val < m → P i t by
    obtain ⟨T, hT⟩ := this n
    exact ⟨T, fun t ht i => hT t ht i i.isLt⟩
  intro m
  induction m with
  | zero => exact ⟨0, fun _ _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨T, hT⟩ := ih
    by_cases hm : m < n
    · obtain ⟨T', hT'⟩ := h ⟨m, hm⟩
      refine ⟨max T T', fun t ht i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact hT t (by omega) i hi
      · have : i = ⟨m, hm⟩ := Fin.ext hi
        subst this
        exact hT' t (by omega)
    · exact ⟨T, fun t ht i hi => hT t ht i (by omega)⟩

theorem originB_parts {N : Network} {d : Prefix} {U : Nat → Array Route} {o : Nat}
    (h : originB N d U o = true) :
    ∃ ho : o < N.size, ∃ p, N.routers[o].bgp = some p ∧
      N.routers[o].base.any (fun b => b.network == d && !b.nonRouting) = true ∧
      (U o).all (fun u => u.network != d || u.nonRouting || originatesB N.routers[o] p d u) = true ∧
      (U o).all (fun g => !isG d g || selfKeepB N.routers[o] g) = true := by
  unfold originB at h
  split at h
  · rename_i r hr
    obtain ⟨ho, rfl⟩ := Array.getElem?_eq_some_iff.mp hr
    split at h
    · rename_i p hp
      simp only [Bool.and_eq_true] at h
      exact ⟨ho, p, hp, h.1.1, h.1.2, h.2⟩
    · cases h
  · cases h

theorem keepMode_of_self {d : Prefix} {U : Nat → Array Route} {r : Router} {i : Nat}
    (hidx : r.index = i) (h : (U i).all (fun g => !isG d g || selfKeepB r g) = true) :
    keepModeB d U r = true := by
  unfold keepModeB
  rw [hidx, h]
  rfl

theorem sound (N : Network) (hgl : globalB N = true) (d : Prefix) (U : Nat → Array Route)
    (par : Nat → Option Nat) (rank : Nat → Nat) (o : Nat)
    (hc : certB N d U par rank o = true) :
    N.system.EventuallyStable (FatTree.Quiet N) N.init (FatTree.Reach.Requirement N d) := by
  intro ψ hψ env henv
  have henv' : ∀ t i, env t i = #[] := henv
  have hstep := stepCheck_of_global hgl
  simp only [certB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨hblk, horig⟩, hnodes⟩ := hc
  have hblk' : ∀ i : Fin N.size, N.blockRouterCheck (dBlock d) U noMenu N.routers[i] = true :=
    fun i => (Array.all_eq_true'.mp hblk) _ (Array.getElem_mem _)
  have hupd : ∀ (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input), x = #[] →
      ∃ st, N.routers[i].step N.routers (N.states Y) #[] = .ok st ∧
        N.system.update i Y x = st := by
    intro i Y x hx; subst hx; exact LeanBatfish.Policy.Ext.S.Model.update_ok N hstep i Y #[] (by simp)
  have hstepblock : ∀ (i : Fin N.size) (Y : Fin N.size → RouterState) (st : RouterState),
      (∀ k : Fin N.size, KeepsBlock (dBlock d) (U k) (Y k)) →
      N.routers[i].step N.routers (N.states Y) #[] = .ok st → KeepsBlock (dBlock d) (U i) st := by
    intro i Y st hY h
    have hidx := (routerG_of_global hgl i).1.index
    have := step_block (menu := noMenu) h (hblk' i) (by rw [hidx]; exact block_states hY i)
      (by simp) (fun l _ => block_states hY _) (fun l _ => block_states hY _)
      (fun l _ => block_states hY _)
    rwa [hidx] at this
  have hinv : ∀ t (i : Fin N.size), KeepsBlock (dBlock d) (U i) (N.system.run ψ env N.init t i) :=
    System.run_invariant_adm N.system (FatTree.Quiet N) (fun i x => KeepsBlock (dBlock d) (U i) x)
      N.init (fun _ => keepsBlock_empty)
      (fun i Y x hx hY => by
        obtain ⟨st, h, he⟩ := hupd i Y x hx
        rw [he]; exact hstepblock i Y st hY h) ψ env henv
  -- What an update at time `t + 1` gives.
  have hpost : ∀ t (i : Fin N.size), ∃ st,
      N.routers[i].step N.routers
        (N.states fun k => N.system.run ψ env N.init (ψ.dataTime (t + 1) i k) k) #[] = .ok st ∧
      N.system.update i (fun k => N.system.run ψ env N.init (ψ.dataTime (t + 1) i k) k)
        (env (t + 1) i) = st ∧ KeepsBlock (dBlock d) (U i) st := by
    intro t i
    obtain ⟨st, h, he⟩ := hupd i _ _ (henv' _ _)
    exact ⟨st, h, he, hstepblock i _ st (fun k => hinv _ k) h⟩
  -- Next hops resolve, eventually.
  have hconnEv : ∀ i : Fin N.size, ∃ T, ∀ t, T ≤ t →
      ConnOK N.routers[i] (N.system.run ψ env N.init t i) := by
    intro i
    refine eventually_of_reads N.system ψ hψ env N.init i (fun _ _ => True) [] (by simp) _ ?_
    intro t _
    obtain ⟨st, h, he, _⟩ := hpost t i
    rw [he]; exact conn_after (routerG_of_global hgl i).1 h
  -- The target at each router.
  let Q : Fin N.size → RouterState → Prop := fun i x =>
    (∃ b ∈ x.bgpBest, b.network = d) ∧ (keepModeB d U N.routers[i] = true → Good d (U i) N.routers[i] x)
  -- The origin.
  obtain ⟨ho, p, hp, hbase, hall1, hall2⟩ := originB_parts horig
  have hgo := (routerG_of_global hgl ⟨o, ho⟩).1
  have hmainEv : ∃ T, ∀ t, T ≤ t → MainD N.routers[o] p d (N.system.run ψ env N.init t ⟨o, ho⟩) := by
    refine eventually_of_reads N.system ψ hψ env N.init ⟨o, ho⟩ (fun _ _ => True) [] (by simp) _ ?_
    intro t _
    obtain ⟨st, h, he, hb⟩ := hpost t ⟨o, ho⟩
    rw [he]; exact mainD_after hgo h hp hbase hall1 hb
  have horigEv : ∃ T, ∀ t, T ≤ t → Q ⟨o, ho⟩ (N.system.run ψ env N.init t ⟨o, ho⟩) := by
    refine eventually_of_reads N.system ψ hψ env N.init ⟨o, ho⟩
      (fun _ x => MainD N.routers[o] p d x) [⟨o, ho⟩] (by simpa using hmainEv) _ ?_
    intro t hread
    obtain ⟨st, h, he, hb⟩ := hpost t ⟨o, ho⟩
    rw [he]
    have hmd := hread ⟨o, ho⟩ (by simp)
    have hbest := best_at_origin hgo h hp (by rw [hgo.index, states_fin']; exact hmd)
    exact ⟨hbest, fun hm => good_after hgo h hm hb hbest⟩
  -- Every router of the tree, by rank.
  have htree : ∀ m, ∀ i : Fin N.size, (i.val = o ∨ (par i).isSome = true) → rank i ≤ m →
      ∃ T, ∀ t, T ≤ t → Q i (N.system.run ψ env N.init t i) := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
    intro i hcov hrank
    by_cases hio : i.val = o
    · have : i = ⟨o, ho⟩ := Fin.ext hio
      subst this; exact horigEv
    have hcov' : (par i).isSome = true := hcov.resolve_left hio
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hcov'
    have hn := (hnodes i i.isLt).1
    rw [getElem!_routers i.isLt, hj] at hn
    simp only [Bool.and_eq_true] at hn
    obtain ⟨hedge, hlink⟩ := hn
    unfold edgeB at hedge
    split at hedge
    · cases hedge
    rename_i l hl
    rw [hl] at hlink
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hlink
    obtain ⟨hlt, hpcov⟩ := hlink
    split at hedge
    · cases hedge
    rename_i k hk
    simp only [Bool.and_eq_true] at hedge
    obtain ⟨hmodek, hall⟩ := hedge
    obtain ⟨hks, rfl⟩ := Array.getElem?_eq_some_iff.mp hk
    let kf : Fin N.size := ⟨l.sender, hks⟩
    have hki : kf ≠ i := by
      intro he; have : l.sender = i.val := congrArg Fin.val he
      rw [this] at hlt; exact Nat.lt_irrefl _ hlt
    obtain ⟨Tk, hTk⟩ := ih (rank l.sender) (by omega) kf hpcov (Nat.le_refl _)
    have hgi := routerG_of_global hgl i
    have hlm : l ∈ N.routers[i].bgpLinks := by
      obtain ⟨hj', rfl⟩ := Array.getElem?_eq_some_iff.mp hl
      exact Array.getElem_mem hj'
    refine eventually_of_reads N.system ψ hψ env N.init i
      (fun j x => (j = kf → Good d (U kf) N.routers[kf] x) ∧ (j = i → ConnOK N.routers[i] x))
      [kf, i] ?_ _ ?_
    · intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · exact ⟨Tk, fun t ht => ⟨fun _ => (hTk t ht).2 hmodek, fun h => absurd h hki⟩⟩
      · obtain ⟨Tc, hTc⟩ := hconnEv j
        exact ⟨Tc, fun t ht => ⟨fun h => absurd h.symm hki, fun _ => hTc t ht⟩⟩
    · intro t hread
      obtain ⟨st, h, he, hb⟩ := hpost t i
      rw [he]
      have hgood := (hread kf (by simp)).1 rfl
      have hconn := (hread i (by simp)).2 rfl
      have hbest := best_from_parent (U := U) (d := d) hgi.1 h hl hk
        (routerG_of_global hgl kf).1 (hgi.2 l hlm) hall
        (by have h' := states_fin' (fun k => N.system.run ψ env N.init (ψ.dataTime (t + 1) i k) k) kf; erw [h']; exact hgood)
        (by rw [hgi.1.index, states_fin']; exact hconn)
      exact ⟨hbest, fun hm => good_after hgi.1 h hm hb hbest⟩
  -- Every edge router.
  refine ev_all (fun i t => FatTree.IsEdge N i →
      ∃ r, FatTree.Selects (N.system.run ψ env N.init t i) d r) ?_
  intro i
  by_cases he : FatTree.IsEdge N i
  · have hn := (hnodes i i.isLt).2
    rw [getElem!_routers i.isLt] at hn
    have hedge : isEdgeB N.routers[i.val] = true := by
      simp only [isEdgeB, beq_iff_eq]; exact he
    rw [hedge] at hn
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hn
    obtain ⟨T, hT⟩ := htree (rank i) i hn (Nat.le_refl _)
    exact ⟨T, fun t ht _ => by
      obtain ⟨b, hb, hbd⟩ := (hT t ht).1
      exact ⟨b, hb, hbd⟩⟩
  · exact ⟨0, fun _ _ h => absurd h he⟩

end Trial
