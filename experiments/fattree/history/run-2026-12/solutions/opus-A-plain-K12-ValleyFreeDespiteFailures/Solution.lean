import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Dynamics

/-!
# VF. Edge routers keep valley-free paths to the destination when links fail (12 pods, `plain`)

Safety (`Inv`, at every time): a route for the destination that a router selects has an AS path
that is a walk to `edge0_0` in the session graph. Liveness: every edge router has six
link-disjoint chains of increasing distance from `edge0_0`; at most five failed links miss one
of them, and along it every router eventually selects only routes of AS-path length equal to
its distance. Such a walk, at an edge router, is a shortest path, and shortest paths to edge
routers are valley-free (checked by computation).
-/

namespace FatTree.Plain.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree.Plain.K12.Sol

theorem uniform_time {n : Nat} (Q : Fin n → Nat → Prop) (h : ∀ i, ∃ T, ∀ t, T ≤ t → Q i t) :
    ∃ T, ∀ t, T ≤ t → ∀ i, Q i t := by
  have : ∀ l : List (Fin n), ∃ T, ∀ i ∈ l, ∀ t, T ≤ t → Q i t := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a as ih =>
      obtain ⟨T1, h1⟩ := ih
      obtain ⟨T2, h2⟩ := h a
      refine ⟨max T1 T2, fun i hi t ht => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h2 t (by omega)
      · exact h1 i hi t (by omega)
  obtain ⟨T, hT⟩ := this (List.finRange n)
  exact ⟨T, fun t ht i => hT i (List.mem_finRange i) t ht⟩

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (EdgeValleyFreeDespiteFailures.Requirement network) := by
  intro ψ hψ env henv
  obtain ⟨hlive, hfresh⟩ := hψ
  have henv' : ∀ s i, env s i = #[] := fun s i => henv s i
  have hinv := inv_run ψ henv
  have hself : ∀ i, ψ.Fresh i i := fun i => hfresh i i (not_self_bothWays hF i)
  -- Every router eventually keeps its connected routes.
  have hbase : ∀ i : Fin network.size, ∃ T, ∀ t, T ≤ t → BaseIn i (Xs ψ env t i) := fun i =>
    ev_update ψ (hlive i) _ 0 (fun s _ _ => by rw [henv' s i]; exact base_step i _)
  -- `edge0_0` eventually stays in `P`.
  have hO : ∃ T, ∀ t, T ≤ t → P o (Xs ψ env t ⟨o, o_lt⟩) := by
    obtain ⟨Tb, hTb⟩ := hbase ⟨o, o_lt⟩
    obtain ⟨T1, hT1⟩ := fresh_after ψ (hself _) (BaseIn o) hTb
    exact ev_update ψ (hlive _) (P o) T1 (fun s hs _ => by
      rw [henv' s _]
      exact origin_step _ (fun k => hinv _ k) (hT1 s hs))
  -- `P` spreads over a working link.
  have hstep : ∀ (u v : Fin network.size) (l : BgpLink), l ∈ links v → l.sender = u.val →
      dist v = dist u + 1 → (u, v) ∉ bothWays network F →
      (∃ T, ∀ t, T ≤ t → P u (Xs ψ env t u)) → ∃ T, ∀ t, T ≤ t → P v (Xs ψ env t v) := by
    intro u v l hl hlu hd hnot ⟨Tu, hTu⟩
    obtain ⟨Tb, hTb⟩ := hbase v
    obtain ⟨T1, hT1⟩ := fresh_after ψ (hself v) (BaseIn v) hTb
    obtain ⟨T2, hT2⟩ := fresh_after ψ (hfresh u v hnot) (P u) hTu
    have hls : l.sender < network.size := by rw [hlu]; exact u.isLt
    have hfin : (⟨l.sender, hls⟩ : Fin network.size) = u := Fin.ext hlu
    exact ev_update ψ (hlive v) (P v) (max T1 T2) (fun s hs _ => by
      rw [henv' s _]
      refine recv_step v _ (fun k => hinv _ k) hl hls (by rw [hlu]; exact hd)
        (hT1 s (by omega)) ?_
      rw [hfin, hlu]
      exact hT2 s (by omega))
  -- `P` spreads along a chain that no failed link hits.
  have hchain : ∀ (c : List Nat) (u : Fin network.size), (∃ T, ∀ t, T ≤ t → P u (Xs ψ env t u)) →
      chainOK (u.val :: c) = true → (∀ f ∈ F, hitsB f (u.val :: c) = false) →
      ∀ (v : Fin network.size), v.val ∈ c → ∃ T, ∀ t, T ≤ t → P v (Xs ψ env t v) := by
    intro c
    induction c with
    | nil => intro u _ _ _ v hv; simp at hv
    | cons w rest ih =>
      intro u hu hok hhit v hv
      simp only [chainOK, Bool.and_eq_true, Array.any_eq_true', beq_iff_eq] at hok
      obtain ⟨⟨⟨l, hl, hlu⟩, hd⟩, hok⟩ := hok
      have hw : w < network.size := lt_size (lt_of_mem_links hl)
      have hpair : ((u.val, w) : Nat × Nat) ∈ pairs (u.val :: w :: rest) := by simp [pairs]
      have hPw := hstep u ⟨w, hw⟩ l hl hlu (by simp; omega)
        (not_bothWays hhit (u := u) (v := ⟨w, hw⟩) hpair) hu
      have hhit' : ∀ f ∈ F, hitsB f (w :: rest) = false := by
        intro f hf
        have := hhit f hf
        simp only [hitsB, pairs, List.any_cons, Bool.or_eq_false_iff] at this ⊢
        exact this.2
      rcases List.mem_cons.mp hv with hvw | hv
      · have : v = ⟨w, hw⟩ := Fin.ext hvw
        rw [this]; exact hPw
      · exact ih ⟨w, hw⟩ hPw hok hhit' v hv
  -- Every edge router eventually stays in `P`.
  have hedge : ∀ e : Fin network.size, IsEdge network e →
      ∃ T, ∀ t, T ≤ t → P e (Xs ψ env t e) := by
    intro e he
    have g := routerFacts (fin_lt e)
    have h0 : tierv e = 0 := by
      have := he
      unfold IsEdge at this
      rw [hostOf_eq, g.tier] at this
      simpa using this
    have hcc := (g.edge h0).2
    simp only [chainsCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      beq_iff_eq] at hcc
    obtain ⟨⟨h6, hdisj⟩, hcs⟩ := hcc
    obtain ⟨c, hc, hcF⟩ := pigeonhole F (chainsFor e) (by omega) hdisj
    obtain ⟨⟨hhead, hlast⟩, hok⟩ := hcs c hc
    obtain ⟨rest, rfl⟩ : ∃ rest, c = o :: rest := by
      cases c with
      | nil => simp at hhead
      | cons a rest => simp at hhead; exact ⟨rest, by rw [hhead]⟩
    by_cases heo : e.val = o
    · have : e = ⟨o, o_lt⟩ := Fin.ext heo
      rw [this]; exact hO
    · have hmem : e.val ∈ o :: rest := List.mem_of_getLast? hlast
      rcases List.mem_cons.mp hmem with h | h
      · exact absurd h heo
      · exact hchain rest ⟨o, o_lt⟩ hO hok hcF e h
  obtain ⟨T, hT⟩ := uniform_time (fun i t => IsEdge network i → P i (Xs ψ env t i)) (fun i => by
    by_cases he : IsEdge network i
    · obtain ⟨T, hT⟩ := hedge i he
      exact ⟨T, fun t ht _ => hT t ht⟩
    · exact ⟨0, fun _ _ h => absurd h he⟩)
  exact ⟨T, fun t ht i hi => final i hi (hT t ht i hi) (hinv t i)⟩

end FatTree.Plain.K12
