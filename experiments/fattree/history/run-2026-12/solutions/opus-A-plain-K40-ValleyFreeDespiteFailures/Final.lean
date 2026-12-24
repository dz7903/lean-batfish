import experiments.fattree.runs.trial.Paths

/-! Valley-freeness of shortest routes, the chains of updates along intact paths, and the
assembly. -/

namespace FatTree.Plain.K40.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

attribute [local irreducible] oIdx network

theorem nbrs_link {u v : Nat} (h : (nbrs u).contains v = true) :
    u < network.size ∧ ∃ l ∈ (network.routers[u]!).bgpLinks, l.sender = v := by
  unfold nbrs at h
  simp only [List.contains_iff_mem, List.mem_map, Array.mem_toList_iff] at h
  obtain ⟨l, hl, hlv⟩ := h
  refine ⟨?_, l, hl, hlv⟩
  refine Classical.byContradiction fun hu => ?_
  rw [getElem!_neg network.routers u hu] at hl
  have : (default : Router).bgpLinks = #[] := rfl
  rw [this] at hl
  simp at hl

theorem pairs_cons2 (u v : Nat) (rest : List Nat) :
    pairs (u :: v :: rest) = (u, v) :: pairs (v :: rest) := by
  simp [pairs]

section
variable (ψ : Schedule network.size) (env : network.system.Env)
  (henv : ∀ t i, Quiet network i (env t i))

include henv in
theorem chain_ev (hlive : ∀ k, ψ.Live k) (hself : ∀ k, ψ.Fresh k k) :
    ∀ p : List Nat, chainOk p = true →
      (∀ q ∈ pairs p, ∀ (hu : q.1 < network.size) (hv : q.2 < network.size),
        ψ.Fresh ⟨q.1, hu⟩ ⟨q.2, hv⟩) →
      ∀ u, p.head? = some u → ∃ hu : u < network.size, EvStage ψ env ⟨u, hu⟩ := by
  intro p
  induction p with
  | nil => intro h; simp [chainOk] at h
  | cons u rest ih =>
    intro hc hfr u' hu'
    simp only [List.head?_cons, Option.some.injEq] at hu'
    subst hu'
    cases rest with
    | nil =>
      simp only [chainOk, beq_iff_eq] at hc
      subst hc
      exact ⟨oIdx_lt, ev_o ψ env henv ⟨oIdx, oIdx_lt⟩ rfl hlive (hself _)⟩
    | cons v rest' =>
      simp only [chainOk, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨hnb, hd⟩, hc'⟩ := hc
      rw [pairs_cons2] at hfr
      obtain ⟨hv, hev⟩ := ih hc' (fun q hq => hfr q (List.mem_cons_of_mem _ hq)) v rfl
      obtain ⟨hu, l, hl, hlv⟩ := nbrs_link hnb
      rw [getElem!_eq hu] at hl
      refine ⟨hu, ev_step ψ env henv ⟨u, hu⟩ ⟨v, hv⟩ ?_ hl hlv (by simp; omega) hlive (hself _)
        (hfr (u, v) (List.mem_cons_self ..) hu hv) hev⟩
      intro ho
      simp only at ho
      rw [ho, dist_o] at hd
      omega

end

theorem tierN_edge {i : Fin network.size} (h : IsEdge network i) : tierN i = some 0 := by
  unfold tierN
  rw [dif_pos i.isLt]
  exact h

theorem tierAs' {j : Nat} (hj : j < network.size) : tierOfAs network (asNum j) = tierN j :=
  (rfacts hj).tierAs

/-- Routes as long as the distance are valley-free at edge routers. -/
theorem vf_of (i : Fin network.size) (hedge : IsEdge network i) {r : Route} (hg : Good i r)
    (hlen : r.asPath.length = dist i) : FatTree.ValleyFree network i r := by
  have hti := tierN_edge hedge
  have hti' : tier (hostOf network i) = some 0 := hedge
  unfold Good at hg
  split at hg
  · obtain ⟨a, ha, hpa, _⟩ := origRoutes_facts hg
    refine ⟨[0], ?_, [0], [], by simp, by simp, by simp⟩
    simp [pathTiers, Route.asPath, ha, hpa, hti']
  · rename_i ho
    obtain ⟨a, hs, _, l, hl, js, _, hw, hpa⟩ := hg
    have hi := i.isLt
    rw [getElem!_eq hi] at hl
    have rf := rfacts hi
    have hlf := lfacts (rf.links l hl)
    have hrp : r.asPath = pathL (l.sender :: js) := by
      rw [Route.asPath, hs.bgp]; simpa using hpa
    rw [hrp, pathL_length] at hlen
    have hn := walk_nodes js l.sender hw hlf.lt
    have hs0 := hn l.sender (List.mem_cons_self ..)
    have hdi := hlf.hdist
    rcases rf.edge hti ho with h2 | h4
    · -- `edge` in pod 0: the path is aggregation router, `edge0_0`
      match js, hw, hlen, hn with
      | [j], hw, _, hn =>
        obtain ⟨_, hwj⟩ := hw
        simp only [Walk] at hwj
        subst hwj
        have hds : dist l.sender = 1 := by simp at hs0; omega
        have ht1 := (rfacts hs0.1).t1 hds
        refine ⟨[0, 1, 0], ?_, [0, 1], [0], by simp, by decide, by decide⟩
        simp [pathTiers, hrp, pathL, AsSet.single, tierAs' hs0.1, tierAs' oIdx_lt, ht1, tier_o, hti']
      | [], _, hlen, _ => simp at hlen; omega
      | _ :: _ :: _, _, hlen, _ => simp at hlen; omega
    · match js, hw, hlen, hn with
      | [j2, j3, j4], hw, _, hn =>
        obtain ⟨⟨l2, hl2, hl2s⟩, ⟨l3, hl3, hl3s⟩, ⟨l4, hl4, hl4s⟩, hw4⟩ := hw
        simp only [Walk] at hw4
        subst hw4
        have hj2 := hn j2 (by simp)
        have hj3 := hn j3 (by simp)
        rw [getElem!_eq hs0.1] at hl2
        rw [getElem!_eq hj2.1] at hl3
        have hlf2 := lfacts ((rfacts hs0.1).links l2 hl2)
        have hlf3 := lfacts ((rfacts hj2.1).links l3 hl3)
        have hn2 := walk_nodes [j3, oIdx] j2 ⟨⟨l3, by rw [getElem!_eq hj2.1]; exact hl3, hl3s⟩,
          ⟨l4, hl4, hl4s⟩, rfl⟩ hj2.1
        have hn3 := walk_nodes [oIdx] j3 ⟨⟨l4, hl4, hl4s⟩, rfl⟩ hj3.1
        have d2 := (hn2 j2 (by simp)).2
        have d3 := (hn3 j3 (by simp)).2
        have e2 := hlf2.hdist
        have e3 := hlf3.hdist
        rw [hl2s] at e2
        rw [hl3s] at e3
        simp at hs0 d2 d3
        have hds : dist l.sender = 3 := by omega
        have hd2 : dist j2 = 2 := by omega
        have hd3 : dist j3 = 1 := by omega
        have ts := (rfacts hs0.1).t3 hds
        have t2 := hlf2.t2 hds (by rw [hl2s]; exact hd2)
        rw [hl2s] at t2
        have t3 := (rfacts hj3.1).t1 hd3
        refine ⟨[0, 1, 2, 1, 0], ?_, [0, 1, 2], [1, 0], by simp, by decide, by decide⟩
        simp [pathTiers, hrp, pathL, AsSet.single, tierAs' hs0.1, tierAs' hj2.1, tierAs' hj3.1,
          tierAs' oIdx_lt, ts, t2, t3, tier_o, hti']
      | [], _, hlen, _ => simp at hlen; omega
      | [_], _, hlen, _ => simp at hlen; omega
      | [_, _], _, hlen, _ => simp at hlen; omega
      | _ :: _ :: _ :: _ :: _, _, hlen, _ => simp at hlen; omega

end FatTree.Plain.K40.Proof
