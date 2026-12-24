import experiments.fattree.spec.open.k4.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures
import experiments.fattree.runs.trial.Data
import experiments.fattree.runs.trial.Block
import experiments.fattree.runs.trial.Eventually

/-!
# RF for the fat tree with 4 pods under the policy `open`

* **Safety, at every time.** Every router keeps its routes for the destination among `U`
  (`KeepsBlock`, an invariant by `step_blockOpen`: the cores' import policy from the WAN rejects
  the fabric's prefixes, `Reject.lean`), and every route of `U` for the destination was
  originated by `edge0_0`.
* **Liveness.** `edge0_0` eventually always selects its own route; a router that reads, over a
  link that does not fail, a neighbor that eventually always selects a route for the
  destination, eventually always selects one (`has_of_link`). From `edge0_0`, the links that do
  not fail reach every edge router, whichever link fails (`edgesReached`, computed).
-/

namespace FatTree.Open.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree FatTreeTrial Reasoning

/-! ## The checks, unpacked -/

theorem checks :
    network.stepCheck = true ∧
    (∀ r ∈ network.routers, network.blockRouterCheck blk U (fun _ _ => #[]) r = true) ∧
    (∀ i : Fin network.size, network.routers[i].index = i.val) ∧
    (∀ r ∈ network.routers, ∀ e ∈ r.externalPeers, extOkB r.config e.2 = true) ∧
    (∀ r ∈ network.routers, ∀ x ∈ U r.index, blk x.network = true → fromOriginB x = true) ∧
    (∀ r ∈ network.routers, ∀ l ∈ r.bgpLinks, l.sender ≠ r.index ∧ l.sender < network.size) ∧
    (∀ r ∈ network.routers, noDstOrigB r = true) ∧
    origOkB (network.routers.getD 12 default) = true ∧ 12 < network.size ∧
    edgesReached [] = true ∧
    (∀ a < network.size, ∀ b < network.size, edgesReached [(a, b), (b, a)] = true) := by
  have h := allChecks_ok
  simp only [allChecks, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_, h8, by simpa using h9, h10, ?_⟩
  · simpa only [Array.all_eq_true'] using h2
  · intro i
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h3
    exact h3 i
  · intro r hr e he
    simp only [Array.all_eq_true'] at h4
    exact h4 r hr e he
  · intro r hr x hx hb
    simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at h5
    rcases h5 r hr x hx with h | h
    · rw [hb] at h; cases h
    · exact h
  · intro r hr l hl
    simp only [Array.all_eq_true', Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h6
    exact h6 r hr l hl
  · intro r hr
    simp only [Array.all_eq_true'] at h7
    exact h7 r hr
  · intro a ha b hb
    simp only [List.all_eq_true, List.mem_range] at h11
    exact h11 a ha b hb

/-! ## Safety -/

theorem ext_rejects {r : Router} (hr : r ∈ network.routers) :
    ∀ e ∈ r.externalPeers, ∀ x z, Bgp.importRoute r.config e.2 x = .ok (some z) →
      ¬ InBlock blk z := by
  intro e he x z hz hzb
  have hok := checks.2.2.2.1 r hr e he
  have hzn : z.network = dst := by simpa [InBlock, blk] using hzb
  have hxn : x.network = dst := (importRoute_network hz).1 ▸ hzn
  unfold extOkB at hok
  split at hok
  case h_2 => cases hok
  rename_i pn hpn
  split at hok
  case h_2 => cases hok
  rename_i pol hpol
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hshape, hok⟩ := hok
  split at hok
  case h_2 => cases hok
  rename_i l hl
  exact importRoute_rejects hpn hpol hshape hl (hxn ▸ hok) hz

theorem states_keeps (Y : network.system.States)
    (hall : ∀ k : Fin network.size, KeepsBlock blk (U k.val) (Y k)) (k : Nat) :
    KeepsBlock blk (U k) (network.states Y k) := by
  by_cases hk : k < network.size
  · rw [states_eq network Y hk]; exact hall _
  · have he : network.states Y k = {} := by simp [Network.states, hk]
    rw [he]; exact keepsBlock_empty

theorem invariant (ψ : Schedule network.size) (env : network.system.Env)
    (henv : ∀ t i, Open network i (env t i)) :
    ∀ t i, KeepsBlock blk (U i.val) (network.system.run ψ env network.init t i) := by
  refine System.run_invariant_adm network.system (Open network)
    (fun i x => KeepsBlock blk (U i.val) x) network.init (fun _ => keepsBlock_empty) ?_ ψ env henv
  intro i Y x _ hall
  have hX := states_keeps Y hall
  have hr : network.routers[i] ∈ network.routers := Array.getElem_mem _
  have hidx := checks.2.2.1 i
  show KeepsBlock blk (U i.val) (network.routers[i].update network.routers (network.states Y) x)
  unfold Router.update
  split
  · rename_i st hst
    have := step_blockOpen hst (checks.2.1 _ hr) (hX _) (ext_rejects hr)
      (fun l _ => hX _) (fun l _ => hX _) (fun l _ => hX _)
    rwa [hidx] at this
  · rw [show U i.val = U network.routers[i].index by rw [hidx]]
    exact hX _

theorem fromOrigin_of {r : Route} (h : fromOriginB r = true) : FromOrigin r := by
  unfold fromOriginB at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    split at h
    · rename_i re hre
      exact ⟨re, hre, h⟩
    · cases h

/-! ## Liveness -/

theorem open_nh {i : Fin network.size} {x : Input} (h : Open network i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, he⟩ := h a ha
  rw [he]
  rfl

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ReachOriginDespiteFailures.Requirement network) := by
  intro ψ hψ env henv
  have hinv := invariant ψ env henv
  have hc := checks
  -- No router reads itself over a failed link.
  have hself : ∀ i, ψ.Fresh i i := by
    intro i
    apply hψ.2
    intro hm
    simp only [bothWays, List.mem_flatMap] at hm
    obtain ⟨⟨a, b⟩, hab, hm⟩ := hm
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    have hab' : a = i ∧ b = i := by
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1.symm, h2.symm⟩
      · exact ⟨h2.symm, h1.symm⟩
    obtain ⟨rfl, rfl⟩ := hab'
    obtain ⟨l, hl, hs⟩ := hF _ hab
    simp only at hl hs
    exact (hc.2.2.2.2.2.1 _ (Array.getElem_mem _) l hl).1 (hs.trans (hc.2.2.1 b).symm)
  -- Eventually, every router's main RIB holds its base routes.
  have hmain : ∀ i, ∃ T, ∀ t, T ≤ t →
      MainOk network.routers[i] (network.system.run ψ env network.init t i) := fun i =>
    eventually_of_reads network.system ψ env network.init i (Open network) henv (hψ.1 i) _
      (fun _ => True) ⟨0, fun _ _ => trivial⟩
      (fun Y x hx _ => update_mainOk network hc.1 i Y x (open_nh hx))
  -- The failed links, as pairs of indices.
  have hedges : edgesReached ((bothWays network F).map fun p => (p.1.val, p.2.val)) = true := by
    match F, hk with
    | [], _ => exact hc.2.2.2.2.2.2.2.2.2.1
    | [(a, b)], _ => simpa [bothWays] using hc.2.2.2.2.2.2.2.2.2.2 a.val a.isLt b.val b.isLt
    | _ :: _ :: _, hk => simp at hk
  generalize hbad : (bothWays network F).map (fun p => (p.1.val, p.2.val)) = bad at hedges
  have hfresh : ∀ j i (hj : j < network.size) (hi : i < network.size), (j, i) ∉ bad →
      ψ.Fresh ⟨i, hi⟩ ⟨j, hj⟩ := by
    intro j i hj hi hnot
    apply hψ.2
    intro hm
    exact hnot (hbad ▸ List.mem_map.mpr ⟨_, hm, rfl⟩)
  -- Router `k` eventually always selects a route for the destination.
  let E : Nat → Prop := fun k => ∀ h : k < network.size, ∃ T, ∀ t, T ≤ t →
    Has (network.system.run ψ env network.init t ⟨k, h⟩)
  have h12 : E 12 := by
    intro h
    refine eventually_of_reads network.system ψ env network.init ⟨12, h⟩ (Open network) henv
      (hψ.1 _) _ (fun Y => MainOk network.routers[(⟨12, h⟩ : Fin _)] (Y ⟨12, h⟩))
      (reads_eventually network.system ψ env network.init (hself _) (hmain _)) ?_
    intro Y x hx hY
    refine has_of_origin network hc.1 ⟨12, h⟩ (hc.2.2.1 _) Y x (open_nh hx) hY ?_
      (hc.2.2.2.2.2.2.1 _ (Array.getElem_mem _))
    have := hc.2.2.2.2.2.2.2.1
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some] at this
  have hstep : ∀ j i, (j, i) ∈ goodPairs → (j, i) ∉ bad → E j → E i := by
    intro j i hp hnb hEj hi
    simp only [goodPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq] at hp
    obtain ⟨r, hr, l, ⟨hl, hok⟩, hjs, his⟩ := hp
    obtain ⟨k, hk, hrk⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hr)
    subst hrk
    have hki : k = i := (hc.2.2.1 ⟨k, hk⟩).symm.trans his
    subst hki hjs
    have hl' := Array.mem_toList_iff.mp hl
    have hjlt : l.sender < network.size :=
      (hc.2.2.2.2.2.1 _ (Array.getElem_mem _) l hl').2
    obtain ⟨T1, hT1⟩ := hEj hjlt
    refine eventually_of_reads network.system ψ env network.init ⟨k, hi⟩ (Open network) henv
      (hψ.1 _) _ (fun Y => (KeepsBlock blk (U l.sender) (Y ⟨l.sender, hjlt⟩) ∧
        Has (Y ⟨l.sender, hjlt⟩)) ∧ MainOk network.routers[(⟨k, hi⟩ : Fin _)] (Y ⟨k, hi⟩))
      (eventually_and
        (reads_eventually network.system ψ env network.init (hfresh _ _ hjlt hi hnb)
          (P := fun x => KeepsBlock blk (U l.sender) x ∧ Has x)
          ⟨T1, fun t ht => ⟨hinv t _, hT1 t ht⟩⟩)
        (reads_eventually network.system ψ env network.init (hself _) (hmain _))) ?_
    intro Y x hx hY
    exact has_of_link network hc.1 U ⟨k, hi⟩ (hc.2.2.1 _) Y x (open_nh hx) hl' hjlt hY.1.1
      hY.1.2 hY.2 hok (hc.2.2.2.2.2.2.1 _ (Array.getElem_mem _))
  have hE := reach_sound goodPairs bad E h12 hstep 6
  have hedge : ∀ i : Fin network.size, IsEdge network i → i.val ∈ reach goodPairs bad 6 := by
    intro i hi
    simp only [edgesReached, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, List.contains_iff_mem]
      at hedges
    rcases hedges i with h | h
    · exact absurd hi h
    · exact h
  have hev : ∀ i : Fin network.size, ∃ T, ∀ t, T ≤ t →
      (IsEdge network i → Has (network.system.run ψ env network.init t i)) := by
    intro i
    by_cases he : IsEdge network i
    · obtain ⟨T, hT⟩ := hE i.val (hedge i he) i.isLt
      exact ⟨T, fun t ht _ => hT t ht⟩
    · exact ⟨0, fun _ _ h => absurd h he⟩
  obtain ⟨T, hT⟩ := eventually_forall hev
  refine ⟨T, fun t ht => ⟨?_, ?_⟩⟩
  · intro i hi
    obtain ⟨r, hr, hrn, _⟩ := hT t ht i hi
    exact ⟨r, hr, hrn⟩
  · intro i r hsel
    obtain ⟨hr, hrn⟩ := hsel
    have hU : r ∈ U i.val :=
      (Every.ofKeeps (hinv t i)).2.2.1 r hr (by simp [InBlock, blk, hrn])
    have hU' : r ∈ U network.routers[i].index := by rw [hc.2.2.1 i]; exact hU
    exact fromOrigin_of (hc.2.2.2.2.1 network.routers[i] (Array.getElem_mem _) r hU'
      (by simp [blk, hrn]))

end FatTree.Open.K4
