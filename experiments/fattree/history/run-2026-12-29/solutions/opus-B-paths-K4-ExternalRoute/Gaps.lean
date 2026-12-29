import experiments.fattree.runs.trial.WanFacts

/-! # The facts still to prove (stated, not yet proved) -/

namespace FatTree.Paths.K4
open LeanBatfish LeanBatfish.Model FatTree FatTree.Paths.K4.Ana FatTree.Paths.K4.Xfer FatTree.Paths.K4.Must FatTree.Paths.K4.CommEval

/-- Prepending an AS of the fabric keeps the class of a path of the fabric. -/
theorem cls_prepend {t a : Nat} {r z : Route} (hz : z.asPath = #[AsSet.single a] ++ r.asPath)
    (ha : 4200000000 ≤ a ∧ a < 4300000000)
    (hr : ∃ F asns : List Nat, r.asPath = ((F ++ 64500 :: asns).map AsSet.single).toArray ∧
      (∀ x ∈ F, 4200000000 ≤ x ∧ x < 4300000000) ∧ ∀ x ∈ asns, 0 < x ∧ x < 4200000000)
    (hc : OfClass t r) : OfClass t z := by
  sorry

/-- A core marks what it sends down with `65000:1`. -/
theorem core_down {d : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[d].bgpLinks)
    (h : l.sender < network.size) (hcore : depth l.sender = 0) (hd : depth d.val = 1) {r z : Route}
    (hz : Smt.transfer network.routers[l.sender].config network.routers[d].config l.session r = .ok (some z)) :
    z.communities.contains downTag = true := by
  have hget : network.routers[l.sender]? = some network.routers[l.sender] := Array.getElem?_eq_getElem h
  have hc := linkCheck_of hl
  simp only [linkCheck, hget, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨hE, hUu⟩, hUv⟩, hEx⟩, hIm⟩, hS⟩, _⟩ := hc
  have hdc := Array.all_eq_true'.mp (List.all_eq_true.mp downCheck_all d (List.mem_finRange d)) l hl
  simp only [downCheck, hget, hcore, hd, bne_self_eq_false, Bool.false_or] at hdc
  obtain ⟨e, hex, him⟩ := LeanBatfish.Model.PrefixProof.of_transfer hz
  obtain ⟨pre, pe, o, hpre, hpe, ho, hacc, he_def⟩ := export_parts hex
  obtain ⟨_, _, pc, _, _, _, pb⟩ := pre_facts hpre
  rw [hpe] at hdc hEx
  simp only [Bool.and_eq_true] at hdc
  have hdo : o.output.communities.contains downTag = true := by
    have hg : mGood (mCall network.routers[l.sender].config O0 Kall downTag policyFuel
        (pre.communities.contains downTag) pe) = true := by
      cases pre.communities.contains downTag
      · exact hdc.1
      · exact hdc.2
    obtain ⟨L, hL, hall⟩ := (Option.any_eq_true _ _).mp hg
    exact process_must (ctx := Bgp.policyContext network.routers[l.sender].config l.session.reverse .out r)
      hL hall (O0_ok _) (by simp [Bgp.policyContext, hUu]) (by simp [Bgp.policyContext])
      (by simp [Bgp.policyContext, pc]) pb ho hacc
  have hob : o.output.bgp.isSome = true := by
    obtain ⟨_, _, _, he1, _⟩ := process_res (ctx := Bgp.policyContext network.routers[l.sender].config
      l.session.reverse .out r) (O := O0) (K := Kall) hEx (O0_ok _) (by simp [Bgp.policyContext, hUu])
      (by simp [Bgp.policyContext]) (by simp [Bgp.policyContext, pc]) ho
    rw [← erase_isSome, he1, erase_isSome]; exact pb
  have hed : e.communities.contains downTag = true := by
    rw [he_def, post_comm l.session.reverse _ _ hob hE hS]
    exact ⟨hdo, Or.inr rfl, rfl⟩
  obtain ⟨attrs, nhip, hattrs, _, _, himp⟩ := import_parts him
  have bcomm : (importBase l.session e attrs nhip).communities = e.communities := by
    simp [importBase, Route.communities, hattrs]
  rcases himp with ⟨_, rfl⟩ | ⟨pol, o2, hpol, ho2, _, rfl⟩
  · rw [bcomm]; exact hed
  · rw [hpol] at hIm
    obtain ⟨_, _, _, _, h2⟩ := process_res (ctx := Bgp.policyContext network.routers[d].config l.session .in e)
      (O := O0) (K := Kall) hIm (O0_ok _) (by simp only [Bgp.policyContext]; simpa using hUv) (by simp [Bgp.policyContext])
      (by simp [Bgp.policyContext, importBase, Route.communities, hattrs]) ho2
    exact h2.1 _ (by rw [bcomm]; exact hed)


/-- The AS-path lists of the route maps (but `FABRIC-AS`) decide paths of the fabric by their class:
they agree with `classRegex` on them. -/
theorem lists_by_class {t : Nat} (h1 : 1 ≤ t) (h8 : t ≤ 8) (j : Fin network.size) {n : String}
    {l : AsPathAccessList} (hn : n ≠ "FABRIC-AS") (hf : network.routers[j].config.asPathAccessLists.find? n = some l)
    {r : Route}
    (hr : ∃ F asns : List Nat, r.asPath = ((F ++ 64500 :: asns).map AsSet.single).toArray ∧
      (∀ x ∈ F, 4200000000 ≤ x ∧ x < 4300000000) ∧ ∀ x ∈ asns, 0 < x ∧ x < 4200000000)
    (hc : OfClass t r) : l.permits r.asPath = l.permits (sample t) := by
  sorry


/-- A core's import policy from the WAN marks what it accepts with `65003:1`. -/
theorem wan_ext {i : Fin network.size} {s : Bgp.Session} {a z : Route}
    (he : ∃ ip, (ip, s) ∈ network.routers[i].externalPeers)
    (hz : Bgp.importRoute network.routers[i].config s a = .ok (some z)) :
    z.communities.contains externalTag = true := by
  obtain ⟨ip, hmem⟩ := he
  have hw := List.all_eq_true.mp wanCheck_all i (List.mem_finRange i)
  simp only [wanCheck] at hw
  split at hw
  · simp only [Array.isEmpty_iff] at hw; rw [hw] at hmem; simp at hmem
  have hw' := Array.all_eq_true'.mp hw _ hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hw'
  obtain ⟨⟨hU, _⟩, _⟩ := hw'
  have hm := Array.all_eq_true'.mp (List.all_eq_true.mp wanMustCheck_all i (List.mem_finRange i)) _ hmem
  obtain ⟨attrs, nhip, hb, _, _, himp⟩ := import_parts hz
  rcases himp with ⟨hnone, _⟩ | ⟨pol, o, hpol, ho, hacc, rfl⟩
  · simp only [hnone] at hm; cases hm
  simp only [hpol, Bool.and_eq_true] at hm
  have hg : mGood (mCall network.routers[i].config O0 Kall externalTag policyFuel
      ((importBase s a attrs nhip).communities.contains externalTag) pol) = true := by
    cases (importBase s a attrs nhip).communities.contains externalTag
    · exact hm.1
    · exact hm.2
  obtain ⟨L, hL, hall⟩ := (Option.any_eq_true _ _).mp hg
  exact process_must (ctx := Bgp.policyContext network.routers[i].config s .in a) hL hall (O0_ok _)
    (by simp only [Bgp.policyContext]; simpa using hU) (by simp [Bgp.policyContext])
    (by simp [Bgp.policyContext, importBase, Route.communities, hb]) (by simp [importBase]) ho hacc

/-- What the oracle `OW` says of an announcement of the WAN in order holds: its AS path has no AS of
the fabric (regex `FABRIC-AS`), it has none of the fabric's marks (`INTERNAL`) and its prefix is
not the fabric's (prefix list `FABRIC`). -/
theorem fabricAs_false {i : Fin network.size} (hi : depth i.val = 0) {l : AsPathAccessList}
    (hl : network.routers[i].config.asPathAccessLists.find? "FABRIC-AS" = some l) {t : Nat} {a : Route}
    (ho : InOrder t a) : l.permits a.asPath = .ok false := by
  sorry

theorem wan_oracle_ok {i : Fin network.size} {s : Bgp.Session} {p : Prefix} (hp : External p) {t : Nat}
    {a : Route} (he : ∃ ip, (ip, s) ∈ network.routers[i].externalPeers) (hn : a.network = p) (ho' : InOrder t a) :
    Ana.OracleOk OW (Bgp.policyContext network.routers[i].config s .in a) := by
  obtain ⟨ip, hmem⟩ := he
  have hw := List.all_eq_true.mp wanCheck_all i (List.mem_finRange i)
  simp only [wanCheck] at hw
  split at hw
  · simp only [Array.isEmpty_iff] at hw; rw [hw] at hmem; simp at hmem
  rename_i hcore
  have hd : depth i.val = 0 := by simpa using hcore
  have hl := List.all_eq_true.mp wan_lists i (List.mem_finRange i)
  simp only [hd, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hl
  obtain ⟨⟨hpf, hint⟩, hfa⟩ := hl
  obtain ⟨_, ⟨_, _⟩, hdown, hext, _, _⟩ := id ho'
  refine ⟨?_, ?_, ?_⟩
  · intro n b hn
    simp only [OW] at hn
    split at hn
    · rename_i hn'
      simp only [beq_iff_eq] at hn'
      subst hn'
      cases hn
      obtain ⟨l, hl'⟩ := Option.isSome_iff_exists.mp hfa
      exact ⟨l, hl', fabricAs_false hd hl' ho'⟩
    · cases hn
  · intro n b hn
    simp only [OW] at hn
    split at hn
    · rename_i hn'
      simp only [beq_iff_eq] at hn'
      subst hn'
      cases hn
      obtain ⟨e, he, hacl⟩ := (Option.any_eq_true _ _).mp hint
      exact eval_acl2 he hacl _ rfl _ hdown hext
    · cases hn
  · intro n b hn
    simp only [OW] at hn
    split at hn
    · rename_i hn'
      simp only [beq_iff_eq] at hn'
      subst hn'
      cases hn
      obtain ⟨l, hl', hok⟩ := (Option.any_eq_true _ _).mp hpf
      exact ⟨l, hl', by show l.permits a.network = false; rw [hn]; exact pfx_false hok hp⟩
    · cases hn

end FatTree.Paths.K4
