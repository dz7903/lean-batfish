import experiments.fattree.runs.trial.Step

/-! Candidates for the destination: from the parent, and at the origin. -/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model Reasoning

theorem foldl_cover {f : Array Route → Route → Array Route}
    (h1 : ∀ acc r, ∀ y ∈ acc, ∃ y' ∈ f acc r, y'.network = y.network)
    (h2 : ∀ acc r, ∃ y' ∈ f acc r, y'.network = r.network) :
    ∀ (l : List Route) (acc : Array Route) (x : Route),
      (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) → ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil =>
    intro acc x hx
    rcases hx with hx | hx
    · cases hx
    · exact hx
  | cons a as ih =>
    intro acc x hx
    simp only [List.foldl_cons]
    apply ih
    rcases hx with hx | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr (h2 acc x)
      · exact Or.inl hx
    · obtain ⟨y', hy', hyy⟩ := h1 acc a y hy
      exact Or.inr ⟨y', hy', hyy.trans hyx⟩

theorem localBest_cover (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_cover ?_ ?_ _ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  · intro acc r y hy
    dsimp only
    split
    · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      split
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
        by_cases hij : i = j
        · subst hij
          refine ⟨r, ?_, ?_⟩
          · simp only [Array.set!_eq_setIfInBounds]; exact Array.mem_setIfInBounds hlt
          · simp only [Bool.and_eq_true, beq_iff_eq] at hpi
            exact hpi.1.symm
        · refine ⟨_, Array.getElem_mem (xs := acc.set! i r) (i := j) (by simpa using hj), ?_⟩
          simp only [Array.set!_eq_setIfInBounds]
          rw [Array.getElem_setIfInBounds_ne hj hij]
      · exact ⟨y, hy, rfl⟩
  · intro acc r
    dsimp only
    split
    · exact ⟨r, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      split
      · refine ⟨r, ?_, rfl⟩
        simp only [Array.set!_eq_setIfInBounds]; exact Array.mem_setIfInBounds hlt
      · exact ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩


variable {N : Network}

theorem origin_cand (hor : c_origin N = true) (i : Fin N.size) (hi : i.val = originIdx)
    {p : BgpProcess} {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {cands : Array Route} (hp : N.routers[i].bgp = some p)
    (h : N.routers[i].bgpCandidates N.routers p X old oldMain #[] = .ok cands)
    (hconn : conn ∈ old.main) : ∃ y ∈ cands, y.network = FatTree.dst := by
  have h0 := hor
  unfold c_origin at h0
  simp only [Bool.and_eq_true] at h0
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hr⟩ := h0
  rw [show N.routers[originIdx]? = some N.routers[i] by
    rw [← hi]; exact Array.getElem?_eq_getElem i.isLt] at hr
  simp only [Bool.and_eq_true, hp, List.any_eq_true] at hr
  obtain ⟨_, ⟨name, mech⟩, hnm, hmatch⟩ := hr
  split at hmatch
  · rename_i pol hpol
    split at hmatch
    · rename_i o hred
      dsimp only at hpol hred
      simp only [beq_iff_eq] at hmatch
      unfold Router.bgpCandidates at h
      obtain ⟨originated, horig, h⟩ := bind_ok h
      obtain ⟨announced, _, h⟩ := bind_ok h
      obtain ⟨received, _, h⟩ := bind_ok h
      obtain ⟨external, _, h⟩ := bind_ok h
      obtain ⟨aggs, _, h⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hnm' : (name, mech) ∈ (if N.routers[i].config.exportBgpFromBgpRib then
          [(p.redistributionPolicy, OriginMechanism.redistribute),
            (p.independentNetworkPolicy, OriginMechanism.network)]
          else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
      obtain ⟨zs, hzs⟩ := collect_each horig hnm'
      have ho : o ∈ originated := by
        refine collect_mem horig hnm' hzs ?_
        simp only [hpol] at hzs
        exact collect_mem hzs (x := conn) (Array.mem_toList_iff.mpr hconn) (zs := #[o])
          (by show (do let d ← Bgp.redistribute _ p pol mech conn; pure d.toArray : EvalM (Array Route)) = _
              rw [hred]; rfl) (by simp)
      obtain ⟨y, hy, hyn⟩ := localBest_cover p ho
      obtain ⟨y', hy', hk⟩ := evictSameSource_source
        (Array.mem_append_left aggs (Array.mem_append_left _ hy))
      refine ⟨y', hy', ?_⟩
      have := congrArg Prod.fst hk
      simp only [sourceKey] at this
      rw [this, hyn, hmatch]
    · simp at hmatch
  · simp at hmatch


/-- `exports_mem` for a best path the router originated, which a router that exports from its
BGP RIB sends even though it is not active. -/
theorem exports_mem_self {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hexp : k.config.exportBgpFromBgpRib = true) (hself : selfB r = true)
    {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · unfold selfB at hself
      simp [hexp, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl


theorem expImp_some {r : Router} {l : BgpLink} {x z : Route} (h : expImp N r l x = some z)
    (hlt : l.sender < N.size) :
    ∃ e, Bgp.exportRoute (N.routers[l.sender]'hlt).config l.session.reverse x = .ok (some e) ∧
      Bgp.importRoute r.config l.session e = .ok (some z) := by
  unfold expImp at h
  rw [Array.getElem?_eq_getElem hlt] at h
  simp only at h
  split at h
  · rename_i e he
    split at h
    · rename_i z' hz
      cases h
      exact ⟨e, he, hz⟩
    · cases h
  · cases h

theorem parent_cand (hidx : c_index N = true) (hm : c_misc N = true) (hpar : c_par N = true)
    (i : Fin N.size) (hi : N.routers[i].index ≠ originIdx) :
    ∃ k : Fin N.size, rankN N k.val < rank N.routers[i] ∧
      ∀ Y : Fin N.size → RouterState, Res N i (Y i) → HasDst N k (Y k) →
      ∀ p cands, N.routers[i].bgp = some p →
      N.routers[i].bgpCandidates N.routers p (N.states Y) (N.states Y N.routers[i].index)
        (Rib.ofRoutes (N.states Y N.routers[i].index).main) #[] = .ok cands →
      ∃ y ∈ cands, y.network = FatTree.dst := by
  have hp0 := all_at hpar i
  simp only [c_par, Bool.or_eq_true, beq_iff_eq, hi, false_or, Option.isSome_iff_exists] at hp0
  obtain ⟨l, hlf⟩ := hp0
  have hl : l ∈ N.routers[i].bgpLinks := Array.mem_of_find?_eq_some hlf
  have hok : linkOk N N.routers[i] l = true := Array.find?_some hlf
  simp only [linkOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Array.all_eq_true'] at hok
  obtain ⟨⟨⟨hrank, hap⟩, hlt⟩, hall⟩ := hok
  refine ⟨⟨l.sender, hlt⟩, hrank, ?_⟩
  intro Y hres hd p cands hp hc
  obtain ⟨x, hxb, hxc, hxU, hact⟩ := hd
  have hx := hall x hxU
  simp only [hxc, Bool.not_true, Bool.false_or] at hx
  split at hx
  · rename_i z hz
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    obtain ⟨hzn, hznh⟩ := hx
    obtain ⟨e, he, hzi⟩ := expImp_some hz hlt
    have hk : N.routers[l.sender]? = some (N.routers[l.sender]'hlt) := Array.getElem?_eq_getElem hlt
    obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
    have hst : N.states Y l.sender = Y ⟨l.sender, hlt⟩ := by simp [Network.states, hlt]
    rw [hst] at hxs
    obtain ⟨hexp, _, _, _, _, _, ⟨pk, hpk, _, _⟩, _⟩ := misc_at hm ⟨l.sender, hlt⟩
    have hexs : e ∈ xs := by
      rcases hact with hact | hself
      · exact exports_mem hxs hpk hap hxb hact he
      · exact exports_mem_self hxs hpk hap hxb hexp hself he
    have hres' : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) z = true := by
      rw [states_index hidx]
      unfold resolvedIn
      split at hznh
      · rename_i ip hip
        rw [hip]
        have hmem : ip ∈ needIp N.routers[i] := by simpa using hznh
        simp [hres ip hmem]
      · cases hznh
    rw [← hst] at hxs
    obtain ⟨y, hy, hkey⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hexs z hzi hres'
    refine ⟨y, hy, ?_⟩
    have := congrArg Prod.fst hkey
    simp only [sourceKey] at this
    rw [this, hzn]
  · cases hx

end FatTree.Irregular.K20.Sol
