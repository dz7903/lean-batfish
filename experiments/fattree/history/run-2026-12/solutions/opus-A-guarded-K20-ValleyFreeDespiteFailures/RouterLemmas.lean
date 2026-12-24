import LeanBatfishLib

/-! Facts about one router's update used for liveness. -/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model Reasoning

theorem mem_mainRib_base {base rs : Array Route} {c : Route} (hc : c ∈ base) (ha : c.admin = 0)
    (hm : c.metric = 0) (hnr : c.nonRouting = false) : c ∈ mainRib (base ++ rs) := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr
    ⟨Array.mem_append_left _ hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true']
  intro y _
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem step_main_shape {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) : ∃ rs, st.main = mainRib (r.base ++ rs) := by
  obtain ⟨o, i, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  refine ⟨stat ++ (gens ++ (o.2.2.2.2 ++ (i.2.2 ++ (match r.bgp with
    | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest | none => #[]).filter (!·.nonRouting)))), hmain.trans ?_⟩
  simp only [Array.append_assoc]
  rfl

def resolvesB (base : Array Route) (nh : Ip) : Bool :=
  base.any fun c => c.admin == 0 && c.metric == 0 && !c.nonRouting && !c.nonForwarding &&
    c.network == Prefix.make nh c.network.len

def resolvedB (base : Array Route) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => resolvesB base nh
  | _ => true

theorem resolvedIn_of {base rs : Array Route} {z : Route} (h : resolvedB base z = true) :
    resolvedIn (Rib.ofRoutes (mainRib (base ++ rs))) z = true := by
  unfold resolvedB at h
  unfold resolvedIn
  split
  · rename_i nh hnh
    rw [hnh] at h
    simp only at h
    obtain ⟨c, hc, hck⟩ := Array.any_eq_true'.mp h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hck
    obtain ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, hn⟩ := hck
    have := resolvable_mainRib (rs := base ++ rs) (mem_mainRib_base hc ha hm hnr) hnf
      c.network.len.isLt hn
    simp [this]
  · rfl

/-- A router sends, over a session that advertises inactive routes and has no add-path, the
export of each of its best paths. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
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
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem foldl_keepsNet (f : Array Route → Route → Array Route)
    (hf1 : ∀ acc r, ∃ z ∈ f acc r, z.network = r.network)
    (hf2 : ∀ acc r, ∀ w ∈ acc, ∃ z ∈ f acc r, z.network = w.network) :
    ∀ (l : List Route) (acc : Array Route) (y : Route),
      (y ∈ l ∨ ∃ z ∈ acc, z.network = y.network) → ∃ z ∈ l.foldl f acc, z.network = y.network := by
  intro l
  induction l with
  | nil =>
    intro acc y h
    rcases h with h | h
    · cases h
    · simpa using h
  | cons a as ih =>
    intro acc y h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨z, hz, hzy⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hf1 acc y)
      · exact Or.inl h
    · obtain ⟨z', hz', hzz⟩ := hf2 acc a z hz
      exact Or.inr ⟨z', hz', hzz.trans hzy⟩

theorem localBest_network {p : BgpProcess} {rs : Array Route} {y : Route} (hy : y ∈ rs) :
    ∃ z ∈ localBest p rs, z.network = y.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_keepsNet _ ?_ ?_ _ _ _ (Or.inl (Array.mem_toList_iff.mpr hy))
  · intro acc r
    dsimp only
    split
    · exact ⟨r, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      split
      · exact ⟨r, by simpa using Array.mem_setIfInBounds hlt, rfl⟩
      · exact ⟨acc[i], Array.getElem_mem hlt, hpi.1⟩
  · intro acc r w hw
    dsimp only
    split
    · exact ⟨w, Array.mem_push_of_mem _ hw, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      split
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hw
        by_cases hij : i = j
        · subst hij
          exact ⟨r, by simpa using Array.mem_setIfInBounds hlt, hpi.1.symm⟩
        · refine ⟨acc[j], ?_, rfl⟩
          have : (acc.setIfInBounds i r)[j]'(by simp [hj]) = acc[j] := by
            rw [Array.getElem_setIfInBounds hj]; simp [hij]
          rw [← this]; simp
      · exact ⟨w, hw, rfl⟩

/-- A route redistributed from the old main RIB gives a candidate for its network. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hpm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x : Route} (hx : x ∈ old.main)
    {y : Route} (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ c ∈ cands, c.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hyo : y ∈ originated := by
    have hpm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hpm
    obtain ⟨zs, hzs⟩ := collect_each horig hpm'
    refine collect_mem horig hpm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨z, hz, hzn⟩ := localBest_network (p := p) hyo
  obtain ⟨c, hc, hck⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs) (Array.mem_append_left _ (Array.mem_append_left _ hz))
  refine ⟨c, hc, ?_⟩
  have := congrArg Prod.fst hck
  simp only [sourceKey] at this
  rw [this, hzn]

end FatTree.Trial
