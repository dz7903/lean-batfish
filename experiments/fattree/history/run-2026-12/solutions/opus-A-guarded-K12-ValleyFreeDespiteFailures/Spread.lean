import experiments.fattree.runs.trial.State

/-! How routes for the destination spread in one update. -/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model FatTree.Trial

variable {N : Network}

/-- The main RIB was built by an update: it holds the router's base routes among its offers. -/
def Q0 (N : Network) (i : Fin N.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ c ∈ N.routers[i].base, c ∈ rs

/-- The router selects a BGP route for the destination. -/
def HasRoute (x : RouterState) : Prop := ∃ b ∈ x.bgpBest, b.network = FatTree.dst

theorem q0_update (hc : allChecks N = true) (i : Fin N.size) (Y : Fin N.size → RouterState) :
    Q0 N i (N.system.update i Y #[]) := by
  obtain ⟨-, -, -, -, hstep, -, -⟩ := checks_parts hc
  obtain ⟨st, hst, heq⟩ := update_ok N hstep i Y #[] (by simp)
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun c hc => ?_⟩
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))

theorem base_in_main {x : RouterState} (hq : Q0 N i x) {c : Route} (hc : c ∈ N.routers[i].base)
    (hnr : c.nonRouting = false) (ha : c.admin = 0) (hm : c.metric = 0) :
    ∃ rs, x.main = mainRib rs ∧ c ∈ mainRib rs := by
  obtain ⟨rs, hrs, hsub⟩ := hq
  refine ⟨rs, hrs, mem_mainRib_of_key (hsub c hc) hnr fun y _ _ _ => ?_⟩
  simp only [Rib.mainPreference, ha, hm]
  exact morePreferred_zero _

theorem resolvable_of_q0 {x : RouterState} (hq : Q0 N i x) {nh : Ip}
    (h : baseResolves N.routers[i] nh = true) : Bgp.resolvable (Rib.ofRoutes x.main) nh = true := by
  unfold baseResolves at h
  obtain ⟨c, hc, h⟩ := Array.any_eq_true'.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hnr, hnf⟩, ha⟩, hm⟩, hnet⟩ := h
  obtain ⟨rs, hrs, hmem⟩ := base_in_main hq hc hnr ha hm
  rw [hrs]
  exact resolvable_mainRib hmem hnf c.network.len.isLt hnet

/-- A router sends, over a session without add-path, the export of each best path it keeps
for export. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s ||
      (Rib.ofRoutes ks.main).isActive r) = true) {e : Route}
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
    · have hk := hkeep
      simp [he, bind, Except.bind, pure, Except.pure]
      intro h1 h2 h3
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
      rcases hk with ((h | ⟨h4, h5⟩) | h) | h
      · rw [h] at h1; cases h1
      · cases hb : r.bgp with
        | none => rw [hb] at h5; cases h5
        | some a => rw [hb] at h5; exact absurd (by simpa using h5) (h2 h4 a hb)
      · rw [h] at h3; cases h3
      · exact h
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl


/-- What a router originates by redistribution is among its candidates, up to its source. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x y : Route} (hx : x ∈ old.main) (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ z ∈ cands, z.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    unfold bgpOrigination at hnm; exact hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hzs' := hzs
  simp only [hpol] at hzs'
  have hyz : y ∈ zs := collect_mem hzs' (x := x) (Array.mem_toList_iff.mpr hx) (zs := #[y])
    (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  have hyo : y ∈ originated := collect_mem horig hmem hzs hyz
  obtain ⟨z0, hz0, hz0n⟩ := localBest_nonempty p hyo
  obtain ⟨z, hz, hkey⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
    (Array.mem_append_left _ (Array.mem_append_left _ hz0))
  exact ⟨z, hz, (congrArg Prod.fst hkey).trans hz0n⟩


/-- **One hop.** A router that reads, over a good session, a neighbor that selects a route for
the destination, selects one too. -/
theorem hop_update (hc : allChecks N = true)
    (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ k : Fin N.size, Inv N k (Y k)) (hQ : Q0 N i (Y i)) {l : BgpLink}
    (hl : l ∈ N.routers[i].bgpLinks) (hg : goodLinkIn N.routers N.routers[i] l = true)
    (hk : l.sender < N.size) (hH : HasRoute (Y ⟨l.sender, hk⟩)) :
    HasRoute (N.system.update i Y #[]) := by
  obtain ⟨-, -, hfacts, -, hstep, hper, -⟩ := checks_parts hc
  obtain ⟨st, hst, heq⟩ := update_ok N hstep i Y #[] (by simp)
  rw [heq]
  have hr : N.routers[i] ∈ N.routers := Array.getElem_mem i.isLt
  obtain ⟨hidx, _, _, _⟩ := per_parts (hper i)
  obtain ⟨_, _, _, p, hp, _, _, _⟩ := facts_parts (hfacts _ hr)
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) _ _ cands).2 := congrArg Prod.snd hsel
  have hXk : N.states Y l.sender = Y ⟨l.sender, hk⟩ := states_fin Y ⟨l.sender, hk⟩
  have hXi : N.states Y N.routers[i].index = Y i := by rw [hidx]; exact states_fin Y i
  obtain ⟨b, hb, hbn⟩ := hH
  have hblk : blk b.network = true := by simp [blk, hbn]
  obtain ⟨hkb, hadm, hact⟩ := hY ⟨l.sender, hk⟩
  have hbU : b ∈ U l.sender := (Every.ofKeeps hkb).2.2.1 b hb hblk
  unfold goodLinkIn at hg
  split at hg
  · cases hg
  rename_i kr hkr
  split at hg
  · cases hg
  rename_i pk hpk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at hg
  obtain ⟨hadd, hall⟩ := hg
  have hb' := hall b hbU
  simp only [hblk, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq] at hb'
  rcases hb' with ⟨hnr, hlt⟩ | ⟨hkeep, hexp⟩
  · exact absurd (hadm b hb hnr) (by omega)
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hkr
  split at hexp
  case h_2 => cases hexp
  rename_i e he
  split at hexp
  case h_2 => cases hexp
  rename_i z hz
  split at hexp
  case h_2 => cases hexp
  rename_i nh hnh
  have hexs : e ∈ xs := by
    rw [hXk] at hxs
    refine exports_mem' hxs hpk hadd hb ?_ he
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hkeep ⊢
    rcases hkeep with ((h | h) | h) | ⟨hbase, hnr⟩
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · refine Or.inr (hact kr ?_ hbase b hb hblk (by simpa using hnr))
      rw [Array.getElem?_eq_getElem hk]
      have := Array.getElem?_eq_getElem hk ▸ hkr
      exact this
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) z = true := by
    unfold resolvedIn
    rw [hnh]
    simp only [Bool.or_eq_true]
    right
    rw [hXi]
    exact resolvable_of_q0 hQ hexp
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl kr hkr xs hxs e hexs z hz hres
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
    (old := (N.states Y N.routers[i].index).bgp) hy
  refine ⟨b', hbest ▸ hb', ?_⟩
  rw [hb'n]
  have h1 := congrArg Prod.fst hyk
  simp only [sourceKey] at h1
  rw [h1, (Reasoning.importRoute_network hz).1, (Reasoning.exportRoute_network he).1, hbn]


/-- **The origin.** `edge0_0` selects a route for the destination once its main RIB holds its
base routes. -/
theorem e_update (hc : allChecks N = true) (i : Fin N.size) (hi : i.val = E)
    (Y : Fin N.size → RouterState) (hQ : Q0 N i (Y i)) :
    HasRoute (N.system.update i Y #[]) := by
  obtain ⟨-, -, hfacts, -, hstep, hper, -⟩ := checks_parts hc
  obtain ⟨st, hst, heq⟩ := update_ok N hstep i Y #[] (by simp)
  rw [heq]
  have hr : N.routers[i] ∈ N.routers := Array.getElem_mem i.isLt
  obtain ⟨hidx, _, _, horig⟩ := per_parts (hper i)
  obtain ⟨_, _, _, p, hp, _, _, _⟩ := facts_parts (hfacts _ hr)
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) _ _ cands).2 := congrArg Prod.snd hsel
  have hXi : N.states Y N.routers[i].index = Y i := by rw [hidx]; exact states_fin Y i
  have ho := horig hi
  unfold eOrig at ho
  rw [hp] at ho
  simp only at ho
  obtain ⟨⟨name, mech⟩, hnm, ho⟩ := List.any_eq_true.mp ho
  simp only at ho
  split at ho
  · rename_i pol hpol
    obtain ⟨c, hcb, hcc⟩ := Array.any_eq_true'.mp ho
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcc
    obtain ⟨⟨⟨hnr, ha⟩, hm⟩, hred⟩ := hcc
    split at hred
    · rename_i y hy
      obtain ⟨rs, hrs, hcm⟩ := base_in_main hQ hcb hnr ha hm
      have hcx : c ∈ (N.states Y N.routers[i].index).main := by rw [hXi, hrs]; exact hcm
      obtain ⟨z, hz, hzn⟩ := bgpCandidates_orig hcands hnm hpol hcx hy
      obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
        (old := (N.states Y N.routers[i].index).bgp) hz
      refine ⟨b', hbest ▸ hb', ?_⟩
      rw [hb'n, hzn]
      simpa [blk] using hred
    · cases hred
  · cases ho

end FatTree.Guarded.K12.Trial
