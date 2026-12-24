import LeanBatfishLib

/-! Generic facts used by the solution. -/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

section Runs
variable {n : Nat} (S : System n) (ψ : Schedule n) (env : S.Env) (X : S.States)

theorem run_active {t : Nat} {i : Fin n} (h : ψ.active (t + 1) i = true) :
    S.run ψ env X (t + 1) i =
      S.update i (fun k => S.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i) := by
  rw [System.run]; simp [h]

theorem run_inactive {t : Nat} {i : Fin n} (h : ψ.active (t + 1) i = false) :
    S.run ψ env X (t + 1) i = S.run ψ env X t i := by
  rw [System.run]; simp [h]

/-- A property that every update of `i` from time `t0` on establishes holds from the first
such update on. -/
theorem stays {i : Fin n} (Q : S.State → Prop) {t0 : Nat}
    (h : ∀ s, t0 ≤ s → ψ.active (s + 1) i = true → Q (S.run ψ env X (s + 1) i))
    (ht0 : ψ.active (t0 + 1) i = true) :
    ∀ t, t0 + 1 ≤ t → Q (S.run ψ env X t i) := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    cases hact : ψ.active (t + 1) i with
    | true => exact h t (by
        rcases Nat.lt_or_ge t t0 with hl | hl
        · have : t + 1 = t0 + 1 := by omega
          omega
        · exact hl) hact
    | false =>
      rw [run_inactive S ψ env X hact]
      rcases Nat.lt_or_ge t (t0 + 1) with hl | hl
      · have : t = t0 := by omega
        subst this; rw [hact] at ht0; cases ht0
      · exact ih hl

end Runs

/-- A router sends, over a session without add-path, the export of each best path it keeps. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hact : (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) = true ∨
      (Rib.ofRoutes ks.main).isActive r = true) {e : Route}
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
    · have hkeep : (s.advertiseInactive ||
          (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
          Bgp.isReflectable r p.clientToClientReflection s ||
          (Rib.ofRoutes ks.main).isActive r) = true := by
        rcases hact with h | h <;> simp [h]
      simp only [hkeep, if_true]
      simp [he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- A route that no other offered route of its prefix beats is in the main RIB. -/
theorem mem_mainRib_of_min {rs : Array Route} {r : Route} (hr : r ∈ rs)
    (hnr : r.nonRouting = false)
    (hmin : ∀ y ∈ rs, y.network = r.network → y.nonRouting = false →
      Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference r) = false) :
    r ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  apply mem_dedup_of_mem
  refine Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hr, by simp [hnr]⟩, ?_⟩
  simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true']
  intro y hy
  have hy' := Array.mem_filter.mp hy
  by_cases hn : y.network = r.network
  · right; exact hmin y hy'.1 hn (by simpa using hy'.2)
  · left; simpa using hn

theorem setIfInBounds_net {acc : Array Route} {i : Nat} {r : Route} (hi : i < acc.size)
    (hnet : acc[i].network = r.network) {y : Route} (hy : y ∈ acc) :
    ∃ y' ∈ acc.setIfInBounds i r, y'.network = y.network := by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  by_cases hij : i = j
  · subst hij; exact ⟨r, Array.mem_setIfInBounds hi, hnet.symm⟩
  · refine ⟨acc[j], ?_, rfl⟩
    rw [← Array.getElem_setIfInBounds_ne (a := r) hj hij]
    exact Array.getElem_mem _

theorem foldl_nets {α : Type} (f : Array Route → α → Array Route) (net : α → Prefix)
    (hkeep : ∀ acc a, ∀ y ∈ acc, ∃ y' ∈ f acc a, y'.network = y.network)
    (hnew : ∀ acc a, ∃ y' ∈ f acc a, y'.network = net a) :
    ∀ (l : List α) (init : Array Route),
      (∀ y ∈ init, ∃ y' ∈ l.foldl f init, y'.network = y.network) ∧
      (∀ a ∈ l, ∃ y' ∈ l.foldl f init, y'.network = net a) := by
  intro l
  induction l with
  | nil => intro init; exact ⟨fun y hy => ⟨y, hy, rfl⟩, fun a ha => by cases ha⟩
  | cons a as ih =>
    intro init
    obtain ⟨ih1, ih2⟩ := ih (f init a)
    refine ⟨fun y hy => ?_, fun b hb => ?_⟩
    · obtain ⟨y1, hy1, he1⟩ := hkeep init a y hy
      obtain ⟨y2, hy2, he2⟩ := ih1 y1 hy1
      exact ⟨y2, hy2, he2.trans he1⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨y1, hy1, he1⟩ := hnew init b
        obtain ⟨y2, hy2, he2⟩ := ih1 y1 hy1
        exact ⟨y2, hy2, he2.trans he1⟩
      · exact ih2 b hb

theorem localBest_net {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine (foldl_nets _ (fun r : Route => r.network) ?_ ?_ rs.toList #[]).2 x
    (Array.mem_toList_iff.mpr hx)
  · intro acc r y hy
    simp only []
    split
    · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      split
      · simp only [Array.set!_eq_setIfInBounds]
        exact setIfInBounds_net hlt hp.1 hy
      · exact ⟨y, hy, rfl⟩
  · intro acc r
    simp only []
    split
    · exact ⟨r, Array.mem_push_self, rfl⟩
    · rename_i i hi
      obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      split
      · simp only [Array.set!_eq_setIfInBounds]
        exact ⟨r, Array.mem_setIfInBounds hlt, rfl⟩
      · exact ⟨acc[i], Array.getElem_mem _, hp.1⟩

/-- A route the router originates from its main RIB gives a candidate for its network. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hpol : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hfind : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {z : Route}
    (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hzo : z ∈ originated := by
    have hpol' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, .network)]
        else [(p.redistributionPolicy, .redistribute)]) := hpol
    obtain ⟨zs, hzs⟩ := collect_each horig hpol'
    refine collect_mem horig hpol' hzs ?_
    simp only [hfind] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y, hy, hyn⟩ := localBest_net (p := p) hzo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs) (Array.mem_append_left _ (Array.mem_append_left _ hy))
  refine ⟨y', hy', ?_⟩
  have : y'.network = y.network := congrArg Prod.fst hk
  rw [this, hyn]

end FatTree.Sol
