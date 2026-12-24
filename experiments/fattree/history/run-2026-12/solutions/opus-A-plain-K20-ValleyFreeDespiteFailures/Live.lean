import experiments.fattree.runs.trial.Invariant

namespace FatTree.Plain.K20.Proof
open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

set_option linter.unusedSimpArgs false

def Tight (i : Nat) (x : RouterState) : Prop :=
  (∃ r ∈ x.bgpBest, r.network = dst) ∧ (∀ r ∈ x.bgpBest, r.network = dst → len r = dist i)

def Ready (i : Nat) (x : RouterState) : Prop :=
  (∀ l ∈ (rtr i).bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.reverse.localIp = true) ∧
  (i = e00 → ∃ b ∈ (rtr i).base, b.network = dst ∧ b ∈ x.main)

theorem mem_single_size {α : Type} {a : Array α} (h : a.size = 1) {x y : α} (hx : x ∈ a)
    (hy : y ∈ a) : x = y := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hx
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  have : i = j := by omega
  subst this; rfl

theorem ready_step {i : Nat} (hi : i < 500) {X : Nat → RouterState} (hX : ∀ k, Inv k (X k))
    {st : RouterState} (h : (rtr i).step N.routers X #[] = .ok st) : Ready i st := by
  have hf := routerFacts hi
  have hinv := inv_step hi hX h
  obtain ⟨p, cands, hp, hc, hsel, hmain⟩ := step_facts hi h
  constructor
  · intro l hl
    obtain ⟨b, hb, hnr, hnf, hnet⟩ := (hf.links l hl).res
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty
      (rs := (rtr i).base ++ (exposed (Bgp.ribSettings p) st.bgp st.bgpBest).filter (!·.nonRouting))
      ⟨b, Array.mem_append_left _ hb, rfl, hnr⟩
    have hyf : y.nonForwarding = false := by
      apply hinv.2.2.2 y
      simp only [RouterState.routes, Array.mem_append]
      rw [hmain]; simp [hy]
    rw [hmain]
    exact resolvable_mainRib hy hyf b.network.len.isLt (by rw [hyn]; exact hnet)
  · intro hie
    have hsz := hf.base
    rw [ite_eq_left_iff.mpr (fun h => absurd hie h)] at hsz
    have h0 : 0 < ((rtr i).base.filter (·.network == dst)).size := by omega
    have hb := Array.getElem_mem h0
    generalize ((rtr i).base.filter (·.network == dst))[0] = b at hb
    have hb' := Array.mem_filter.mp hb
    have hbd : b.network = dst := by simpa using hb'.2
    refine ⟨b, hb'.1, hbd, ?_⟩
    rw [hmain]
    refine mem_mainRib_of_only (Array.mem_append_left _ hb'.1) (hf.baseNR b hb'.1) ?_
    intro y hy hyn hynr
    rcases Array.mem_append.mp hy with hy | hy
    · exact mem_single_size hsz (Array.mem_filter.mpr ⟨hy, by simp [hyn, hbd]⟩) hb
    · exfalso
      have hy' := Array.mem_filter.mp hy
      have hg : Good i y := by
        rcases mem_exposed hy'.1 with h' | h'
        · exact hinv.1 y h' (hyn.trans hbd)
        · exact hinv.2.1 y h' (hyn.trans hbd)
      have := hg.orig hie
      simp only [y0B, Bool.and_eq_true] at this
      rw [hynr] at this
      simp at this

/-- `exports_mem` for sessions that advertise inactive routes. -/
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


theorem containsAs_false {p : AsPath} {x : Nat} (h : ∀ s ∈ p, ∀ a ∈ s.asns, a ≠ x) :
    Bgp.AsPath.containsAs p x = false := by
  simp only [Bgp.AsPath.containsAs, Bgp.AsSet.contains]
  rw [Array.any_eq_false]
  intro s hs
  simp only [Array.contains_iff_mem, Bool.not_eq_true, decide_eq_false_iff_not]
  intro hm
  exact h p[s] (Array.getElem_mem hs) x hm rfl

theorem getD_len (r : Route) : AsPath.length (r.bgp.getD {}).asPath = len r := by
  simp only [len, Route.asPath]; rw [getD_asPath]

/-- Tight routes spread: a router whose neighbor at distance one less holds tight best paths
ends up with tight best paths after an update. -/
theorem tight_step {j : Nat} (hj : j < 500) (hjne : j ≠ e00) {X : Nat → RouterState}
    (hX : ∀ k, Inv k (X k)) {l : BgpLink} (hl : l ∈ (rtr j).bgpLinks)
    (hd : dist j = dist l.sender + 1) (hk : Tight l.sender (X l.sender)) (hready : Ready j (X j))
    {st : RouterState} (h : (rtr j).step N.routers X #[] = .ok st) : Tight j st := by
  have hf := routerFacts hj
  have hlf := hf.links l hl
  obtain ⟨p, cands, hp, hc, hsel, _⟩ := step_facts hj h
  obtain ⟨⟨r', hr', hr'd⟩, hkt⟩ := hk
  have hg' : Good l.sender r' := (hX l.sender).2.1 r' hr' hr'd
  have hlen' : len r' = dist l.sender := hkt r' hr' hr'd
  have hloop : Bgp.AsPath.containsAs (#[AsSet.single l.session.reverse.localAs] ++ r'.asPath)
      l.session.localAs = false := by
    apply containsAs_false
    intro s hs a ha
    rcases Array.mem_append.mp hs with hs | hs
    · simp [AsSet.single] at hs; subst hs
      simp at ha; subst ha
      intro he
      have h1 := hlf.das; have h2 := hlf.dlas
      rw [he] at h1; omega
    · intro he
      have h1 := (hg'.basic.tight hlen').2 s hs a ha
      have h2 := hlf.dlas
      rw [he] at h1; omega
  obtain ⟨x, y, hx, hy⟩ := received_exists hlf hg'.basic.some_ hg'.basic.comm hloop
  have hrec := received_spec hlf hx hy
  have hkf := routerFacts hlf.lt
  obtain ⟨pk, hpk, _⟩ := hkf.bgp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl (getElem?_routers hlf.lt)
  have hxmem := exports_mem' hxs hpk hlf.addp hlf.adv hr' hx
  have hres : resolvedIn (Rib.ofRoutes (X j).main) y = true := by
    simp [resolvedIn, hrec.nextHop, hready.1 l hl]
  obtain ⟨y', hy', hkey⟩ := (bgpCandidates_mem hc).2 l hl _ (getElem?_routers hlf.lt) xs hxs x
    hxmem y hy hres
  have hyd : y.network = dst := by rw [hrec.network, hr'd]
  have hy'd : y'.network = dst := by
    have := congrArg (·.1) hkey; simp only [sourceKey] at this; rw [this, hyd]
  have hmain : ∀ x ∈ (X j).main, x.network = dst → x ∈ (rtr j).base ∨ x.isBgpRoute = true :=
    (hX j).2.2.1
  -- Every candidate for the destination is good.
  have hgood : ∀ c ∈ cands, c.network = dst → Good j c := by
    intro c hcm hcd
    rcases cand_class hj hp hc hmain hcm hcd with ⟨hie, _⟩ | ⟨l', hl', r'', hr'', x', hx', hy''⟩
    · exact absurd hie hjne
    · have hlf' := hf.links l' hl'
      have hrec' := received_spec hlf' hx' hy''
      have hr''d : r''.network = dst := by rw [← hrec'.network]; exact hcd
      exact recv_good hlf' ((hX l'.sender).2.1 r'' hr'' hr''d) hrec'
  -- `y'` is tight.
  have hy't : len y' = dist j := by
    rcases cand_class hj hp hc hmain hy' hy'd with ⟨hie, _⟩ | ⟨l', hl', r'', hr'', x', hx', hy''⟩
    · exact absurd hie hjne
    · have hlf' := hf.links l' hl'
      have hrec' := received_spec hlf' hx' hy''
      have hfrom : l'.session.remoteIp = l.session.remoteIp := by
        have := congrArg (·.2.1) hkey
        simp only [sourceKey] at this
        have h1 := hrec'.from_
        have h2 := hrec.from_
        obtain ⟨a1, ha1⟩ := Option.isSome_iff_exists.mp hrec'.some_
        obtain ⟨a2, ha2⟩ := Option.isSome_iff_exists.mp hrec.some_
        rw [ha1] at h1 this; rw [ha2] at h2 this
        simp only [Option.getD_some] at h1 h2
        simp only [Option.map_some, Option.some.injEq] at this
        rw [h1, h2] at this
        exact ReceivedFrom.ip.inj this
      have hll : l' = l := by
        apply mem_single_size hlf.uniq
        · exact Array.mem_filter.mpr ⟨hl', by simp [hfrom]⟩
        · exact Array.mem_filter.mpr ⟨hl, by simp⟩
      subst hll
      have hr''d : r''.network = dst := by rw [← hrec'.network]; exact hy'd
      have := hkt r'' hr'' hr''d
      simp only [len, hrec'.asPath, length_cons] at this ⊢
      omega
  -- Tight candidates beat the others.
  have hdom := selectBgp_dominant (st := Bgp.ribSettings p) (main := Rib.ofRoutes (X j).main)
    (old := (X j).bgp) (p := dst) (S := fun c => len c = dist j) ⟨y', hy', hy'd, hy't⟩ (by
      intro c hcm hcd hcs s hsm hsd hss igp arr
      have gc := hgood c hcm hcd
      have gs := hgood s hsm hsd
      obtain ⟨_, pc, wc, lc, mc, _⟩ := gc.recv hjne
      obtain ⟨_, ps, ws, ls, ms, _⟩ := gs.recv hjne
      have hlt : len s < len c := by have := gc.basic.le; omega
      refine Bgp.beats_of_prefCmp _ (by simp [BgpAttrs.isTrackableLocal, ms])
        (by simp [BgpAttrs.isTrackableLocal, mc]) ?_ ?_ igp arr
      · simp only [Bgp.prefCmp, wc, ws, lc, ls, pc, ps, getD_len]
        simp [Bgp.cmpHigher, Bgp.cmpLower, hlt, Nat.not_lt.mpr (Nat.le_of_lt hlt)]
      · simp only [Bgp.prefCmp, wc, ws, lc, ls, pc, ps, getD_len]
        simp [Bgp.cmpHigher, Bgp.cmpLower, hlt, Nat.not_lt.mpr (Nat.le_of_lt hlt)])
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X j).main) (X j).bgp
      cands).2 := by rw [← hsel]
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (X j).main) (old := (X j).bgp) hy'
    exact ⟨b, hbest ▸ hb, hbn.trans hy'd⟩
  · intro r hr hrd
    exact hdom r (hbest ▸ hr) hrd


theorem mem_set_of_ne {acc : Array Route} {i : Nat} {r z : Route} (hz : z ∈ acc)
    (hne : ∀ (j : Nat) (hj : j < acc.size), acc[j] = z → j ≠ i) : z ∈ acc.setIfInBounds i r := by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
  have := hne j hj rfl
  rw [← Array.getElem_setIfInBounds_ne (a := r) hj (Ne.symm this)]
  exact Array.getElem_mem _

theorem mem_set_self {acc : Array Route} {i : Nat} (hi : i < acc.size) (r : Route) :
    r ∈ acc.setIfInBounds i r := by
  have hi' : i < (acc.setIfInBounds i r).size := by simpa using hi
  have := Array.getElem_mem hi'
  rwa [Array.getElem_setIfInBounds_self] at this

/-- Locally originated routes for a network keep a route for it. -/
theorem localBest_has (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize hn : x.network = n at *
  suffices ∀ (l : List Route) (acc : Array Route),
      ((∃ z ∈ acc, z.network = n) ∨ ∃ z ∈ l, z.network = n) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = n by
    exact this _ _ (Or.inr ⟨x, hx, hn⟩)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    by_cases hrest : ∃ z ∈ as, z.network = n
    · exact Or.inr hrest
    left
    have h' : (∃ z ∈ acc, z.network = n) ∨ a.network = n := by
      rcases h with h | ⟨z, hz, hzn⟩
      · exact Or.inl h
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inr hzn
        · exact absurd ⟨z, hz, hzn⟩ hrest
    split
    · rcases h' with ⟨z, hz, hzn⟩ | ha
      · exact ⟨z, Array.mem_push_of_mem _ hz, hzn⟩
      · exact ⟨a, Array.mem_push_self, ha⟩
    · rename_i i hi
      obtain ⟨hil, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
      have hnet : acc[i].network = a.network := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
      split
      · simp only [Array.set!_eq_setIfInBounds]
        rcases h' with ⟨z, hz, hzn⟩ | ha
        · by_cases hzi : ∃ (j : Nat) (hj : j < acc.size), acc[j] = z ∧ j = i
          · obtain ⟨j, hj, hjz, rfl⟩ := hzi
            refine ⟨a, mem_set_self hil a, ?_⟩
            rw [← hnet, hjz, hzn]
          · refine ⟨z, mem_set_of_ne hz fun j hj hjz hji => hzi ⟨j, hj, hjz, hji⟩, hzn⟩
        · exact ⟨a, mem_set_self hil a, ha⟩
      · rcases h' with ⟨z, hz, hzn⟩ | ha
        · exact ⟨z, hz, hzn⟩
        · exact ⟨acc[i], Array.getElem_mem hil, hnet.trans ha⟩

theorem e00_lt : e00 < 500 := by decide

/-- `edge0_0` ends up with its own route as best path. -/
theorem tight_e00 {X : Nat → RouterState} (hX : ∀ k, Inv k (X k)) (hready : Ready e00 (X e00))
    {st : RouterState} (h : (rtr e00).step N.routers X #[] = .ok st) : Tight e00 st := by
  have hf := routerFacts e00_lt
  have hinv := inv_step e00_lt hX h
  obtain ⟨p, cands, hp, hc, hsel, _⟩ := step_facts e00_lt h
  obtain ⟨b, hb, hbd, hbm⟩ := hready.2 rfl
  have he := e00_ok
  unfold e00B at he
  rw [hp] at he
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp he
  have ho := hf.origin
  dsimp only [originB] at ho
  rw [hp] at ho
  simp only [List.all_eq_true] at ho
  have h1 := ho (p.redistributionPolicy, .redistribute) (by simp)
  simp only [hpol] at h1
  have h2 := (Array.all_eq_true'.mp h1) b hb
  simp only [hbd, bne_self_eq_false, Bool.false_or, beq_self_eq_true, ↓reduceIte] at h2
  -- the originated route
  cases hred : Bgp.redistribute (rtr e00).config p pol .redistribute b with
  | error e => rw [hred] at h2; cases h2
  | ok o =>
    cases o with
    | none => rw [hred] at h2; cases h2
    | some y =>
      rw [hred] at h2
      have hyd : y.network = dst := by simp only [isY0, y0B, Bool.and_eq_true, beq_iff_eq] at h2; exact h2.1.1.1.1.1.1.1
      -- a candidate for the destination
      have hcand : ∃ c ∈ cands, c.network = dst := by
        unfold Router.bgpCandidates at hc
        obtain ⟨originated, horig, hc⟩ := bind_ok hc
        obtain ⟨_, _, hc⟩ := bind_ok hc
        obtain ⟨_, _, hc⟩ := bind_ok hc
        obtain ⟨_, _, hc⟩ := bind_ok hc
        obtain ⟨_, _, hc⟩ := bind_ok hc
        simp only [pure, Except.pure, Except.ok.injEq] at hc
        subst hc
        have hyo : y ∈ originated := by
          have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
              (if (rtr e00).config.exportBgpFromBgpRib = true then
                [(p.redistributionPolicy, OriginMechanism.redistribute),
                  (p.independentNetworkPolicy, OriginMechanism.network)]
              else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by simp [hf.exp]
          obtain ⟨zs, hzs⟩ := collect_each horig hmem
          refine collect_mem horig hmem hzs ?_
          simp only [hpol] at hzs
          exact collect_mem hzs (x := b) (zs := #[y]) (Array.mem_toList_iff.mpr hbm)
            (by simp [hred, bind, Except.bind, pure, Except.pure]) (by simp)
        obtain ⟨z, hz, hzn⟩ := localBest_has p hyo
        obtain ⟨c, hc, hck⟩ := evictSameSource_source
          (Array.mem_append_left _ (Array.mem_append_left _ hz))
        refine ⟨c, hc, ?_⟩
        have := congrArg (·.1) hck
        simp only [sourceKey] at this
        rw [this, hzn, hyd]
      obtain ⟨c, hcm, hcd⟩ := hcand
      obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (X e00).main) (old := (X e00).bgp) hcm
      have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X e00).main)
          (X e00).bgp cands).2 := by rw [← hsel]
      refine ⟨⟨b', hbest ▸ hb', hb'n.trans hcd⟩, ?_⟩
      intro r hr hrd
      have hg := hinv.2.1 r hr hrd
      have := hg.orig rfl
      simp only [y0B, Bool.and_eq_true, Array.isEmpty_iff] at this
      rw [dist_e00]
      simp [len, this.1.1.1.1.1.2, AsPath.length]

end FatTree.Plain.K20.Proof
