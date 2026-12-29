import experiments.fattree.runs.trial.Rv
import LeanBatfishLib

/-!
# One router's update

The invariant on the routes for the prefix (`SInv`) is kept by every update (`step_inv`).
-/

namespace FT

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

/-! ## Exports with `advertise-inactive` -/

theorem exports_mem_adv {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route} (hr : r ∈ ks.bgpBest)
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
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-! ## The invariant -/

def dep (N : Network) (i : Nat) : Nat :=
  match FatTree.tier (N.routers[i]!).config.hostname with
  | some 0 => 2
  | some 1 => 1
  | _ => 0

theorem dep_le (N : Network) (i : Nat) : dep N i ≤ 2 := by
  unfold dep; split <;> omega

def belowL (N : Network) (d : Nat) : List Nat :=
  N.routers.toList.flatMap fun r => r.bgpLinks.toList.filterMap fun l =>
    if dep N l.sender < d then some l.session.reverse.localAs else none

theorem belowL_mono (N : Network) {d d' : Nat} (h : d ≤ d') {a : Nat} (ha : a ∈ belowL N d) :
    a ∈ belowL N d' := by
  unfold belowL at *
  simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some,
    Option.some.injEq] at *
  obtain ⟨r, hr, l, hl, hd, rfl⟩ := ha
  exact ⟨r, hr, l, hl, by omega, rfl⟩

def RInv (N : Network) (t d : Nat) (r : Route) : Prop :=
  r.bgp.isSome = true ∧ r.generated = false ∧ r.nonRouting = false ∧
    PathOk (belowL N d) t d r.asPath ∧ Flags r (decide (0 < d)) true

def SInv (N : Network) (p : Prefix) (t : Nat) (i : Nat) (x : RouterState) : Prop :=
  ∀ r, (r ∈ x.bgp ∨ r ∈ x.bgpBest ∨ r ∈ x.main) → r.network = p → RInv N t (dep N i) r

def Qlink (di dk : Nat) : Bool → Bool → Bool :=
  fun d2 e2 => (di == dk + 1) && e2 && (d2 == decide (0 < di))

def Q0 : Bool → Bool → Bool := fun d2 e2 => !d2 && e2

/-- The facts about router `i` that the invariant needs. -/
structure RouterOK (N : Network) (T : Tab) (t : Nat) (i : Nat) (r : Router) : Prop where
  index : r.index = i
  bgp : ∃ bp, r.bgp = some bp ∧ bp.aggregates = #[]
  ann : r.announcements = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  stat : r.conditionalStatics = #[]
  gen : r.vrf.generatedRoutes = #[]
  base : ∀ b ∈ r.base, ∃ q ∈ FatTree.fabricBlocks, q.containsPrefix b.network = true
  fmt : useOutputAttributesFor r.config = false
  links : ∀ l ∈ r.bgpLinks, ∃ h : l.sender < N.size,
    useOutputAttributesFor N.routers[l.sender].config = false ∧
    l.session.reverse.isEbgp = true ∧ l.session.reverse.localEnd.af.capabilities.sendCommunity = true ∧
    l.session.reverse.additionalPaths = false ∧ l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
    fabTok l.session.reverse.localAs = true ∧
    linkB N.routers[l.sender].config l.session.reverse r.config l.session (rvOf T (dep N l.sender) t)
      (rvOf T (dep N l.sender + 1) t) (decide (0 < dep N l.sender)) true (Qlink (dep N i) (dep N l.sender))
      false = true
  ext : ∀ e ∈ r.externalPeers, dep N i = 0 ∧ wanB r.config e.2 (rvOf T 0 t) false false Q0 false = true
  regex : ∀ name l, r.config.asPathAccessLists.find? name = some l → ∀ line ∈ l.lines,
    (T.regs.lookup line.regex).isSome = true

theorem rvok_of (T : Tab) (hT : tabOK T = true)
    (c : Configuration) (hc : ∀ name l, c.asPathAccessLists.find? name = some l → ∀ line ∈ l.lines,
      (T.regs.lookup line.regex).isSome = true)
    (below : List Nat) (t d : Nat) (path : AsPath) (hp : PathOk below t d path) :
    RvOk c (rvOf T d t) path := by
  have hT' := hT
  unfold tabOK at hT'
  simp only [Bool.and_eq_true] at hT'
  refine ⟨?_, ?_⟩
  · intro name l hl line hline
    obtain ⟨info, hinfo⟩ := Option.isSome_iff_exists.mp (hc name l hl line hline)
    exact rvOf_sound T.regs hT'.1 below t d path hp line.regex info hinfo
  · intro name l _ hlt
    simp only [rvOf, Bool.and_eq_true, decide_eq_true_eq] at hlt
    exact listTrue_sound T hT t l hlt.2 below d path hp

theorem pathOk_cons (N : Network) (t dk : Nat) (path : AsPath) (hp : PathOk (belowL N dk) t dk path)
    (a : Nat) (ha : a ∈ belowL N (dk + 1)) (htok : fabTok a = true) (hd : dk + 1 ≤ 2) :
    PathOk (belowL N (dk + 1)) t (dk + 1) (#[AsSet.single a] ++ path) := by
  obtain ⟨fab, asns, rfl, hlen, _, hfab, hasns, hcls⟩ := hp
  refine ⟨a :: fab, asns, ?_, by simp [hlen], hd, ?_, hasns, hcls⟩
  · simp
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨ha, htok⟩
    · exact ⟨belowL_mono N (by omega) (hfab b hb).1, (hfab b hb).2⟩

theorem sender_in_below (N : Network) (i : Nat) (hi : i < N.size) (l : BgpLink) (hl : l ∈ N.routers[i].bgpLinks)
    (d : Nat) (hd : dep N l.sender < d) : l.session.reverse.localAs ∈ belowL N d := by
  unfold belowL
  simp only [List.mem_flatMap, List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq]
  exact ⟨N.routers[i], Array.mem_toList_iff.mpr (Array.getElem_mem hi), l, Array.mem_toList_iff.mpr hl,
    hd, rfl⟩

/-- A route for the prefix that router `i` imports from a neighbor satisfies the invariant. -/
theorem from_link (N : Network) (p : Prefix) (hp : FatTree.External p) (t : Nat)
    (T : Tab) (hT : tabOK T = true)
    (hok : ∀ (j : Nat) (hj : j < N.size), RouterOK N T t j N.routers[j])
    (i : Nat) (hi : i < N.size) (l : BgpLink) (hl : l ∈ N.routers[i].bgpLinks)
    (hs : l.sender < N.size) (ks : RouterState) (hks : SInv N p t l.sender ks)
    (xs : Array Route) (hxs : N.routers[l.sender].exports ks l.session.reverse = .ok xs)
    (x : Route) (hx : x ∈ xs) (y : Route)
    (hy : Bgp.importRoute N.routers[i].config l.session x = .ok (some y)) (hyp : y.network = p) :
    RInv N t (dep N i) y := by
  have hri := hok i hi
  obtain ⟨hs', hfk, heb, hsc, hap, hgen, htok, hchk⟩ := hri.links l hl
  have hxp : x.network = p := by rw [← (importRoute_network hy).1]; exact hyp
  obtain ⟨z, hz, hzin, hzex⟩ := exports_inBlock (block := (· == p))
    (U := ks.bgpBest ++ ks.main) hxs (fun y hy _ => Array.mem_append_left _ hy)
    (fun y hy _ => Array.mem_append_right _ hy) hap (by intro g hg; rw [hgen] at hg; simp at hg) hx
    (by simp [InBlock, hxp])
  have hzp : z.network = p := by simpa [InBlock] using hzin
  have hzinv : RInv N t (dep N l.sender) z := by
    rcases Array.mem_append.mp hz with h | h
    · exact hks z (Or.inr (Or.inl h)) hzp
    · exact hks z (Or.inr (Or.inr h)) hzp
  obtain ⟨zb, zg, znr, zpath, zf⟩ := hzinv
  have hzex' : Bgp.exportRoute N.routers[l.sender].config l.session.reverse z = .ok (some x) := by
    rcases hzex with h | ⟨h, _⟩
    · exact h
    · exfalso; simp [Route.isBgpRoute, zb, zg] at h
  have hdk := dep_le N l.sender
  have hrvE := rvok_of T hT _ (hok l.sender hs).regex _ t _ _ zpath
  -- the path after the session, at depth dk + 1 (when the link is down; else the check rejects)
  by_cases hdown : dep N l.sender + 1 ≤ 2
  · have hpath' := pathOk_cons N t _ _ zpath _
      (sender_in_below N i hi l hl _ (by omega)) htok hdown
    have hrvI := rvok_of T hT _ hri.regex _ t _ _ hpath'
    obtain ⟨cr, d2, e2, hQ, hf⟩ := link_safe _ _ _ _ _ _ _ _ _ _ hchk hfk hri.fmt heb hsc z x y zb zf
      (by rw [hzp]; exact hp) hrvE hrvI hzex' hy
    simp only [Qlink, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hQ
    obtain ⟨⟨hdi, he2⟩, hd2⟩ := hQ
    subst he2
    refine ⟨cr.bgp, by rw [cr.generated, zg], cr.nonRouting, ?_, ?_⟩
    · rw [cr.asPath, hdi]; exact hpath'
    · rw [← hd2]; exact hf
  · -- a session up from a router at depth 2: the check rejects everything
    exfalso
    have hrvI : RvOk N.routers[i].config (rvOf T (dep N l.sender + 1) t)
        (#[AsSet.single l.session.reverse.localAs] ++ z.asPath) := by
      have hT' := hT
      unfold tabOK at hT'
      simp only [Bool.and_eq_true] at hT'
      refine ⟨?_, ?_⟩
      · intro name l' hl' line hline
        obtain ⟨info, hinfo⟩ := Option.isSome_iff_exists.mp (hri.regex name l' hl' line hline)
        exact rvOf_sound_any T.regs hT'.1 t _ (by omega) _ line.regex info hinfo
      · intro name l' _ hlt
        simp only [rvOf, Bool.and_eq_true, decide_eq_true_eq] at hlt
        omega
    obtain ⟨_, d2, e2, hQ, _⟩ := link_safe _ _ _ _ _ _ _ _ _ _ hchk hfk hri.fmt heb hsc z x y zb zf
      (by rw [hzp]; exact hp) hrvE hrvI hzex' hy
    simp only [Qlink, Bool.and_eq_true, beq_iff_eq] at hQ
    have := dep_le N i
    omega

/-- A route for the prefix that a core imports from the WAN satisfies the invariant. -/
theorem from_ext (N : Network) (p : Prefix) (hp : FatTree.External p) (t : Nat)
    (T : Tab) (hT : tabOK T = true)
    (i : Nat) (r : Router) (hri : RouterOK N T t i r)
    (x : Input) (hx1 : ∀ a ∈ x, ∃ network asPath communities med origin,
      a.2 = FatTree.announcement a.1 network asPath communities med origin)
    (hx2 : ∀ a ∈ x, a.2.network = p → FatTree.InOrder t a.2)
    (a : Ip × Route) (ha : a ∈ x) (e : Ip × Bgp.Session) (he : r.externalPeers.find? (·.1 == a.1) = some e)
    (y : Route) (hy : Bgp.importRoute r.config e.2 a.2 = .ok (some y)) (hyp : y.network = p) :
    RInv N t (dep N i) y := by
  have hem := Array.mem_of_find?_eq_some he
  obtain ⟨hd0, hchk⟩ := hri.ext e hem
  rw [hd0]
  have hap : a.2.network = p := by rw [← (importRoute_network hy).1]; exact hyp
  obtain ⟨hcls, ⟨asns, hpath, hasns⟩, hdn, hex, hne, hna⟩ := hx2 a ha hap
  obtain ⟨network, asPath, comms, med, origin, hann⟩ := hx1 a ha
  obtain ⟨attrs, hb⟩ : ∃ attrs, a.2.bgp = some attrs := ⟨_, by rw [hann]; rfl⟩
  have hnh : a.2.nextHopIp? = some a.1 := by rw [hann]; rfl
  have hf : Flags a.2 false false := ⟨hdn, hex, hne, hna⟩
  have hwc : WanClass t asns := by
    intro u h1 h8
    have := hcls u h1 h8
    unfold FatTree.InClass at this
    rw [hpath] at this
    exact this
  have hpok : PathOk (belowL N 0) t 0 a.2.asPath :=
    ⟨[], asns, by rw [hpath]; rfl, rfl, by omega, by simp, hasns, hwc⟩
  have hrv := rvok_of T hT _ hri.regex _ t _ _ hpok
  obtain ⟨⟨yn, ya, yb, yg, ynr⟩, _, d2, e2, hQ, hfy⟩ :=
    (wan_import r.config e.2 _ false false Q0 false hchk hri.fmt a.2 _ hb a.1 hnh hf
      (by rw [hap]; exact hp) hrv).1 y hy
  simp only [Q0, Bool.and_eq_true, Bool.not_eq_true'] at hQ
  obtain ⟨rfl, rfl⟩ := hQ
  refine ⟨yb, by rw [yg, hann]; rfl, by rw [ynr, hann]; rfl, by rw [ya]; exact hpok, hfy⟩

theorem states_lt (N : Network) (Y : Fin N.size → RouterState) (k : Nat) (h : k < N.size) :
    N.states Y k = Y ⟨k, h⟩ := by
  simp [Network.states, h]

/-- **Every update keeps the invariant.** -/
theorem step_inv (N : Network) (p : Prefix) (hp : FatTree.External p) (t : Nat)
    (T : Tab) (hT : tabOK T = true)
    (hok : ∀ (j : Nat) (hj : j < N.size), RouterOK N T t j N.routers[j])
    (i : Fin N.size) (Y : Fin N.size → RouterState) (hY : ∀ k : Fin N.size, SInv N p t k (Y k))
    (x : Input) (hx : FatTree.Announced N p t i x) (st : RouterState)
    (hst : N.routers[i].step N.routers (N.states Y) x = .ok st) : SInv N p t i st := by
  have hri : RouterOK N T t i N.routers[i] := hok i i.2
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ := step_parts hst
  obtain ⟨bp, hbp, hagg⟩ := hri.bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hbp hbgp
  have hold : N.states Y N.routers[i].index = Y i := by
    rw [hri.index, states_lt N Y i i.2]
  have hcand : ∀ y ∈ cands, y.network = p → RInv N t (dep N i) y := by
    intro y hy hyp
    rcases bgpCandidates_from hc hy with ⟨pol, mech, z, hz, hred⟩ | ⟨a, ha, _⟩ |
        ⟨l, hl, k, hk, xs, hxs, x', hx', himp⟩ | ⟨a, ha, e, he, himp⟩ | ⟨ys, hys, hy'⟩
    · exfalso
      rw [hold] at hz
      by_cases hzp : z.network = p
      · obtain ⟨zb, zg, _⟩ := hY i z (Or.inr (Or.inr hz)) hzp
        rw [redistribute_bgpRoute (by simp [Route.isBgpRoute, zb, zg])] at hred
        cases hred
      · exact hzp (by rw [← redistribute_network hred]; exact hyp)
    · rw [hri.ann] at ha; simp at ha
    · obtain ⟨hs, _⟩ := hri.links l hl
      have hk' : k = N.routers[l.sender] := by
        simp only [Array.getElem?_eq_getElem hs, Option.some.injEq] at hk; exact hk.symm
      subst hk'
      rw [states_lt N Y l.sender hs] at hxs
      exact from_link N p hp t T hT hok i i.2 l hl hs _ (hY ⟨l.sender, hs⟩) xs hxs x' hx' y himp hyp
    · exact from_ext N p hp t T hT i _ hri x hx.1 hx.2.1 a ha e he y himp hyp
    · exfalso
      obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy'
      rw [hagg] at ha; simp at ha
  have hsel' : ∀ r, (r ∈ st.bgp ∨ r ∈ st.bgpBest) → r ∈ cands := by
    intro r hr
    rw [Prod.ext_iff] at hsel
    simp only at hsel
    rw [hsel.1, hsel.2] at hr
    exact mem_selectBgp hr
  intro r hr hrp
  rcases hr with hr | hr | hr
  · exact hcand r (hsel' r (Or.inl hr)) hrp
  · exact hcand r (hsel' r (Or.inr hr)) hrp
  · rw [hmain] at hr
    have hr := mem_mainRib hr
    simp only [Array.mem_append] at hr
    rcases hr with ((((hr | hr) | hr) | hr) | hr) | hr
    · exfalso
      obtain ⟨q, hq, hc⟩ := hri.base r hr
      rw [hrp, hp q hq] at hc; cases hc
    · exfalso
      unfold Router.activeStatics at hstat
      rw [hri.stat] at hstat
      simp [Router.collect, pure, Except.pure] at hstat
      subst hstat; simp at hr
    · exfalso
      unfold Router.generated at hgens
      rw [hri.gen] at hgens
      simp [pure, Except.pure] at hgens
      subst hgens; simp at hr
    · exfalso
      unfold Router.ospfStep at hospf
      rw [hri.ospf] at hospf
      simp [pure, Except.pure] at hospf
      subst hospf; simp at hr
    · exfalso
      unfold Router.isisStep at hisis
      rw [hri.isis] at hisis
      simp [pure, Except.pure] at hisis
      subst hisis; simp at hr
    · rw [hbp] at hr
      have hr := (Array.mem_filter.mp hr).1
      rcases mem_exposed hr with h | h
      · exact hcand r (hsel' r (Or.inl h)) hrp
      · exact hcand r (hsel' r (Or.inr h)) hrp

end FT
