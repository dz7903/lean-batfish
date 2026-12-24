import experiments.fattree.runs.trial.Facts

/-!
# The candidates for the destination

Under the invariant, every candidate route for the destination at a router is either
redistributed (`RedistShape`) or imported from a best path of a neighbor (`Imp`), and it is
good (`Good`).
-/

namespace FatTree.Plain.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

theorem states_eq {N : Network} (Y : Fin N.size → RouterState) {k : Nat} (h : k < N.size) :
    N.states Y k = Y ⟨k, h⟩ := by
  simp [Network.states, h]

/-! ## Walks -/

theorem walk_cons {d d' : Nat} {p : AsPath} {a : Nat} (hw : Walk d p) (ha : dAs a = d)
    (hd : d' ≤ d + 1) : Walk d' (#[AsSet.single a] ++ p) := by
  obtain ⟨hsz, hconf, hpos⟩ := hw
  refine ⟨by simp; omega, ?_, ?_⟩
  · intro s hs
    rcases Array.mem_append.mp hs with hs | hs
    · simp at hs; subst hs; rfl
    · exact hconf s hs
  · intro i hi b hb
    simp only [Array.size_append, List.size_toArray, List.length_cons, List.length_nil] at hi ⊢
    rcases i with _ | j
    · simp [AsSet.single] at hb
      subst hb; omega
    · have hj : j < p.size := by omega
      have : (#[AsSet.single a] ++ p)[j + 1]'(by simp; omega) = p[j] := by
        rw [Array.getElem_append_right (by simp)]
        simp
      rw [this] at hb
      have := hpos j hj b hb
      omega

theorem length_eq_size {p : AsPath} (h : ∀ s ∈ p, s.confederation = false) :
    AsPath.length p = p.size := by
  unfold AsPath.length
  rw [Array.filter_eq_self.mpr (fun s hs => by simp [h s hs])]

theorem not_contains_of_walk {d : Nat} {p : AsPath} (hw : Walk d p) {a : Nat}
    (hs : p.size ≤ dAs a) : Bgp.AsPath.containsAs p a = false := by
  obtain ⟨_, _, hpos⟩ := hw
  unfold Bgp.AsPath.containsAs
  apply Bool.eq_false_iff.mpr
  intro h
  rw [Array.any_iff_exists] at h
  obtain ⟨i, hi, hc⟩ := h
  have hmem : a ∈ p[i].asns := by
    have hc := hc; simp [Bgp.AsSet.contains] at hc; exact hc.2
  have := hpos i hi a hmem
  omega

theorem containsAs_cons {a b : Nat} {p : AsPath} (hab : a ≠ b)
    (hp : Bgp.AsPath.containsAs p b = false) :
    Bgp.AsPath.containsAs (#[AsSet.single a] ++ p) b = false := by
  unfold Bgp.AsPath.containsAs at *
  simp only [Array.any_append, Bool.or_eq_false_iff]
  refine ⟨?_, hp⟩
  simp [Bgp.AsSet.contains, AsSet.single, Ne.symm hab]

/-! ## Candidates -/

/-- A candidate imported from a best path of a neighbor. -/
structure Imp (N : Network) (Y : Fin N.size → RouterState) (v : Fin N.size) (y : Route) :
    Prop where
  link : ∃ l ∈ N.routers[v].bgpLinks, y.bgp.map (·.receivedFrom) = some (.ip l.session.remoteIp) ∧
    ∃ r0 ∈ (N.states Y l.sender).bgpBest, r0.network = FatTree.dst ∧
      y.asPath.size = r0.asPath.size + 1
  good : Good (distR N v) y
  pref : ∃ a, y.bgp = some a ∧ a.weight = 0 ∧ a.localPreference = 100
  proto : y.protocol = .bgp
  nonRouting : y.nonRouting = false
  bgpRoute : y.isBgpRoute = true

theorem redist_good {y : Route} (h : RedistShape y) : Good 0 y := by
  obtain ⟨attrs, hb, hp, _, _, hc, hg, _⟩ := h
  exact ⟨attrs, hb, hc, hg, by simp [hp], by simp [hp], by simp [hp]⟩

/-- The routes a router originates for the destination have the shape `RedistShape`. -/
theorem orig_shape {N : Network} (hN : networkB N = true) {v : Fin N.size} {x : RouterState}
    (hx : Inv N v x) {p : BgpProcess} (hp : N.routers[v].bgp = some p) {y : Route}
    {nm : Option String × OriginMechanism} (hnm : nm ∈ policiesOf N.routers[v].config p)
    {pol : RoutingPolicy} (hpol : nm.1.bind N.routers[v].config.routingPolicies.find? = some pol)
    {z : Route} (hz : z ∈ x.main)
    (hy : Bgp.redistribute N.routers[v].config p pol nm.2 z = .ok (some y))
    (hdst : y.network = FatTree.dst) : RedistShape y ∧ distR N v = 0 := by
  have hf := routerFacts hN v
  obtain ⟨p', hp', _, _, hbase⟩ := hf.bgp
  rw [hp] at hp'; cases hp'
  have hzb : z.isBgpRoute = false := by
    cases hzb : z.isBgpRoute
    · rfl
    · rw [redistribute_bgpRoute hzb] at hy; cases hy
  have hzn : z.network = FatTree.dst := by rw [← redistribute_network hy, hdst]
  have hzbase := hx.2 z hz hzn hzb
  obtain ⟨_, hok, hd⟩ := hbase z hzbase hzn hzb
  refine ⟨?_, hd⟩
  unfold redistOkB at hok
  rw [List.all_eq_true] at hok
  have := hok nm hnm
  obtain ⟨name, mech⟩ := nm
  simp only [] at this hpol hy
  rw [hpol] at this
  simp only [hy] at this
  exact redistShape_of this

/-- A route a router imports for the destination from a neighbor is of the form `Imp`. -/
theorem recv_imp {N : Network} (hN : networkB N = true) {v : Fin N.size}
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N w (Y w)) {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) {k : Router} (hk : N.routers[l.sender]? = some k)
    {xs : Array Route} (hxs : k.exports (N.states Y l.sender) l.session.reverse = .ok xs)
    {x : Route} (hx : x ∈ xs) {y : Route}
    (hy : Bgp.importRoute N.routers[v].config l.session x = .ok (some y))
    (hdst : y.network = FatTree.dst) : Imp N Y v y := by
  have hf := routerFacts hN v
  have hlf := hf.links l hl
  obtain ⟨k', hk', hkrib, _, pol, hpol, hshape⟩ := hlf.sender
  rw [hk] at hk'; cases hk'
  obtain ⟨r0, hr0, hexp⟩ := exports_from hxs hlf.noAdd hkrib hlf.noGen hx
  have hr0n : r0.network = FatTree.dst := by
    rw [← (exportRoute_network hexp).1, ← (importRoute_network hy).1, hdst]
  rw [states_eq Y hlf.lt] at hr0
  obtain ⟨attrs0, hb0, hc0, hg0, hw0⟩ := (hY ⟨l.sender, hlf.lt⟩).1 r0 hr0 hr0n
  obtain ⟨e, he, hE⟩ := exportRoute_plain (by rw [← hlf.ebgp]; rfl) hlf.mode hlf.sc hlf.sx hpol
    hshape hb0 hc0
  rw [he] at hexp
  cases hexp
  obtain ⟨a, ha, hasp, hcom, hw, hlp⟩ := hE.attrs
  rw [importRoute_plain hlf.ebgp hlf.noImport ha hE.nextHop] at hy
  split at hy
  · cases hy
  · rename_i hcon
    simp only [Except.ok.injEq, Option.some.injEq] at hy
    subst hy
    have hra : l.session.reverse.localAs = asOfR N l.sender := hlf.remoteAs
    refine ⟨⟨l, hl, by simp [importedRoute], r0, by rw [states_eq Y hlf.lt]; exact hr0, hr0n, ?_⟩,
      ?_, ?_, by simp [importedRoute], by simp [importedRoute, hE.nonRouting], ?_⟩
    · simp [importedRoute, Route.asPath, hasp, hb0]; omega
    · refine ⟨_, rfl, hcom, ?_, ?_⟩
      · simp [importedRoute, hE.generated, hg0]
      · simp only [hasp, hra]
        exact walk_cons hw0 rfl hlf.dist
    · exact ⟨_, rfl, hw, hlp⟩
    · simp [importedRoute, Route.isBgpRoute, hE.generated, hg0]

end FatTree.Plain.K20.Proof
