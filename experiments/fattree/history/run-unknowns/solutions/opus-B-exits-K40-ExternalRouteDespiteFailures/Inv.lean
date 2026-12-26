import experiments.fattree.runs.trial.StepOk2
import experiments.fattree.runs.trial.Graph

/-!
# The invariant: every route a router holds for `p` is good

`Good v r` is a property of routes for `p` at router `v`. If every session passes good routes
on as good routes (`TransferOk`), and every route a core imports from the WAN for `p` is good
(`WanOk`), then every update keeps the invariant `Inv`: the routes for `p` in the BGP RIB, the
best paths and the main RIB are good.
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory



variable (N : Network) (p : Prefix) (S : List Nat) (W : List (Fin N.size))

/-- The routes for `p` a router holds are good. -/
def InvOf (Good : Fin N.size → Route → Prop) (v : Fin N.size) (st : RouterState) : Prop :=
  ∀ r, (r ∈ st.bgp ∨ r ∈ st.bgpBest ∨ r ∈ st.main) → r.network = p → Good v r

/-- Sessions pass good routes for `p` on as good routes. -/
def TransferOk (Good : Fin N.size → Route → Prop) : Prop :=
  ∀ (v : Fin N.size), ∀ l ∈ N.routers[v].bgpLinks, ∀ (h : l.sender < N.size) (r x y : Route),
    r.network = p → Good ⟨l.sender, h⟩ r →
    Bgp.exportRoute N.routers[l.sender].config l.session.reverse r = .ok (some x) →
    Bgp.importRoute N.routers[v].config l.session x = .ok (some y) → Good v y

/-- What a router imports from the WAN for `p` is good. -/
def WanOk (Good : Fin N.size → Route → Prop) : Prop :=
  ∀ (v : Fin N.size) (x : Input), Announced N p S W v x → ∀ a ∈ x, ∀ e y,
    N.routers[v].externalPeers.find? (·.1 == a.1) = some e →
    Bgp.importRoute N.routers[v].config e.2 a.2 = .ok (some y) → y.network = p → Good v y

/-- Good routes are BGP routes. -/
def GoodBgp (Good : Fin N.size → Route → Prop) : Prop := ∀ v r, Good v r → r.isBgpRoute = true

/-- The base routes of the routers are not for `p`. -/
def BaseOk : Prop := ∀ (v : Fin N.size), ∀ b ∈ N.routers[v].base, b.network ≠ p

theorem announced_nextHop {v : Fin N.size} {x : Input} (hx : Announced N p S W v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨net, asPath, comms, med, origin, h⟩ := hx.1 a ha
  rw [h]; rfl

theorem aggregateRoutes_nil (c : Configuration) (bp : BgpProcess) (hp : bp.aggregates = #[])
    (cur : Array Route) (main : Rib) {ys : Array Route}
    (h : Bgp.aggregateRoutes c bp cur main = .ok ys) : ys = #[] := by
  unfold Bgp.aggregateRoutes at h
  simp only [hp] at h
  obtain ⟨m, _, h⟩ := ok_bind_inv h
  simp only [List.mergeSort_nil, List.forIn_nil] at h
  simp [pure, Except.pure, bind, Except.bind] at h
  exact h

theorem ospf_res {r : Router} (h : r.ospf = none) {X : Nat → RouterState} {old : RouterState}
    {res : Array Route × Array Route × Array Route × Array Route × Array Route}
    (hres : r.ospfStep X old = .ok res) : res.2.2.2.2 = #[] := by
  simp only [Router.ospfStep, h, pure, Except.pure, Except.ok.injEq] at hres
  rw [← hres]

theorem isis_res {net : Array Router} {r : Router} (h : r.isis = none) {X : Nat → RouterState}
    {old : RouterState} {res : Array Route × Array Route × Array Route}
    (hres : r.isisStep net X old = .ok res) : res.2.2 = #[] := by
  simp only [Router.isisStep, h, pure, Except.pure, Except.ok.injEq] at hres
  rw [← hres]

theorem main_mem {r : Router} {bp : BgpProcess} (hbp : r.bgp = some bp) {st : RouterState}
    {stat gens o i : Array Route} (hs : stat = #[]) (hg : gens = #[]) (ho : o = #[]) (hi : i = #[])
    {x : Route}
    (hx : x ∈ mainRib (r.base ++ stat ++ gens ++ o ++ i ++
      (match r.bgp with
        | some p => exposed (Bgp.ribSettings p) st.bgp st.bgpBest
        | none => #[]).filter (!·.nonRouting))) :
    x ∈ r.base ∨ x ∈ st.bgp ∨ x ∈ st.bgpBest := by
  have hx := mem_mainRib hx
  rw [hs, hg, ho, hi, hbp] at hx
  simp only [Array.append_empty, Array.mem_append] at hx
  rcases hx with hx | hx
  · exact .inl hx
  · exact .inr (mem_exposed (Array.mem_filter.mp hx).1)

theorem states_eq (Y : N.system.States) (k : Nat) (h : k < N.size) :
    N.states Y k = Y ⟨k, h⟩ := by
  unfold Network.states
  exact dif_pos h

/-- **Updates keep the invariant.** -/
theorem inv_update' (Good : Fin N.size → Route → Prop) (hT : TransferOk N p Good)
    (hW : WanOk N p S W Good) (hB : GoodBgp N Good) (hbase : BaseOk N p)
    (hc : stepCheck' N = true)
    (hsome : ∀ v : Fin N.size, N.routers[v].bgp.isSome = true)
    (hindex : ∀ v : Fin N.size, N.routers[v].index = v.val) (v : Fin N.size) (Y : N.system.States) (x : Input)
    (hx : Announced N p S W v x) (hY : ∀ w, InvOf N p Good w (Y w)) :
    InvOf N p Good v (N.system.update v Y x) := by
  obtain ⟨st, hst, hup⟩ := update_ok' N hc v Y x (announced_nextHop N p S W hx)
  rw [hup]
  have hR := routerOk'_at N hc v
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, -, -, hmain⟩ :=
    step_parts hst
  obtain ⟨bp, hbp⟩ : ∃ bp, N.routers[v].bgp = some bp := by
    cases h : N.routers[v].bgp with
    | none => have := hsome v; rw [h] at this; cases this
    | some bp => exact ⟨bp, rfl⟩
  -- The routes of the BGP RIB and best paths.
  have hidx : N.routers[v].index = v.val := hindex v
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hbp hbgp
  have hcand : ∀ y ∈ cands, y.network = p → Good v y := by
    intro y hy hyp
    rcases bgpCandidates_from hcands hy with
      ⟨pol, mech, z, hz, hred⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, z, hz, himp⟩ |
      ⟨a, ha, e, he, himp⟩ | ⟨ys, hys, hy'⟩
    · -- Redistributed from the main RIB: routes for `p` there are BGP routes, never
      -- redistributed.
      have hzp : z.network = p := (Reasoning.redistribute_network hred).symm.trans hyp
      have hz' : z ∈ (N.states Y N.routers[v].index).main := hz
      rw [hidx, states_eq N Y v.val v.isLt] at hz'
      have := hB v z (hY v z (Or.inr (Or.inr hz')) hzp)
      rw [redistribute_bgpRoute this] at hred
      cases hred
    · rw [hR.noAnn] at ha; simp at ha
    · -- Received from a neighbor.
      have hsl : l.sender < N.size := by
        simp only [Array.getElem?_eq_some_iff] at hk
        obtain ⟨h, _⟩ := hk
        exact h
      have hkr : k = N.routers[l.sender] := by
        simp only [Array.getElem?_eq_some_iff] at hk
        obtain ⟨_, h⟩ := hk
        exact h.symm
      subst hkr
      have hzp : z.network = p := (Reasoning.importRoute_network himp).1.symm.trans hyp
      rw [states_eq N Y l.sender hsl] at hxs
      obtain ⟨k, hk', hke⟩ := hR.bgpLinks l hl
      rw [hk] at hk'
      cases hk'
      have hprov := exports_inBlock (block := fun q => q == p)
        (U := (Y ⟨l.sender, hsl⟩).bgpBest ++ (Y ⟨l.sender, hsl⟩).main) hxs
        (fun y hy _ => Array.mem_append_left _ hy) (fun y hy _ => Array.mem_append_right _ hy)
        hke.noAddPath (by rw [hke.noGenerated]; simp) hz (by simp [InBlock, hzp])
      obtain ⟨r, hrU, hrp, hexp⟩ := hprov
      have hrp' : r.network = p := by simpa [InBlock] using hrp
      have hgood : Good ⟨l.sender, hsl⟩ r := by
        rcases Array.mem_append.mp hrU with h | h
        · exact hY _ r (Or.inr (Or.inl h)) hrp'
        · exact hY _ r (Or.inr (Or.inr h)) hrp'
      rcases hexp with hexp | ⟨hnb, -⟩
      · exact hT v l hl hsl r z y hrp' hgood hexp himp
      · rw [hB _ r hgood] at hnb; cases hnb
    · exact hW v x hx a ha e y he himp hyp
    · have := aggregateRoutes_nil _ _ (hR.noAggregates bp hbp) _ _ hys
      subst this; simp at hy'
  have hsel' : ∀ r, (r ∈ st.bgp ∨ r ∈ st.bgpBest) → r ∈ cands := by
    intro r hr
    have h1 : st.bgp = (selectBgp (Bgp.ribSettings bp) (Rib.ofRoutes (N.states Y N.routers[v].index).main) (N.states Y N.routers[v].index).bgp cands).1 := by
      rw [← hsel]
    have h2 : st.bgpBest = (selectBgp (Bgp.ribSettings bp) (Rib.ofRoutes (N.states Y N.routers[v].index).main) (N.states Y N.routers[v].index).bgp cands).2 := by
      rw [← hsel]
    rw [h1, h2] at hr
    exact mem_selectBgp hr
  have hstat : stat = #[] := by
    simp only [Router.activeStatics, hR.noStatics] at hstat
    simpa [Router.collect, pure, Except.pure] using hstat.symm
  have hgens : gens = #[] := by
    simp only [Router.generated, hR.noGenerated] at hgens
    simpa [pure, Except.pure] using hgens.symm
  have hospf' : ospfRes.2.2.2.2 = #[] := by
    exact ospf_res hR.noOspf hospf
  have hisis' : isisRes.2.2 = #[] := by
    exact isis_res hR.noIsis hisis
  intro r hr hrp
  rcases hr with hr | hr | hr
  · exact hcand r (hsel' r (Or.inl hr)) hrp
  · exact hcand r (hsel' r (Or.inr hr)) hrp
  · rw [hmain] at hr
    rcases main_mem hbp hstat hgens hospf' hisis' hr with hr | hr | hr
    · exact absurd hrp (hbase v r hr)
    · exact hcand r (hsel' r (Or.inl hr)) hrp
    · exact hcand r (hsel' r (Or.inr hr)) hrp

end FatTree.Exits.K40.Trial
