import experiments.fattree.runs.trial.LinkFacts
import LeanBatfishLib.Lemmas.Model.Blocks
import LeanBatfishLib.Lemmas.Routing.BgpRoutes

/-!
# The invariant of a router's update

`Inv`: every route for `p` a router holds in its BGP RIB, best paths and main RIB satisfies
`RouteOK` at that router. `inv_step` proves that an update keeps it, from the checks.
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model FatTree

def Inv (N : Network) (p : Prefix) (S : List Nat) (i : Fin N.size) (x : RouterState) : Prop :=
  ∀ r, (r ∈ x.bgp ∨ r ∈ x.bgpBest ∨ r ∈ x.main) → r.network = p → RouteOK N S i r

theorem inv_empty (N : Network) (p : Prefix) (S : List Nat) (i : Fin N.size) :
    Inv N p S i {} := by
  intro r hr
  simp at hr

structure Shape (N : Network) (v : Fin N.size) : Prop where
  bgp : ∃ bp, N.routers[v].bgp = some bp ∧ (Bgp.ribSettings bp).multipath = false ∧
    bp.aggregates = #[]
  announcements : N.routers[v].announcements = #[]
  statics : N.routers[v].conditionalStatics = #[]
  generated : N.routers[v].vrf.generatedRoutes = #[]
  ospf : N.routers[v].ospf = none
  isis : N.routers[v].isis = none
  index : N.routers[v].index = v.val
  base : ∀ b ∈ N.routers[v].base, ∃ q ∈ fabricBlocks, q.containsPrefix b.network = true

theorem shape_of {N : Network} {v : Fin N.size} (h : shapeB N v = true) : Shape N v := by
  simp only [shapeB, Bool.and_eq_true, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    beq_iff_eq, Array.all_eq_true', List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, ha⟩, hs⟩, hg⟩, ho⟩, hi⟩, _⟩, _⟩, hidx⟩, _⟩, hbase⟩, _⟩ := h
  refine ⟨?_, ha, hs, hg, ho, hi, hidx, hbase⟩
  split at hb
  · rename_i bp hbp
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at hb
    exact ⟨bp, hbp, hb.1, hb.2⟩
  · cases hb

theorem not_base {N : Network} {v : Fin N.size} (h : Shape N v) {p : Prefix} (hp : External p)
    {b : Route} (hb : b ∈ N.routers[v].base) : b.network ≠ p := by
  intro he
  obtain ⟨q, hq, hc⟩ := h.base b hb
  rw [he, hp q hq] at hc
  cases hc

theorem activeStatics_nil {r : Router} (h : r.conditionalStatics = #[]) {main : Rib}
    {stat : Array Route} (hs : r.activeStatics main = .ok stat) : stat = #[] := by
  unfold Router.activeStatics at hs
  rw [h] at hs
  simp [Router.collect, pure, Except.pure] at hs
  exact hs

theorem generated_nil {r : Router} (h : r.vrf.generatedRoutes = #[]) {main : Array Route}
    {gens : Array Route} (hs : r.generated main = .ok gens) : gens = #[] := by
  unfold Router.generated at hs
  rw [h] at hs
  simp [pure, Except.pure] at hs
  exact hs

theorem ospfStep_nil {r : Router} (h : r.ospf = none) {X : Nat → RouterState}
    {old : RouterState} {res : Array Route × Array Route × Array Route × Array Route × Array Route}
    (hs : r.ospfStep X old = .ok res) : res.2.2.2.2 = #[] := by
  unfold Router.ospfStep at hs
  rw [h] at hs
  simp [pure, Except.pure] at hs
  rw [← hs]

theorem isisStep_nil {r : Router} (h : r.isis = none) {net : Array Router} {X : Nat → RouterState}
    {old : RouterState} {res : Array Route × Array Route × Array Route}
    (hs : r.isisStep net X old = .ok res) : res.2.2 = #[] := by
  unfold Router.isisStep at hs
  rw [h] at hs
  simp [pure, Except.pure] at hs
  rw [← hs]

theorem sessionOk_of_linkSafe {N : Network} {S : List Nat} {v : Fin N.size} {l : BgpLink}
    (h : linkSafeB N S v l = true) : sessionOkB l.session.reverse = true := by
  unfold linkSafeB at h
  split at h
  · cases h
  · rename_i u _
    cases hrun : linkRun N v l (bitsFor (tierOf N u) S) with
    | none => rw [hrun] at h; cases h
    | some res =>
      obtain ⟨_, _, hs, _⟩ := linkRun_spec hrun
      exact hs

theorem states_eq {N : Network} (Y : Fin N.size → RouterState) {k : Nat} (hk : k < N.size) :
    N.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

/-- Every candidate route for `p` of a router's BGP RIB is good at the router. -/
theorem cand_ok {N : Network} (hsafe : safeB N = true) {S : List Nat} (hS : S ∈ tenantSets)
    {p : Prefix} (hp : External p) {W : List (Fin N.size)} {v : Fin N.size}
    {Y : Fin N.size → RouterState} (hY : ∀ k, Inv N p S k (Y k)) {x : Input}
    (hx : Announced N p S W v x) {bp : BgpProcess} (hbp : N.routers[v].bgp = some bp)
    {oldMain : Rib} {cands : Array Route}
    (h : N.routers[v].bgpCandidates N.routers bp (N.states Y) (Y v) oldMain x = .ok cands)
    {y : Route} (hy : y ∈ cands) (hyn : y.network = p) : RouteOK N S v y := by
  obtain ⟨hshv, hlinks, _⟩ := shape_of_safe hsafe hS v
  have hsh := shape_of hshv
  rcases bgpCandidates_from h hy with ⟨pol, mech, z, hz, hred⟩ | ⟨a, ha, _⟩ |
    ⟨l, hl, k, hk, xs, hxs, z, hz, himp⟩ | ⟨a, ha, e, he, himp⟩ | ⟨ys, hagg, hys⟩
  · have hzn : z.network = p := by rw [← Reasoning.redistribute_network hred, hyn]
    have hzok := hY v z (Or.inr (Or.inr hz)) hzn
    rw [redistribute_bgpRoute hzok.1] at hred
    cases hred
  · rw [hsh.announcements] at ha; simp at ha
  · have hlt : l.sender < N.size := by
      rcases Nat.lt_or_ge l.sender N.size with hlt | hge
      · exact hlt
      · rw [Array.getElem?_eq_none hge] at hk; cases hk
    let u : Fin N.size := ⟨l.sender, hlt⟩
    have hku := router_of_sender (u := u) rfl hk
    subst hku
    rw [states_eq Y hlt] at hxs
    have hzn : z.network = p := by rw [← (Reasoning.importRoute_network himp).1, hyn]
    have hso := sessionOk_of_linkSafe (hlinks l hl)
    simp only [sessionOkB, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      Array.isEmpty_iff] at hso
    obtain ⟨⟨_, hadd⟩, hgen⟩ := hso
    obtain ⟨w, hw, hwin, hexp⟩ := exports_inBlock (block := fun q => q == p)
      (U := (Y u).bgpBest ++ (Y u).main) hxs
      (fun r hr _ => Array.mem_append_left _ hr) (fun r hr _ => Array.mem_append_right _ hr)
      hadd (by rw [hgen]; simp) hz (by simp [InBlock, hzn])
    have hwn : w.network = p := by simpa [InBlock] using hwin
    have hwok : RouteOK N S u w := by
      rcases Array.mem_append.mp hw with hw | hw
      · exact hY u w (Or.inr (Or.inl hw)) hwn
      · exact hY u w (Or.inr (Or.inr hw)) hwn
    rcases hexp with hexp | ⟨hnb, _⟩
    · exact (link_safe hsafe hS hp hl rfl hwn hwok hexp himp).1
    · rw [hwok.1] at hnb; cases hnb
  · obtain ⟨network, asPath, communities, med, origin, hann⟩ := hx.1 a ha
    exact wan_safe hsafe hS hp ⟨network, asPath, communities, med, origin, hann⟩
      (hx.2.1 a ha) he himp hyn
  · obtain ⟨ag, hag, _⟩ := Reasoning.aggregateRoutes_network hagg y hys
    obtain ⟨bp', hbp', _, hnag⟩ := hsh.bgp
    rw [hbp] at hbp'
    cases hbp'
    rw [hnag] at hag
    simp at hag

theorem states_self {N : Network} {v : Fin N.size} (hsh : Shape N v) (Y : Fin N.size → RouterState) :
    N.states Y N.routers[v].index = Y v := by
  rw [hsh.index, states_eq Y v.isLt]

/-- Every route the BGP tables of an update hold for `p` is good. -/
theorem bgp_ok {N : Network} (hsafe : safeB N = true) {S : List Nat} (hS : S ∈ tenantSets)
    {p : Prefix} (hp : External p) {W : List (Fin N.size)} {v : Fin N.size}
    {Y : Fin N.size → RouterState} (hY : ∀ k, Inv N p S k (Y k)) {x : Input}
    (hx : Announced N p S W v x) {st : RouterState}
    (hb : N.routers[v].bgpStep N.routers (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) x =
      .ok (st.bgp, st.bgpBest))
    {y : Route} (hy : y ∈ st.bgp ∨ y ∈ st.bgpBest) (hyn : y.network = p) : RouteOK N S v y := by
  obtain ⟨hshv, _, _⟩ := shape_of_safe hsafe hS v
  obtain ⟨bp, hbp, _, _⟩ := (shape_of hshv).bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hbp hb
  have : y ∈ (selectBgp (Bgp.ribSettings bp) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).1 ∨
      y ∈ (selectBgp (Bgp.ribSettings bp) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
    rw [← hsel]; exact hy
  exact cand_ok hsafe hS hp hY hx hbp hc (mem_selectBgp this) hyn

theorem inv_step {N : Network} (hsafe : safeB N = true) {S : List Nat} (hS : S ∈ tenantSets)
    {p : Prefix} (hp : External p) {W : List (Fin N.size)} (v : Fin N.size)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Announced N p S W v x)
    (hY : ∀ k, Inv N p S k (Y k)) : Inv N p S v (N.system.update v Y x) := by
  obtain ⟨hshv, _, _⟩ := shape_of_safe hsafe hS v
  have hsh := shape_of hshv
  show Inv N p S v (N.routers[v].update N.routers (N.states Y) x)
  unfold Router.update
  split
  · rename_i st hst
    obtain ⟨ospfRes, isisRes, stat, gens, hos, his, hb, hstat, hgens, _, _, hmain⟩ :=
      step_parts hst
    rw [states_self hsh] at hos his hb hstat hgens
    intro y hy hyn
    rcases hy with hy | hy | hy
    · exact bgp_ok hsafe hS hp hY hx hb (Or.inl hy) hyn
    · exact bgp_ok hsafe hS hp hY hx hb (Or.inr hy) hyn
    · rw [hmain] at hy
      have hy := mem_mainRib hy
      rw [activeStatics_nil hsh.statics hstat, generated_nil hsh.generated hgens,
        ospfStep_nil hsh.ospf hos, isisStep_nil hsh.isis his] at hy
      simp only [Array.append_empty, Array.mem_append, Array.mem_filter] at hy
      rcases hy with hy | ⟨hy, _⟩
      · exact absurd hyn (not_base hsh hp hy)
      · obtain ⟨bp, hbp, _, _⟩ := hsh.bgp
        rw [hbp] at hy
        rcases mem_exposed hy with hy | hy
        · exact bgp_ok hsafe hS hp hY hx hb (Or.inl hy) hyn
        · exact bgp_ok hsafe hS hp hY hx hb (Or.inr hy) hyn
  · rw [states_self hsh]
    exact hY v

end FatTreeProof
