import experiments.fattree.runs.trial.Lemmas

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning FatTree

section
variable {N : Network} {U Rr : Nat → Array Route} {e00 : Fin N.size}
  {E : List (IndexedCBGraph.Edge N.size Bool)}

theorem inBlock_dst {r : Route} (h : r.network = dst) : InBlock blk r := by
  show blk r.network = true
  simp [blk, h]

/-- A router other than `edge0_0` with a candidate for the destination selects one it sends on. -/
theorem qt_of_cand (H : Hyps N U Rr e00 E) {v : Fin N.size} (hv : v ≠ e00)
    {Y : Fin N.size → RouterState} {x : Input} (hx : Quiet N v x) (hY : ∀ w, Inv N U w (Y w))
    {st : RouterState} (h : N.routers[v].step N.routers (N.states Y) x = .ok st)
    {p : BgpProcess} (hp : N.routers[v].bgp = some p) {cands : Array Route}
    (hcands : N.routers[v].bgpCandidates N.routers p (N.states Y) (N.states Y N.routers[v].index)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main) x = .ok cands)
    {y : Route} (hy : y ∈ cands) (hyd : y.network = dst) : QT N v st := by
  have hinv := inv_step H hx hY h
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts h
  obtain ⟨cands', hcands', hres⟩ := Router.bgpStep_cands hp hbgp
  rw [hcands] at hcands'
  cases hcands'
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hy
  have hb' : b ∈ st.bgpBest := by
    have := congrArg Prod.snd hres; simp only at this; rw [this]; exact hb
  have hbase : N.routers[v].base.all (outsideB blk ·.network) = true := by
    simp only [Array.all_eq_true']
    intro c hc
    cases hcd : blk c.network
    · simp [outsideB, hcd]
    · exfalso
      have : c.network = dst := by simpa [blk] using hcd
      exact hv (H.base v c hc this).1
  obtain ⟨others, hothers, hmain⟩ := step_main_block (menu := menu) h (H.block v) hbase
    (by rw [old_eq H v Y, H.idx v]; exact (hY v).1) (fun l _ => (states_inv hY _).1)
    (fun l _ => (states_inv hY _).1)
  rw [hp] at hmain
  simp only [exposed, H.mp v p hp, Bool.not_false, ite_true] at hmain
  have hbU : b ∈ U v := (Every.ofKeeps hinv.1).2.2.1 b hb' (inBlock_dst (hbn.trans hyd))
  obtain ⟨_, hbnr⟩ := H.uBgp v hv b hbU (hbn.trans hyd)
  obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty (p := dst)
    (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hbnr]⟩), hbn.trans hyd, hbnr⟩
  have hy'b : y' ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib hy') with h1 | h1
    · exact absurd (inBlock_dst hy'n) (hothers y' h1)
    · exact (Array.mem_filter.mp h1).1
  have hy'U : y' ∈ U v := (Every.ofKeeps hinv.1).2.2.1 y' hy'b (inBlock_dst hy'n)
  refine ⟨y', hy'b, hy'n, (H.uBgp v hv y' hy'U hy'n).1, ?_⟩
  have hact := isActive_mainRib hy'
  rw [← hmain] at hact
  simp [keepB, hact]

/-- A CB-edge: once the sender selects a route it sends on, and the receiver resolves what it
imports, the receiver selects a route it sends on. -/
theorem edge_qt (H : Hyps N U Rr e00 E) {u v : Fin N.size} (hs : EdgeSpec N U Rr e00 u v)
    {Y : Fin N.size → RouterState} {x : Input} (hx : Quiet N v x) (hY : ∀ w, Inv N U w (Y w))
    (hsrc : QT N u (Y u)) (hown : QF N Rr v (Y v)) : QT N v (N.system.update v Y x) := by
  obtain ⟨hv, _, l, hl, hlu, hvb, hub, hadd, htr⟩ := hs
  obtain ⟨st, hst, heq⟩ := update_step H v Y hx
  rw [heq]
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hvb
  obtain ⟨pu, hpu⟩ := Option.isSome_iff_exists.mp hub
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, _⟩ := Router.bgpStep_cands hp hbgp
  have hk : N.routers[l.sender]? = some N.routers[u] := by
    rw [hlu]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hYu : N.states Y l.sender = Y u := by rw [hlu]; exact states_eq Y u.isLt
  rw [hYu] at hxs
  obtain ⟨r, hr, hrd, hrb, hkeep⟩ := hsrc
  have hrU : r ∈ U u := (Every.ofKeeps (hY u).1).2.2.1 r hr (inBlock_dst hrd)
  obtain ⟨ex, z, hex, hz, hzR⟩ := htr r hrU hrd hrb
  have hexm := exports_mem' hxs hpu hadd hr hkeep hex
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    rw [old_eq H v Y]; exact hown.1 z hzR
  have hxs' : N.routers[u].exports (N.states Y l.sender) l.session.reverse = .ok xs := by
    rw [hYu]; exact hxs
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs' ex hexm z hz hres
  have hyn : y.network = dst := by
    have := congrArg (·.1) hyk
    simp only [sourceKey] at this
    rw [this, (importRoute_network hz).1, (exportRoute_network hex).1, hrd]
  exact qt_of_cand H hv hx hY hst hp hcands hy hyn

end

end FatTree.Irregular.K12.Sol
