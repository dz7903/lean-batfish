import experiments.fattree.runs.trial.Invariant

/-!
# One router's update, taken apart
-/

namespace FatTree.Plain.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

theorem states_self (Y : network.system.States) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  unfold Network.states; simp [v.isLt]; rfl

theorem states_lt (Y : network.system.States) {k : Nat} (h : k < network.size) :
    network.states Y k = Y ⟨k, h⟩ := by
  unfold Network.states; simp [h]; rfl

theorem bgp_some (v : Fin network.size) : ∃ p, network.routers[v].bgp = some p ∧
    (Bgp.ribSettings p).multipath = false ∧ p.aggregates = #[] := by
  have h := bgp_parts v
  cases hp : network.routers[v].bgp with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, Array.isEmpty_iff,
      Bool.not_eq_true'] at h
    exact ⟨p, rfl, h.2, h.1⟩

/-- An update, taken apart: its main RIB and its BGP candidates. -/
theorem upd (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : FatTree.Quiet network v x) : ∃ st p, network.system.update v Y x = st ∧
    network.routers[v].step network.routers (network.states Y) x = .ok st ∧
    network.routers[v].bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
    p.aggregates = #[] ∧
    st.main = mainRib (network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)) ∧
    ∃ cands, network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) x = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
  have hx' : x = #[] := hx
  obtain ⟨st, hst, heq⟩ := update_ok network step_check v Y x (by simp [hx'])
  obtain ⟨p, hp, hm, hagg⟩ := bgp_some v
  obtain ⟨hs, hg, ho, hi, _⟩ := quiet_parts v
  have hmain := main_decomp hst hs hg ho hi hp
  rw [exposed_eq hm] at hmain
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  have hidx := index_eq v
  rw [hidx, states_self] at hbgp
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨st, p, heq, hst, hp, hm, hagg, hmain, cands, hc, ?_⟩
  rw [← hres]

/-- The routes for the destination in a main RIB after an update: `edge0_0`'s connected route,
or a best path. -/
theorem main_mem (v : Fin network.size) {st : RouterState}
    (hmain : st.main = mainRib (network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)))
    {y : Route} (hy : y ∈ st.main) (hn : y.network = dst) :
    (v.val = 12 ∧ y.bgp = none ∧ y.generated = false ∧ y.protocol = .connected ∧
      y.admin = 0 ∧ y.metric = 0 ∧ y.nonRouting = false) ∨
    (y ∈ st.bgpBest ∧ y.nonRouting = false) := by
  rw [hmain] at hy
  rcases Array.mem_append.mp (mem_mainRib hy) with h | h
  · rcases base_parts v y (Array.mem_toList_iff.mpr h) with h' | h'
    · exact absurd hn h'
    · exact Or.inl h'
  · obtain ⟨h1, h2⟩ := Array.mem_filter.mp h
    exact Or.inr ⟨h1, by simpa using h2⟩

/-- **The connected routes resolve the neighbors' addresses** after any update, and
`edge0_0` holds its connected route for the destination. -/
theorem qc_root (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : FatTree.Quiet network v x) (hY : ∀ w, Inv w (Y w)) :
    (∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes (network.system.update v Y x).main) l.session.remoteIp = true) ∧
    (v.val = 12 → ∃ c ∈ (network.system.update v Y x).main, c.network = dst ∧ c.bgp = none ∧
      c.generated = false ∧ c.protocol = .connected) := by
  have hinv := inv_update v Y x hx hY
  obtain ⟨st, p, heq, hst, hp, hm, hagg, hmain, _⟩ := upd v Y x hx
  rw [heq] at hinv ⊢
  have hfwd := (AllFwd.tables hinv.2).1
  refine ⟨fun l hl => ?_, fun hv => ?_⟩
  · obtain ⟨b, hb, hbn, hbr⟩ := link_resolve v l (Array.mem_toList_iff.mpr hl)
    have hb' : b ∈ network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting) :=
      Array.mem_append_left _ (Array.mem_toList_iff.mp hb)
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨b, hb', rfl, hbr⟩
    have hyf : y.nonForwarding = false := hfwd y (hmain ▸ hy)
    rw [hmain]
    exact resolvable_mainRib hy hyf (by decide) (hyn.trans hbn)
  · obtain ⟨b, hb, hbn⟩ := base12 v hv
    rcases base_parts v b hb with h | ⟨_, hbb, hbg, hbc, hba, hbm, hbr⟩
    · exact absurd hbn h
    have hb' : b ∈ network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting) :=
      Array.mem_append_left _ (Array.mem_toList_iff.mp hb)
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨b, hb', rfl, hbr⟩
    have hy' : y ∈ st.main := hmain ▸ hy
    refine ⟨y, hy', hyn.trans hbn, ?_⟩
    rcases main_mem v hmain hy' (hyn.trans hbn) with ⟨_, h1, h2, h3, _⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2, h3⟩
    · -- A best path would be a BGP route of `edge0_0`'s interface, beaten by the connected route.
      have hP : P (role v.val) y :=
        (Every.ofKeepsP hinv.1).2.2.1 y h1 (inBlock_iff.mpr (hyn.trans hbn))
      rw [hv] at hP
      rcases hP with h | ⟨a, _, _, _, hnr, _⟩ | ⟨a, _, _, _, _, hadm, _⟩
      · exact h
      · rw [h2] at hnr; cases hnr
      · have := mainRib_least hy hb' hbr hyn.symm
        simp [Rib.mainPreference, Rib.morePreferred, hba, hadm] at this

end FatTree.Plain.K4.Trial
