import experiments.fattree.runs.trial.Step

/-!
# The conditions of the CB-graph's roots and edges

* `conn`: the router's main RIB resolves the addresses it hears its neighbors from; any update
  gives it (connected routes).
* `sel`: the router selects a route for the prefix, active in its main RIB. A core gets it from
  the WAN's announcement (`wan_delivers*`), a router below from a neighbor that has it, over a
  link the solver shows delivers it (`linksVc`, label `deliver`).
-/

namespace FatTree.Exits.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- The converged predicates: 0 is `conn`, 1 is `sel`. -/
def Q (p : Prefix) (v : Fin network.size) (i : Nat) (X : RouterState) : Prop :=
  if i = 0 then
    (∀ l ∈ network.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
    (∀ e ∈ network.routers[v].externalPeers, Bgp.resolvable (Rib.ofRoutes X.main) e.1 = true)
  else ∃ b ∈ X.bgpBest, b.network = p ∧ (Rib.ofRoutes X.main).isActive b = true

theorem base_outside {p : Prefix} (hp : External p) (i : Fin network.size) :
    network.routers[i].base.all (outsideB (block p) ·.network) = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h16⟩ := shape_of i
  simp only [Array.all_eq_true', outsideB, Bool.not_eq_true', block]
  intro y hy
  have hf := h16 y hy
  simp only [List.any_eq_true] at hf
  obtain ⟨q, hq, hc⟩ := hf
  cases he : (y.network == p)
  · rfl
  · have : y.network = p := by simpa using he
    rw [this, hp q hq] at hc; cases hc

/-- **`conn` after any update.** -/
theorem conn_update {p : Prefix} (hp : External p) (S : List Nat) (W : List (Fin network.size))
    (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hadm : Announced network p S W v x) (hY : ∀ w, Inv p S w (Y w)) :
    Q p v 0 (network.system.update v Y x) := by
  have hinv := inv_update hp S W v Y x hadm hY
  obtain ⟨st, hst, heq⟩ := update_eq v Y hadm
  rw [heq] at hinv ⊢
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hf := (hinv.2.tables).1
  have key : ∀ nh : Ip, (network.routers[v].base.any fun y =>
      !y.nonRouting && y.network == Prefix.make nh y.network.len) = true →
      Bgp.resolvable (Rib.ofRoutes st.main) nh = true := by
    intro nh h
    simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨y, hy, hnr, hnet⟩ := h
    obtain ⟨rs, hrs, hyrs⟩ : ∃ rs, st.main = mainRib rs ∧ y ∈ rs :=
      ⟨_, hmain, by simp only [Array.mem_append, or_assoc]; exact Or.inl hy⟩
    obtain ⟨y', hy', hn'⟩ := mainRib_nonempty ⟨y, hyrs, rfl, hnr⟩
    rw [hrs]
    refine resolvable_mainRib hy' ?_ y.network.len.isLt (hn'.trans hnet)
    have := hf y' (by rw [hrs]; exact hy')
    exact this
  have hc := conn_shape v
  simp only [connShape, Bool.and_eq_true, Array.all_eq_true'] at hc
  simp only [Q, if_pos]
  exact ⟨fun l hl => key _ (hc.1 l hl), fun e he => key _ (hc.2 e he)⟩

/-- **`sel` after an update that has a candidate for the prefix.** -/
theorem sel_update {p : Prefix} (hp : External p) (S : List Nat) (W : List (Fin network.size))
    (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hadm : Announced network p S W v x) (hY : ∀ w, Inv p S w (Y w))
    (hcand : ∀ q cands, network.routers[v].bgp = some q →
      network.routers[v].bgpCandidates network.routers q (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) x = .ok cands → ∃ y ∈ cands, y.network = p) :
    Q p v 1 (network.system.update v Y x) := by
  have hinv := inv_update hp S W v Y x hadm hY
  obtain ⟨st, hst, heq⟩ := update_eq v Y hadm
  rw [heq] at hinv ⊢
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [states_self] at hbgp
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (bgp_some v)
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hq hbgp
  obtain ⟨y, hy, hyp⟩ := hcand q cands hq hcands
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings q)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  replace hb : b ∈ st.bgpBest := by
    have := congrArg Prod.snd hsel
    simp only at this
    rw [this]; exact hb
  -- `b` is a routing route, by the invariant.
  have hbP : PS S v.val b := (Every.ofKeepsP hinv.1).2.2.1 b hb
    (show block p b.network = true by simp [block, hbn, hyp])
  obtain ⟨_, _, _, _, _, _, _, _, _, h10, h11, _, _, h14, _, _⟩ := shape_of v
  obtain ⟨others, hout, hmain⟩ := step_main_blockP hst (blockRouter hp S v) (base_outside hp v)
    (by exact (inv_states hY network.routers[v].index).1)
    (by rw [h10]; intro l hl; simp at hl) (by rw [h11]; intro l hl; simp at hl)
  rw [hq] at hmain
  have hexp : exposed (Bgp.ribSettings q) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, (h14 q hq).2]
  simp only [hexp] at hmain
  obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbP.1.1.2.1]⟩),
      hbn.trans hyp, hbP.1.1.2.1⟩
  refine ⟨y', ?_, hy'n, by rw [hmain]; exact isActive_mainRib hy'⟩
  rcases Array.mem_append.mp (mem_mainRib hy') with h | h
  · exact absurd (show block p y'.network = true by simp [block, hy'n]) (hout y' h)
  · exact (Array.mem_filter.mp h).1

end FatTree.Exits.K4.Sol
