import experiments.fattree.runs.trial.Edge

/-!
# The roots `conn`: a router's connected routes resolve its neighbors' addresses
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

/-- A route of the best preference there is gets into the main RIB. -/
theorem mem_mainRib_of_zero {rs : Array Route} {c : Route} (hc : c ∈ rs)
    (hnr : c.nonRouting = false) (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- The connected route of each BGP session's subnet, of the best preference. -/
theorem conn_base : ∀ v : Fin n, network.routers[v].bgpLinks.all (fun l =>
    network.routers[v].base.any (fun c => c.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ &&
      !c.nonForwarding && !c.nonRouting && c.admin == 0 && c.metric == 0)) = true := by
  native_decide

/-- `edge0_0`'s connected route for the destination. -/
theorem conn_dst : network.routers[i12].base.any (fun c => c.network == FatTree.dst &&
    c.bgp.isNone && c.protocol == .connected && !c.generated && !c.nonRouting && c.admin == 0 &&
    c.metric == 0) = true := by
  native_decide

theorem conn_update' (v : Fin n) (Y : Fin n → RouterState) (x : Input)
    (hx : Open network v x) :
    (∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes (network.system.update v Y x).main) l.session.remoteIp = true) ∧
    (v.val = 12 → ∃ c ∈ (network.system.update v Y x).main, c.network = FatTree.dst ∧
      c.bgp = none ∧ c.protocol = .connected ∧ c.generated = false) := by
  obtain ⟨st, hst, hup⟩ := update_ok network stepCheck_ok v Y x (open_nextHop hx)
  rw [hup]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hbase : ∀ c ∈ network.routers[v].base, c.nonRouting = false → c.admin = 0 →
      c.metric = 0 → c ∈ st.main := by
    intro c hc hnr ha hm
    rw [hmain]
    refine mem_mainRib_of_zero ?_ hnr ha hm
    simp only [Array.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))
  refine ⟨fun l hl => ?_, fun h12 => ?_⟩
  · have := Array.all_eq_true'.mp (conn_base v) l hl
    obtain ⟨c, hc, hcp⟩ := Array.any_eq_true'.mp this
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcp
    obtain ⟨⟨⟨⟨hn, hf⟩, hnr⟩, ha⟩, hm⟩ := hcp
    have hcm := hbase c hc hnr ha hm
    rw [hmain] at hcm ⊢
    exact resolvable_mainRib hcm hf (by decide) hn
  · have hv : v = i12 := Fin.ext h12
    subst hv
    obtain ⟨c, hc, hcp⟩ := Array.any_eq_true'.mp conn_dst
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at hcp
    obtain ⟨⟨⟨⟨⟨⟨hn, hb⟩, hp⟩, hg⟩, hnr⟩, ha⟩, hm⟩ := hcp
    exact ⟨c, hbase c hc hnr ha hm, hn, hb, hp, hg⟩

end FatTree.Open.K4.Trial
