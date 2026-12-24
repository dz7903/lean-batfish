import experiments.fattree.runs.trial.Inv

/-! The converged predicates, and the CB-roots `conn` and `connD`. -/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn, X => ∀ ip ∈ nhIps v.val, Bgp.resolvable (Rib.ofRoutes X.main) ip = true
  | .connD, X => ∃ y ∈ X.main, y.network = FatTree.dst ∧ y.nonRouting = false
  | .sel, X => ∃ r ∈ X.bgpBest, r.network = FatTree.dst ∧ r.protocol ≠ .connected ∧
      ((Rib.ofRoutes X.main).isActive r = true ∨ r.bgp.map (·.receivedFrom) = some .self)

theorem mainRib_nonRouting {rs : Array Route} {y : Route} (h : y ∈ mainRib rs) :
    y.nonRouting = false := by
  unfold mainRib at h
  have := (Array.mem_filter.mp (mem_bestBy h)).2
  simpa using this

theorem nhIps_linkNets {v : Fin network.size} {ip : Ip} (h : ip ∈ nhIps v.val) :
    blockC (Prefix.make ip ⟨31, by decide⟩) = true := by
  unfold blockC linkNets
  simp only [decide_eq_true_eq, List.mem_map, List.mem_flatMap, List.mem_range]
  exact ⟨ip, ⟨v.val, v.isLt, h⟩, rfl⟩

theorem root_conn {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w))
    (v : Fin network.size) : Q v .conn (network.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_step v Y
  rw [heq]
  have hinv := inv_step hY hst
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro ip hip
  obtain ⟨c, hc, hcn, hcr⟩ := f_conn v ip hip
  obtain ⟨y, hy, hyn⟩ : ∃ y ∈ st.main, y.network = c.network := by
    rw [hmain]; exact mainRib_nonempty ⟨c, by simp only [Array.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc)))), rfl, hcr⟩
  have hyC : blockC y.network = true := by rw [hyn, hcn]; exact nhIps_linkNets hip
  have hf := f_connFwd v y (memC_main hinv hy hyC) hyC
  rw [hmain] at hy ⊢
  exact resolvable_mainRib hy hf (by decide) (hyn.trans hcn)

theorem root_connD {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w))
    (v : Fin network.size) (hv : v.val = origin) : Q v .connD (network.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_step v Y
  rw [heq]
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨c, hc, hcn, hcr⟩ : ∃ c ∈ network.routers[v].base, c.network = FatTree.dst ∧
      c.nonRouting = false := by
    have : ∀ i : Fin network.size, i.val = origin → ∃ c ∈ network.routers[i].base,
        c.network = FatTree.dst ∧ c.nonRouting = false := by native_decide
    exact this v hv
  obtain ⟨y, hy, hyn⟩ : ∃ y ∈ st.main, y.network = c.network := by
    rw [hmain]; exact mainRib_nonempty ⟨c, by simp only [Array.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc)))), rfl, hcr⟩
  refine ⟨y, hy, hyn.trans hcn, ?_⟩
  rw [hmain] at hy
  exact mainRib_nonRouting hy

end FatTree.Irregular.K4.Trial
