import experiments.fattree.runs.trial.Send

/-!
# Facts about the network's structure, by evaluation

Each check is computed with the network as an argument, so that it is built once.
-/

namespace FatTree.Exits.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged FatTree

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Exits.K20.network FatTree.Exits.K20.snapshot

/-- Router `i` has index `i` and the configuration of the snapshot of the same index (by its
hostname, which is unique); its structure passes `routerStructB`; its sessions are of the four
kinds; only cores have peers outside the network. -/
def netCheck (N : Network) (s : Snapshot) : Bool :=
  N.size == s.configs.size &&
  (List.range N.size).all fun i =>
    match N.routers[i]? with
    | some r =>
      r.index == i && r.config.hostname == s.configs[i]!.hostname &&
        uniqueHost s s.configs[i]!.hostname && routerStructB r &&
        r.bgpLinks.all (fun l => kindOk N l.sender i && l.sender < N.size) &&
        (tierIn N i == 2 || r.externalPeers.isEmpty)
    | none => false

theorem netCheck_ok : netCheck network snapshot = true := by native_decide

theorem net_router {i : Nat} {r : Router} (h : network.routers[i]? = some r) :
    r.index = i ∧ r.config.hostname = snapshot.configs[i]!.hostname ∧
      uniqueHost snapshot snapshot.configs[i]!.hostname = true ∧ routerStructB r = true ∧
      (∀ l ∈ r.bgpLinks, kindOk network l.sender i = true ∧ l.sender < network.size) ∧
      (tierIn network i = 2 ∨ r.externalPeers.isEmpty = true) := by
  have hc := netCheck_ok
  simp only [netCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hc
  have hi : i < network.size := by
    rcases Nat.lt_or_ge i network.size with hi | hi
    · exact hi
    · simp [Array.getElem?_eq_none hi] at h
  have := hc.2 i hi
  rw [h] at this
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Array.all_eq_true', decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := this
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem net_cfg (i : Nat) (r : Router) (h : network.routers[i]? = some r) :
    r.config = configAt snapshot i := by
  obtain ⟨_, hn, hu, _⟩ := net_router h
  have hsz : network.size = snapshot.configs.size := by
    have hc := netCheck_ok
    simp only [netCheck, Bool.and_eq_true, beq_iff_eq] at hc
    exact hc.1
  have hi : i < network.size := by
    rcases Nat.lt_or_ge i network.size with hi | hi
    · exact hi
    · simp [Array.getElem?_eq_none hi] at h
  have hi' : i < snapshot.configs.size := hsz ▸ hi
  have hmem : r.config ∈ snapshot.configs := by
    have hr : r ∈ network.routers := Array.mem_of_getElem? h
    unfold FatTree.Exits.K20.network at hr
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hr
    exact config_mem_of_ofSnapshot snapshot (m := fun _ => true) ⟨j, hj⟩
  rw [configAt_eq, getElem!_pos snapshot.configs i hi']
  rw [getElem!_pos snapshot.configs i hi'] at hn hu
  exact config_eq_of_hostname snapshot hmem hi' hu hn

end FatTree.Exits.K20.Sol
