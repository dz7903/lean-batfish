import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Tables

/-!
# Basic facts about the routers, from the checks of `Facts`
-/

namespace FatTree.Irregular.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

attribute [local irreducible] FatTree.Irregular.K20.network FatTree.Irregular.K20.snapshot

theorem ok_of (i : Fin network.size) : routerOkB i = true := by
  have h := routers_ok
  simp only [List.all_eq_true, List.mem_range] at h
  exact h i i.isLt

theorem ok_parts (i : Fin network.size) :
    let r := network.routers[i]
    r.index = i.val ∧ i.val < snapshot.configs.size ∧
    r.config.hostname = (snapshot.configs[i.val]!).hostname ∧
    uniqueHost snapshot (snapshot.configs[i.val]!).hostname = true ∧
    ((clsOf i == .o) = (i.val == originIdx)) ∧
    r.base.all (fun y => !blk y.network || (i.val == originIdx && y.bgp.isNone && !y.generated)) = true ∧
    r.conditionalStatics.all (outsideB blk ·.network) = true ∧
    r.vrf.generatedRoutes.all (outsideB blk ·.network) = true ∧
    r.ospfLocal.all (outsideB blk ·.network) = true ∧
    r.isisLocal1.all (outsideB blk ·.network) = true ∧
    r.isisLocal2.all (outsideB blk ·.network) = true ∧
    r.ospf.isNone = true ∧ r.isis.isNone = true ∧
    r.announcements.all (outsideB blk ·.network) = true ∧
    (match r.bgp with
      | some p => p.aggregates.all (outsideB blk ·.network) && !(Bgp.ribSettings p).multipath
      | none => false) = true ∧
    r.externalPeers.isEmpty = true ∧
    r.config.exportBgpFromBgpRib = true ∧
    r.bgpLinks.all (fun l =>
      !l.session.reverse.additionalPaths &&
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
      decide (l.sender < network.size) && l.sender != i.val &&
      r.base.any (linkRoute l.session.remoteIp)) = true := by
  have h := ok_of i
  have hget : network.routers[i.val]! = network.routers[i] := by
    simp [getElem!_pos, i.isLt]
  simp only [routerOkB, hget, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at h ⊢
  exact h

theorem idx_eq (i : Fin network.size) : network.routers[i].index = i.val := (ok_parts i).1

theorem cfg_eq (i : Fin network.size) : network.routers[i].config = configAt snapshot i := by
  obtain ⟨-, hlt, hhost, huniq, -⟩ := ok_parts i
  have key : ∀ j : Fin network.size, network.routers[j].config ∈ snapshot.configs := by
    unfold network; exact config_mem_of_ofSnapshot snapshot
  have hmem := key i
  rw [configAt_eq]
  have : snapshot.configs[i.val]! = snapshot.configs[i.val] := by simp [getElem!_pos, hlt]
  rw [this] at hhost huniq ⊢
  exact config_eq_of_hostname snapshot hmem hlt huniq hhost

end FatTree.Irregular.K20.Proof
