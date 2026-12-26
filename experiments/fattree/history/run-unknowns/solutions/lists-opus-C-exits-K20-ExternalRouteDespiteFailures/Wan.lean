import experiments.fattree.runs.trial.Defs2

/-!
# What the cores import from the WAN: the SMT solver's verification conditions
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Policy Std.WP

set_option maxRecDepth 100000
attribute [local irreducible] FatTree.Exits.K20.network FatTree.Exits.K20.snapshot

set_option maxHeartbeats 0 in
theorem wan_vc1 (L : LinkRes) (hT : L.impPolicy = some wanT1) (bs : Nat → Bool) (x : Route) (ip : Ip)
    (hx : Rt (MenuA bs L.imp.localAs) x) (hnh : x.nextHop = .ip ip) (hb : (bs 1 || bs 2 || bs 3 || bs 4 || bs 5 || bs 6 || bs 7 || bs 8) = true)
    (hf : fabricList.permits x.network = false) :
    L.vcImport x (WanPost bs ip) (fun _ => False) := by
  unfold LinkRes.vcImport
  rw [hT]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  rcases bgp with _ | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  · simp [Rt] at hx
  simp only [Rt, MenuA, TenL, Option.some.injEq, exists_eq_left', cTen, edgeASes, aggrASes,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx hnh hf ⊢
  split_ands_at_hyps
  generalize hQ : WanPost bs ip = Q
  staged_prepare hQ [WanPost, Rt, CoreN, CoreA, TenL, cTen, edgeASes, aggrASes, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, wanT1]
  all_goals crush

set_option maxHeartbeats 0 in
theorem wan_vc2 (L : LinkRes) (hT : L.impPolicy = some wanT2) (bs : Nat → Bool) (x : Route) (ip : Ip)
    (hx : Rt (MenuA bs L.imp.localAs) x) (hnh : x.nextHop = .ip ip) (hb : (bs 1 || bs 2 || bs 3 || bs 4 || bs 5 || bs 6 || bs 7 || bs 8) = true)
    (hf : fabricList.permits x.network = false) :
    L.vcImport x (WanPost bs ip) (fun _ => False) := by
  unfold LinkRes.vcImport
  rw [hT]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  rcases bgp with _ | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  · simp [Rt] at hx
  simp only [Rt, MenuA, TenL, Option.some.injEq, exists_eq_left', cTen, edgeASes, aggrASes,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx hnh hf ⊢
  split_ands_at_hyps
  generalize hQ : WanPost bs ip = Q
  staged_prepare hQ [WanPost, Rt, CoreN, CoreA, TenL, cTen, edgeASes, aggrASes, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, wanT2]
  all_goals crush

set_option maxHeartbeats 0 in
theorem wan_vc3 (L : LinkRes) (hT : L.impPolicy = some wanT3) (bs : Nat → Bool) (x : Route) (ip : Ip)
    (hx : Rt (MenuA bs L.imp.localAs) x) (hnh : x.nextHop = .ip ip) (hb : (bs 1 || bs 2 || bs 3 || bs 4 || bs 5 || bs 6 || bs 7 || bs 8) = true)
    (hf : fabricList.permits x.network = false) :
    L.vcImport x (WanPost bs ip) (fun _ => False) := by
  unfold LinkRes.vcImport
  rw [hT]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  rcases bgp with _ | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  · simp [Rt] at hx
  simp only [Rt, MenuA, TenL, Option.some.injEq, exists_eq_left', cTen, edgeASes, aggrASes,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx hnh hf ⊢
  split_ands_at_hyps
  generalize hQ : WanPost bs ip = Q
  staged_prepare hQ [WanPost, Rt, CoreN, CoreA, TenL, cTen, edgeASes, aggrASes, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, wanT3]
  all_goals crush

/-- Every core has one WAN session, whose import policy is one of the three. -/
theorem wan_cases : allR (fun i r => role i != 2 || (r.externalPeers.size == 1 &&
    r.externalPeers.all fun e =>
      let L := resolveLink none (configAt snapshot i) (configAt snapshot i) e.2
      L.impPolicy == some wanT1 || L.impPolicy == some wanT2 || L.impPolicy == some wanT3)) = true := by
  native_decide

end FatTree.Exits.K20.Trial
