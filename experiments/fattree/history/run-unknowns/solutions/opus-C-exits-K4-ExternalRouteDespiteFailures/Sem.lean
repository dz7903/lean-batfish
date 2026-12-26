import experiments.fattree.runs.trial.Wan
import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Total

/-!
# Running the routers' policies never fails

Every policy but the cores' `FROM-WAN` passes the library's check `callOk`; `FROM-WAN` matches
a prefix list, which the check does not handle, and is shown total by unfolding it.
-/

namespace FatTree.Exits.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Policy Std.WP

macro "from_wan_total" c:num : tactic => `(tactic| (
  intro p hp ctx hc out
  simp only [LeanBatfish.Smt.reduceClosed, Option.some.injEq] at hp
  subst hp
  refine LeanBatfish.Smt.of_triple_ok (Q := fun _ => True) ?_ |>.elim fun a h => ⟨a, h.1⟩
  obtain ⟨config, original, direction, uoa, session, ok⟩ := ctx
  simp only at hc
  subst hc
  simp only [Policy.process, policy_unfold, transfer_simp, ↓reduceIte, LeanBatfish.Smt.reduceClosed,
    acl_cons, acl_nil, map_pure]
  generalize snapshot.configs[$c]! = cfg
  repeat' (first | (apply tri_ite <;> intro _) | (apply tri_pure; trivial))))

theorem fromWan8 : ∀ p, snapshot.configs[8]!.routingPolicies.find? "FROM-WAN" = some p →
    ∀ ctx : Context, ctx.config = snapshot.configs[8]! → ∀ out, Ok (Policy.process ctx p out) := by
  from_wan_total 8
theorem fromWan9 : ∀ p, snapshot.configs[9]!.routingPolicies.find? "FROM-WAN" = some p →
    ∀ ctx : Context, ctx.config = snapshot.configs[9]! → ∀ out, Ok (Policy.process ctx p out) := by
  from_wan_total 9
theorem fromWan10 : ∀ p, snapshot.configs[10]!.routingPolicies.find? "FROM-WAN" = some p →
    ∀ ctx : Context, ctx.config = snapshot.configs[10]! → ∀ out, Ok (Policy.process ctx p out) := by
  from_wan_total 10
theorem fromWan11 : ∀ p, snapshot.configs[11]!.routingPolicies.find? "FROM-WAN" = some p →
    ∀ ctx : Context, ctx.config = snapshot.configs[11]! → ∀ out, Ok (Policy.process ctx p out) := by
  from_wan_total 11

theorem policies_check : ∀ i : Fin 20, (snapshot.configs[i.val]!.routingPolicies.all fun np =>
    np.1 == "FROM-WAN" || callOk snapshot.configs[i.val]! (defaultNames snapshot.configs[i.val]!)
      policyFuel false np.2) = true := by native_decide

theorem no_fromWan : ∀ i : Fin 20, i.val ≠ 8 → i.val ≠ 9 → i.val ≠ 10 → i.val ≠ 11 →
    snapshot.configs[i.val]!.routingPolicies.find? "FROM-WAN" = none := by native_decide

theorem semOk_snapshot (i : Fin 20) : SemOk snapshot.configs[i.val]! := by
  intro name p hp ctx hctx out
  by_cases hn : name = "FROM-WAN"
  · subst hn
    by_cases h8 : i.val = 8
    · rw [h8] at hp hctx; exact fromWan8 p hp ctx hctx out
    by_cases h9 : i.val = 9
    · rw [h9] at hp hctx; exact fromWan9 p hp ctx hctx out
    by_cases h10 : i.val = 10
    · rw [h10] at hp hctx; exact fromWan10 p hp ctx hctx out
    by_cases h11 : i.val = 11
    · rw [h11] at hp hctx; exact fromWan11 p hp ctx hctx out
    rw [no_fromWan i h8 h9 h10 h11] at hp; cases hp
  · have hall := policies_check i
    simp only [NameMap.find?, Option.map_eq_some_iff] at hp
    obtain ⟨⟨n, p'⟩, hfind, rfl⟩ := hp
    have hmem := Array.mem_of_find?_eq_some hfind
    have hname : n = name := by simpa using Array.find?_some hfind
    simp only [Array.all_eq_true'] at hall
    have := hall _ hmem
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · exact absurd (hname ▸ h) hn
    · exact process_ok (D := defaultNames snapshot.configs[i.val]!) (by rw [hctx]; exact h)

theorem semOk (i : Fin network.size) : SemOk network.routers[i].config := by
  rw [config_eq, LeanBatfish.Staged.configAt_eq]
  have h := size_eq
  exact semOk_snapshot ⟨i.val, by omega⟩

end FatTree.Exits.K4.Sol
