import experiments.fattree.spec.policies.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Plan
import experiments.fattree.runs.trial.RegexFacts
import experiments.fattree.runs.trial.EnvProof

/-!
# Every branch router reaches an external prefix (4 regions)
-/

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Company Company.Abs

/-- The class regexes do not see the network ASes prepended to a WAN path. -/
theorem class_inv (Ns : List Nat) (hNs : ∀ a ∈ Ns, a ∈ netAsns) (asns : List Nat)
    (hasns : ∀ b ∈ asns, 0 < b ∧ b < 4200000000) (u : Nat) :
    regexFind (classRegex u) (AsPath.render (((Ns ++ 64500 :: asns).map AsSet.single).toArray)) =
      regexFind (classRegex u) (AsPath.render (((64500 :: asns).map AsSet.single).toArray)) := by
  apply class_inv' Ns hNs asns hasns
  unfold classRes
  rcases u with _ | _ | _ | _ | u <;> simp [classRegex]

theorem reach_live {p : Prefix} {d t s : Nat} (hd : InDest d p) (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4)
    (hs1 : 1 ≤ s) (hs3 : s ≤ 3) (ψ : Schedule network.size) (hψ : ψ.Fair) (env : network.system.Env)
    (henv : ∀ τ i, Announced network p t s i (env τ i)) :
    ∀ n j (hj : j < network.size), j ∈ reachN d t s n →
      ∃ T, ∀ τ, T ≤ τ → ∃ r ∈ (network.system.run ψ env network.init τ ⟨j, hj⟩).bgpBest, r.network = p := by
  intro n
  induction n with
  | zero =>
    intro j hj hmem
    simp only [reachN, reach0, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hmem
    obtain ⟨_, ⟨⟨htier, hpeers⟩, hopen⟩⟩ := hmem
    refine has_eventually hd hd1 hd4 hs1 hs3 ψ env henv ⟨j, hj⟩ hψ (Or.inl ⟨?_, ?_⟩)
    · show tier (network.routers[(⟨j, hj⟩ : Fin network.size)].config.hostname) = some 3
      have h2 : network.routers[j]! = network.routers[(⟨j, hj⟩ : Fin network.size)] := by
        simp [getElem!_pos, hj]
      simp only [tierOf, h2] at htier
      revert htier
      cases tier (network.routers[(⟨j, hj⟩ : Fin network.size)].config.hostname) with
      | none => simp
      | some v => simp
    · have : network.routers[j]! = network.routers[(⟨j, hj⟩ : Fin network.size)] := by
        simp [getElem!_pos, hj]
      rw [this] at hopen
      exact wan_accepts (wan_env_ok' hd ht1 ht4) ⟨j, hj⟩ hopen
  | succ n ih =>
    intro j hj hmem
    simp only [reachN, reachStep, List.mem_filter, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
      List.contains_iff_mem, Array.any_eq_true', decide_eq_true_eq] at hmem
    obtain ⟨_, hmem | ⟨l, hl, ⟨hR, hdir⟩, hopen⟩⟩ := hmem
    · exact ih j hj hmem
    · have hjj : network.routers[j]! = network.routers[(⟨j, hj⟩ : Fin network.size)] := by
        simp [getElem!_pos, hj]
      rw [hjj] at hl hopen
      have hlt : l.sender < network.size := by
        cases hk : network.routers[l.sender]? with
        | none =>
          unfold linkOpen at hopen
          simp only [hk] at hopen
          split at hopen <;> simp at hopen
        | some k => simp only [Array.getElem?_eq_some_iff] at hk; exact hk.1
      obtain ⟨Tk, hTk⟩ := ih l.sender hlt hR
      exact has_eventually hd hd1 hd4 hs1 hs3 ψ env henv ⟨j, hj⟩ hψ
        (Or.inr ⟨l, hl, link_accepts (env_ok' hd ht1 ht4) hs1 hs3 ⟨j, hj⟩ l hl hdir hopen, ⟨l.sender, hlt⟩, rfl, Tk, hTk⟩)

theorem external_route (p : Prefix) (hp : External p) (d t s : Nat) (hd : InDest d p)
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    network.system.EventuallyStable (Announced network p t s) network.init
      (External.Requirement network p t s) := by
  intro ψ hψ env henv
  have hinv := inv_run hd hd1 hd4 hs1 hs3 ψ env henv
  have hplan : planOk d t s = true := by
    have := plans_ok
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show s = 1 ∨ s = 2 ∨ s = 3 by omega) with rfl | rfl | rfl <;> simp_all
  -- Every branch router eventually always has a route.
  have hbr : ∀ j (hj : j < network.size), tierOf j = 0 →
      ∃ T, ∀ τ, T ≤ τ → ∃ r ∈ (network.system.run ψ env network.init τ ⟨j, hj⟩).bgpBest, r.network = p := by
    intro j hj ht
    have := hplan
    simp only [planOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq,
      List.contains_iff_mem] at this
    rcases this j hj with h | h
    · exact absurd ht h
    · exact reach_live hd hd1 hd4 ht1 ht4 hs1 hs3 ψ hψ env henv 3 j hj h
  have hall : ∀ L : List Nat, ∃ T, ∀ j ∈ L, ∀ (hj : j < network.size), tierOf j = 0 → ∀ τ, T ≤ τ →
      ∃ r ∈ (network.system.run ψ env network.init τ ⟨j, hj⟩).bgpBest, r.network = p := by
    intro L
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons j L ih =>
      obtain ⟨T1, hT1⟩ := ih
      by_cases hj : j < network.size ∧ tierOf j = 0
      · obtain ⟨T2, hT2⟩ := hbr j hj.1 hj.2
        refine ⟨max T1 T2, fun j' hj' hjs ht τ hτ => ?_⟩
        rcases List.mem_cons.mp hj' with rfl | hj'
        · exact hT2 τ (by omega)
        · exact hT1 j' hj' hjs ht τ (by omega)
      · refine ⟨T1, fun j' hj' hjs ht τ hτ => ?_⟩
        rcases List.mem_cons.mp hj' with rfl | hj'
        · exact absurd ⟨hjs, ht⟩ hj
        · exact hT1 j' hj' hjs ht τ hτ
  obtain ⟨T, hT⟩ := hall (List.range network.size)
  refine ⟨T, fun τ hτ => ⟨?_, ?_⟩⟩
  · intro i hi
    have ht : tierOf i.val = 0 := by
      have h2 : network.routers[i.val]! = network.routers[i] := by simp [getElem!_pos, i.isLt]
      simp only [tierOf, h2]
      have : tier (network.routers[i].config.hostname) = some 0 := hi
      rw [this]; rfl
    obtain ⟨r, hr, hrp⟩ := hT i.val (List.mem_range.mpr i.isLt) i.isLt ht τ hτ
    exact ⟨r, hr, hrp⟩
  · intro i r hsel
    have hg := ((hinv τ i).2.1.2.1 r hsel.1 hsel.2).1
    obtain ⟨_, _, _, _, _, ⟨Ns, asns, hNs, hW, hpath⟩, hext, hsvc, _, _⟩ := hg
    refine ⟨hext, ?_, hsvc⟩
    intro u hu1 hu4
    show regexFind (classRegex u) r.asPath.render = .ok true ↔ u = t
    rw [hpath, class_inv Ns hNs asns hW.1 u]
    exact hW.2 u hu1 hu4

end Company.Policies.K4
