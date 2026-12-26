import experiments.fattree.runs.trial.Liveness

/-!
# The property, for any network that passes the checks
-/

namespace FatTree.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

theorem masks_pair0 : ∀ a ∈ List.range 9, ∀ b ∈ List.range 9, 1 ≤ a → a < b → [a, b] ∈ masks := by
  decide

theorem masks_single0 : ∀ a ∈ List.range 9, 1 ≤ a → [a] ∈ masks := by decide

theorem masks_pair (a : Nat) (ha : a < 9) (b : Nat) (hb : b < 9) (h1 : 1 ≤ a) (h2 : a < b) :
    [a, b] ∈ masks := masks_pair0 a (List.mem_range.2 ha) b (List.mem_range.2 hb) h1 h2

theorem masks_single (a : Nat) (ha : a < 9) (h1 : 1 ≤ a) : [a] ∈ masks :=
  masks_single0 a (List.mem_range.2 ha) h1

theorem tenants_eq_of {S S' : List Nat} (h : ∀ t, S.contains t = S'.contains t) :
    tenants S = tenants S' := by
  simp only [tenants, h]

theorem exists_mask {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    ∃ S' ∈ masks, tenants S = tenants S' := by
  match S, hne, h2 with
  | [a], _, _ =>
    have ha := hS a (by simp)
    exact ⟨[a], masks_single a (by omega) ha.1, rfl⟩
  | [a, b], _, _ =>
    have ha := hS a (by simp)
    have hb := hS b (by simp)
    rcases Nat.lt_trichotomy a b with hab | rfl | hab
    · exact ⟨[a, b], masks_pair a (by omega) b (by omega) ha.1 hab, rfl⟩
    · refine ⟨[a], masks_single a (by omega) ha.1, tenants_eq_of fun t => ?_⟩
      simp
    · refine ⟨[b, a], masks_pair b (by omega) a (by omega) hb.1 hab, tenants_eq_of fun t => ?_⟩
      simp only [List.contains_cons, List.contains_nil, Bool.or_false]
      exact Bool.or_comm _ _
  | _ :: _ :: _ :: _, _, h => simp at h

theorem tierOf_edge {N : Network} {i : Fin N.size} (h : IsEdge N i) : tierOf N.routers[i] = 0 := by
  unfold IsEdge hostOf at h
  show (tier N.routers[i].config.hostname).getD 3 = 0
  rw [h]; rfl

/-- **The property** for a network that passes the checks. -/
theorem external_route_of {N : Network} (hN : netCheck N = true) (hsc : N.stepCheckV2 = true)
    (p : Prefix) (hp : External p) (S : List Nat) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ [])
    (h2 : S.length ≤ 2) :
    N.system.EventuallyStable (Announced N p S []) N.init (External.Requirement N p S) := by
  obtain ⟨S', hS', hSS⟩ := exists_mask hS hne h2
  intro ψ hψ env henv
  have hlive : ∀ e : Fin N.size, tierOf N.routers[e] = 0 →
      ∃ T, ∀ t, T ≤ t → HasP p (N.system.run ψ env N.init t e) :=
    fun e he => edge_live hN hsc hS' hSS hp ψ hψ env henv e he
  let Tf : Fin N.size → Nat := fun e =>
    if h : tierOf N.routers[e] = 0 then Classical.choose (hlive e h) else 0
  refine ⟨maxOver Tf, fun t ht => ⟨?_, ?_⟩⟩
  · intro i hi
    have he := tierOf_edge hi
    have hT := Classical.choose_spec (hlive i he)
    have hle := le_maxOver Tf i
    have hTi : Tf i = Classical.choose (hlive i he) := dif_pos he
    obtain ⟨r, hr, hrn, _⟩ := hT t (by rw [hTi] at hle; omega)
    exact ⟨r, hr, hrn⟩
  · intro i r ⟨hr, hrn⟩
    have hg := inv_run hN hS' hSS hp ψ env henv t i r (Or.inr (Or.inl hr)) hrn
    refine ⟨hg.comm _ _ (lookup_externalTag _ _), fun t ht1 ht2 => ?_⟩
    have := hg.comm _ _ (lookup_tenant _ S t ht1 ht2)
    simp only [communitiesOf]
    show r.communities.contains (tenantTag t) = true ↔ t ∈ S
    rw [this]
    simp

end FatTree.Proof
