import experiments.fattree.runs.trial.Defs

/-!
# The tenant sets

The checks depend on the tenants only through which of them are in `S` (`allOk_congr`), and
every set of one or two tenants is, up to order and repetition, in `tenantSets`
(`tenant_cases`).
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model

theorem knAt_congr {S S' : List Nat} (h : ∀ t, t ∈ S ↔ t ∈ S') : knAt S = knAt S' := by
  funext t c; simp [knAt, h]

theorem knWan_congr {S S' : List Nat} (h : ∀ t, t ∈ S ↔ t ∈ S') : knWan S = knWan S' := by
  funext c; simp [knWan, h]

theorem goodKn_congr {S S' : List Nat} (h : ∀ t, t ∈ S ↔ t ∈ S') : goodKn S = goodKn S' := by
  funext t kn; simp [goodKn, h]

theorem linkRes_congr (N : Network) {S S' : List Nat} (h : ∀ t, t ∈ S ↔ t ∈ S') :
    linkRes N S = linkRes N S' := by
  funext v l; simp only [linkRes, knAt_congr h]

theorem allOk_congr (N : Network) {S S' : List Nat} (h : ∀ t, t ∈ S ↔ t ∈ S') :
    allOk N S = allOk N S' := by
  have e1 : linkSafe N S = linkSafe N S' := by
    funext v l; simp only [linkSafe, linkRes_congr N h, goodKn_congr h]
  have e2 : linkOpen N S = linkOpen N S' := by
    funext v l; simp only [linkOpen, linkRes_congr N h]
  have e3 : wanOk N S = wanOk N S' := by
    funext v e; simp only [wanOk, knWan_congr h, goodKn_congr h]
  have e4 : routerOk N S = routerOk N S' := by
    funext v; simp only [routerOk, e1, e3]
  have e5 : aggrReached N S = aggrReached N S' := by
    funext v; simp only [aggrReached, e2]
  have e6 : edgeReached N S = edgeReached N S' := by
    funext v; simp only [edgeReached, e2, e5]
  simp only [allOk, e4, e6]

theorem single_mem (a : Nat) (h1 : 1 ≤ a) (h8 : a ≤ 8) : [a] ∈ tenantSets := by
  have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem pair_mem (a b : Nat) (ha1 : 1 ≤ a) (ha8 : a ≤ 8) (hb1 : 1 ≤ b) (hb8 : b ≤ 8)
    (hab : a < b) : [a, b] ∈ tenantSets := by
  have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by omega
  have hb : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | decide | omega

theorem tenant_cases (S : List Nat) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ [])
    (h2 : S.length ≤ 2) : ∃ S' ∈ tenantSets, ∀ t, t ∈ S ↔ t ∈ S' := by
  match S, hS, hne, h2 with
  | [a], hS, _, _ =>
    have ha := hS a (by simp)
    exact ⟨[a], single_mem a ha.1 ha.2, fun t => Iff.rfl⟩
  | [a, b], hS, _, _ =>
    have ha := hS a (by simp)
    have hb := hS b (by simp)
    rcases Nat.lt_trichotomy a b with hab | rfl | hab
    · exact ⟨[a, b], pair_mem a b ha.1 ha.2 hb.1 hb.2 hab, fun t => Iff.rfl⟩
    · exact ⟨[a], single_mem a ha.1 ha.2, fun t => by simp⟩
    · exact ⟨[b, a], pair_mem b a hb.1 hb.2 ha.1 ha.2 hab, fun t => by simp [or_comm]⟩
  | _ :: _ :: _ :: _, _, _, h2 => simp at h2

end FatTree.Exits.K40.Sol
