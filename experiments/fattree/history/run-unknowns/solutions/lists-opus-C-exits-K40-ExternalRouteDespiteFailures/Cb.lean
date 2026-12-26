import experiments.fattree.runs.trial.Defs

/-!
# The CB-graph of the network, and the requirement from it

For the prefix `p`, the tenants `S` and the cores `W` without announcement:

* the invariant (`Inv`): the router keeps the block of `p` within its interface `P S` (routes
  of its tier's `Base`, for the tenants `S`), and all its routes are usable for forwarding;
* the converged predicates (`Q`): `0` the router resolves its BGP neighbors' addresses (and
  its WAN neighbor's), `1` it selected an active route for `p`;
* roots and edges from `Graph`.

`requirement_of`: the invariant and *has* at every edge router give the requirement.
`connected_targets`: *has* at every edge router stays connected despite the failures.
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

/-! ## Checks by computation (no routes) -/

theorem norm_pair : ∀ a ∈ List.range 9, ∀ b ∈ List.range 9, 1 ≤ a → 1 ≤ b → norm [a, b] ∈ allNorm ∧ norm [a] ∈ allNorm := by
  decide

/-- Every edge router has a certificate, for every tenants. -/
theorem certs_ok : ∀ Sn ∈ allNorm, ∀ v : Fin n, tierN v.val = 0 → certOk Sn v (certFor Sn v) = true := by
  native_decide

/-- No router has a BGP session with itself. -/
theorem links_ne : ∀ i : Fin n, ∀ l ∈ (R i).bgpLinks, l.sender ≠ i.val := by
  native_decide

/-- No down link of `incoming` goes from a router to itself. -/
theorem incoming_ne : ∀ v : Fin n, ∀ x ∈ incoming[v.val]!, x.1 ≠ v.val := by
  native_decide

/-! ## Facts -/

theorem norm_mem {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    norm S ∈ allNorm := by
  match S, hne, h2 with
  | [a], _, _ =>
    have := hS a (by simp)
    exact (norm_pair a (List.mem_range.mpr (by omega)) a (List.mem_range.mpr (by omega)) this.1 this.1).2
  | [a, b], _, _ =>
    have ha := hS a (by simp)
    have hb := hS b (by simp)
    exact (norm_pair a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr (by omega)) ha.1 hb.1).1

theorem edgesN_ne {S : List Nat} : ∀ e ∈ edgesN S, e.src ≠ e.dst := by
  intro e he
  simp only [edgesN, List.mem_flatMap, List.mem_filterMap] at he
  obtain ⟨v, -, ⟨u, C⟩, hmem, hsome⟩ := he
  split at hsome
  · rename_i h
    cases hsome
    intro heq
    exact incoming_ne v _ hmem (by simpa [downEdge] using congrArg Fin.val heq)
  · cases hsome

theorem tierN_of_isEdge {i : Fin n} (h : IsEdge network i) : tierN i.val = 0 := by
  simp only [IsEdge, hostOf, Fin.getElem_fin] at h
  unfold tierN
  rw [dif_pos (by with_reducible exact i.isLt)]
  simp [h]

theorem bothWays_spec {F : List (Fin n × Fin n)} (hF : ∀ l ∈ F, Link network l.1 l.2) :
    ∀ x ∈ bothWays network F, x.1 ≠ x.2 ∧ ∃ y ∈ F, sameLink x y = true := by
  intro x hx
  simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
  have hne : i ≠ j := by
    obtain ⟨l, hl, hs⟩ := hF _ hij
    intro h
    subst h
    simp only [Fin.getElem_fin] at hl
    exact links_ne i l hl hs
  rcases hx with rfl | rfl
  · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
  · exact ⟨fun h => hne h.symm, (i, j), hij, by simp [sameLink]⟩

/-- **Connectivity**: *has* at every edge router despite the failures. -/
theorem connected_targets {S : List Nat} {W : List (Fin n)} {F : List (Fin n × Fin n)}
    (hS : norm S ∈ allNorm) (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length + W.length ≤ 7) :
    ∀ f ∈ targets, Connected (avoiding Root.links (bothWays network F) (roots W))
      (avoiding Edge.links (bothWays network F) (edgesN (norm S))) f.1 f.2 := by
  intro f hf
  simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    beq_iff_eq] at hf
  obtain ⟨v, hv, rfl⟩ := hf
  exact connected_of_cert (certs_ok _ hS v hv) hk (bothWays_spec hF)

/-- `externalTag` is `extC`. -/
theorem externalTag_eq : externalTag = extC := by decide

/-- **The requirement** follows from the invariant and *has* at the edge routers. -/
theorem requirement_of {p : Prefix} {S : List Nat} (Y : Fin n → RouterState)
    (hY : ∀ v, Inv p S v (Y v)) (hQ : ∀ f ∈ targets, Qc p f.1 f.2 (Y f.1)) :
    External.Requirement network p S Y := by
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · have := hQ (i, 1) (by
      simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq]
      exact ⟨i, tierN_of_isEdge hi, rfl⟩)
    simp only [Qc, Nat.one_ne_zero, ↓reduceIte] at this
    obtain ⟨r, hr, hrp, -⟩ := this
    exact ⟨r, hr, hrp⟩
  · obtain ⟨hrb, hrp⟩ := hr
    have hfit := (Every.ofKeepsP (hY i).1).2.2.1 r hrb (by simp [InBlock, block, hrp])
    obtain ⟨⟨-, -, a, ha, hattrs⟩, hten⟩ := hfit
    refine ⟨?_, hten⟩
    have hext : a.communities.contains extC = true := by
      unfold AttrsOk at hattrs
      split at hattrs <;> simp_all
    simp [communitiesOf, ha, externalTag_eq, hext]

end FatTree.Exits.K40.Trial
