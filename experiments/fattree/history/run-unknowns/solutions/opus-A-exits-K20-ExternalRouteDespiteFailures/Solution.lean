import experiments.fattree.spec.exits.k20.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.K20Cert
import experiments.fattree.runs.trial.LiveFacts

/-!
# Every edge router reaches an external prefix despite failures (20 pods)

The theorem follows from `FatTreeProof.of_facts` (`Assembly.lean`) with the facts about single
updates proved in `RouterFacts.lean` (safety) and `LiveFacts.lean` (liveness), and the checks
of the network evaluated in `K20Cert.lean`. See `NOTES.md`.
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model FatTree

theorem bitsFor_tags : ∀ S ∈ tenantSets, ∀ b : Bool,
    (S.map tenantTag ++ [externalTag] ++ (if b then [] else [downTag])).contains externalTag
      = true ∧
    ∀ t ∈ List.range 8,
      (S.map tenantTag ++ [externalTag] ++ (if b then [] else [downTag])).contains
        (tenantTag (t + 1)) = S.contains (t + 1) := by
  decide

theorem good_of_routeOK {N : Network} {S : List Nat} (hS : S ∈ tenantSets) {i : Fin N.size}
    {r : Route} (h : RouteOK N S i r) :
    (communitiesOf r).contains externalTag = true ∧ ForTenants S r := by
  obtain ⟨_, _, hk, _⟩ := h
  have hb := bitsFor_tags S hS (decide (tierOf N i = 2))
  have hk' : ∀ c ∈ kSet, (communitiesOf r).contains c =
      (S.map tenantTag ++ [externalTag] ++
        (if decide (tierOf N i = 2) then [] else [downTag])).contains c := by
    intro c hc
    rw [show communitiesOf r = r.communities from rfl, hk c hc]
    unfold bitsFor
    by_cases ht : tierOf N i = 2 <;> simp [ht]
  refine ⟨(hk' externalTag (by decide)).trans hb.1, fun t ht1 ht8 => ?_⟩
  have := hk' (tenantTag t) (by
    simp only [kSet, List.mem_cons, List.mem_map, List.mem_range, Function.comp]
    right; right; right; right
    exact ⟨t - 1, by omega, by rw [Nat.sub_add_cancel ht1]⟩)
  have h2 := hb.2 (t - 1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel ht1] at h2
  rw [this, h2, List.contains_iff_mem]

theorem forTenants_congr {S S' : List Nat} (h : ∀ t, t ∈ S ↔ t ∈ S') :
    ForTenants S = ForTenants S' := by
  funext r
  apply propext
  unfold ForTenants
  constructor
  · intro hf t h1 h8; rw [hf t h1 h8, h]
  · intro hf t h1 h8; rw [hf t h1 h8, h]

end FatTreeProof

namespace FatTree.Exits.K20

open LeanBatfish LeanBatfish.Model

theorem external_route_despite_failures (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2)
    (F : List (Fin network.size × Fin network.size)) (hF : ∀ l ∈ F, Link network l.1 l.2)
    (W : List (Fin network.size)) (hk : F.length + W.length ≤ 3) :
    network.system.EventuallyStableExcept (bothWays network F) (Announced network p S W)
      network.init (External.Requirement network p S) := by
  obtain ⟨S', hS', hmem⟩ := FatTreeProof.normalize S hS hne h2
  have hFT := FatTreeProof.forTenants_congr hmem
  have hA : Announced network p S W = Announced network p S' W := by
    unfold Announced InOrder; rw [hFT]
  have hR : External.Requirement network p S = External.Requirement network p S' := by
    unfold External.Requirement; rw [hFT]
  rw [hA, hR]
  refine FatTreeProof.of_facts network p S' F W hF hk
    { Inv := FatTreeProof.Inv network p S'
      Warm := FatTreeProof.Warm network
      Open := fun u v => FatTreeProof.openB network S' u v = true
      Fed := fun c => FatTreeProof.fedB network S' c = true
      Ready := FatTreeProof.Ready network p
      ready := fun _ _ ⟨r, hr, hrn, _⟩ => ⟨r, hr, hrn⟩
      init := FatTreeProof.inv_empty network p S'
      step := fun i Y x hx hY => FatTreeProof.inv_step FatTreeProof.K20.safe hS' hp i Y x hx hY
      good := fun i x r hinv hsel =>
        FatTreeProof.good_of_routeOK hS' (hinv r (Or.inr (Or.inl hsel.1)) hsel.2)
      warm := fun i Y x hx =>
        FatTreeProof.warm_step FatTreeProof.K20.live FatTreeProof.K20.stepOk i Y x hx
      core := fun c hfed hcW Y x hx hY hw =>
        FatTreeProof.core_step FatTreeProof.K20.safe FatTreeProof.K20.live
          FatTreeProof.K20.stepOk hS' hp c hfed hcW Y x hx hY hw
      relay := fun u v hopen Y x hx hY hw hr =>
        FatTreeProof.relay_step FatTreeProof.K20.safe FatTreeProof.K20.live
          FatTreeProof.K20.stepOk hS' hp u v hopen Y x hx hY hw hr
      noSelf := FatTreeProof.noSelf_of FatTreeProof.K20.noSelf
      branches := fun e he => FatTreeProof.branches_of_cert FatTreeProof.K20.cert hS' e he }

end FatTree.Exits.K20
