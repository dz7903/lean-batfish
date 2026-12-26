import Crush.Frontend.Tactic
import experiments.fattree.spec.exits.k20.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Links

/-!
# Every edge router reaches an external prefix (20 pods)

The proof is a converges-before graph (`Proof.Graph`): its invariant keeps the routes for the
prefix within symbolic interfaces (`KeepsBlockP`), its link conditions are proved by the SMT
solver (`Proof.Links`, `Proof.Wan`), and its connectivity is checked from chain certificates for
every list of one or two tenants (`Proof.chains_ok`). Eventual stability comes from
`SystemCBGraph.eventuallyStable`.
-/

namespace FatTree.Exits.K20

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
open FatTree.Exits.K20.Proof

attribute [local irreducible] network snapshot

theorem mem_roots {r : Root network.size Pi} (hr : r ∈ Proof.roots) :
    ∃ v : Fin network.size, r = { router := v, concl := .conn } ∨
      (tierOf v = 2 ∧ r = { router := v, own := [.conn], concl := .has }) := by
  unfold Proof.roots at hr
  obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp hr
  refine ⟨v, ?_⟩
  split at hv
  · rename_i hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨hc, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    exact Or.inl hv

theorem edge_ne {S : List Nat} {e : Edge network.size Pi} (he : e ∈ Proof.edges S) : e.src ≠ e.dst := by
  obtain ⟨x, hx, -, h, rfl⟩ := mem_edges he
  have hd := (List.mem_filter.mp hx).2
  simp only [beq_iff_eq] at hd
  intro heq
  have := congrArg Fin.val heq
  simp only at this
  rw [this] at hd
  omega

theorem external_route (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    network.system.EventuallyStable (Announced network p S []) network.init
      (External.Requirement network p S) := by
  have hne' : ∃ t ∈ S, 1 ≤ t ∧ t ≤ 8 := by
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil S hne
    exact ⟨t, ht, hS t ht⟩
  let G : SystemCBGraph network.system (Announced network p S []) Pi ({} : RouterState) :=
    { Inv := Inv p S
      Q := Q p
      roots := Proof.roots
      edges := Proof.edges S
      edge_ne := fun e he => edge_ne he
      inv_empty := fun _ => ⟨keepsBlockP_empty, allFwd_empty⟩
      inv_update := fun v Y x hadm hY => Proof.inv_update hp linkVcs v Y x hadm hY
      root_update := by
        intro r hr Y x hadm hY hown
        obtain ⟨v, rfl | ⟨hc, rfl⟩⟩ := mem_roots hr
        · obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok v Y x (announced_nh hadm.1)
          show Q p v .conn (network.system.update v Y x)
          rw [heq]
          exact conn_step v Y x hadm hY hst
        · exact has_root hp linkVcs hne' v hc Y x hadm hY (hown .conn (by simp))
      edge_update := by
        intro e he Y x hadm hY hsrc hown
        have hpr : e.prem = Pi.has ∧ Pi.conn ∈ e.own ∧ e.concl = Pi.has := by
          obtain ⟨x', _, _, _, he'⟩ := mem_edges he
          rw [he']; simp
        rw [hpr.2.2]
        exact edge_vc hp linkVcs he Y x hadm hY (hpr.1 ▸ hsrc) (hown .conn hpr.2.1) }
  refine G.eventuallyStable (X := network.init) (fun v => G.inv_empty v) targets
    (connected_targets (mem_allS hS hne h2)) _ ?_
  intro Y hInv hQ
  constructor
  · intro i hi
    have h0 := tier_of_isEdge i hi
    obtain ⟨y, hy, hyp, -⟩ := hQ (i, .has)
      (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simp [h0]⟩, rfl⟩)
    exact ⟨y, hy, hyp⟩
  · rintro i r ⟨hr, hrp⟩
    have hI : Ifc S i r :=
      (Every.ofKeepsP (hInv i).1).2.2.1 r hr (by simp [InBlock, blk, hrp])
    obtain ⟨⟨_, _, a, ha, hext, _⟩, hT, _⟩ := hI
    refine ⟨?_, hT⟩
    simp only [communitiesOf, ha, Option.map_some, Option.getD_some]
    rw [← extC_eq]
    exact hext

end FatTree.Exits.K20
