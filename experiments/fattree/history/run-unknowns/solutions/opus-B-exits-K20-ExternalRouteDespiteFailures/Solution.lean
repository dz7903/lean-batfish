import experiments.fattree.spec.exits.k20.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Connect
import experiments.fattree.runs.trial.VCs
import experiments.fattree.runs.trial.Checks

/-!
# Every edge router reaches an external prefix despite failures (20 pods)

The proof is a CB-graph of the network (`Trial.graph`): roots at the cores that receive the
WAN's announcement, edges along the links down the fat tree that are open for the tenants.
Eventual stability despite failures comes from `SystemCBGraph.eventuallyStableExcept`, with
connectivity of the edge routers' predicates from disjoint paths (`Trial.conn_edge`).
-/

namespace FatTree.Exits.K20

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

namespace Trial

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

theorem edge_ne_of_down {k j : Fin n} (h : isDown k j = true) : k ≠ j := by
  rintro rfl
  simp [isDown] at h

/-- The CB-graph, for the prefix `p`, the tenants `S` and the cores without announcements
`W`. -/
def graph (p : Prefix) (hp : External p) (S : List Nat) (hS : S ∈ allS) (W : List (Fin n)) :
    SystemCBGraph network.system (Adm p S W) P (show RouterState from {}) where
  Inv := Inv p S
  Q := Q p
  roots := roots W
  edges := edgesOf (openLinks S)
  edge_ne e he := by
    simp only [edgesOf, List.mem_map] at he
    obtain ⟨⟨k, j⟩, hkj, rfl⟩ := he
    exact edge_ne_of_down (mem_openLinks' hkj).1
  inv_empty v := inv_empty p S v
  inv_update v Y x hx hY := inv_update p hp S hS W v Y x hx hY
  root_update r hr Y x hx hY hown := by
    simp only [roots, List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true,
      Bool.not_eq_true'] at hr
    rcases hr with ⟨v, _, rfl⟩ | ⟨c, ⟨_, hc, hW⟩, rfl⟩
    · exact conn_update p S W v Y x hx hY
    · refine core_update p hp S hS W c hc ?_ Y x hx hY (hown .conn (by simp))
      intro hcW; have := List.contains_iff_mem.mpr hcW; simp_all
  edge_update e he Y x hx hY hsrc hown := by
    simp only [edgesOf, List.mem_map] at he
    obtain ⟨⟨k, j⟩, hkj, rfl⟩ := he
    exact edge_update p hp S hS W k j hkj Y x hx hY hsrc (hown .conn (by simp))

theorem mem_allS {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ [])
    (h2 : S.length ≤ 2) : S ∈ allS := by
  match S, hne, h2 with
  | [a], _, _ =>
    have := hS a (by simp)
    have : a ∈ [1, 2, 3, 4, 5, 6, 7, 8] := by simp; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | [a, b], _, _ =>
    have ha := hS a (by simp)
    have hb := hS b (by simp)
    have ha' : a ∈ [1, 2, 3, 4, 5, 6, 7, 8] := by simp; omega
    have hb' : b ∈ [1, 2, 3, 4, 5, 6, 7, 8] := by simp; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' hb'
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | _ :: _ :: _ :: _, _, h => simp at h

theorem cert_of {S : List Nat} {e : Fin n} (hS : S ∈ allS) (he : isEdgeB e = true) :
    certOk (openLinks S) e (certOf (openLinks S) e) = true := by
  have h := allCerts_ok
  unfold allCerts at h
  rw [List.all_eq_true] at h
  have h2 := h S hS
  unfold certsFor at h2
  rw [List.all_eq_true] at h2
  have h3 := h2 e (List.mem_finRange e)
  rw [he, Bool.not_true, Bool.false_or] at h3
  exact h3

end Trial

open Trial in
theorem external_route_despite_failures (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2)
    (F : List (Fin network.size × Fin network.size)) (hF : ∀ l ∈ F, Link network l.1 l.2)
    (W : List (Fin network.size)) (hk : F.length + W.length ≤ 3) :
    network.system.EventuallyStableExcept (bothWays network F) (Announced network p S W)
      network.init (External.Requirement network p S) := by
  have hS' := mem_allS hS hne h2
  let G := graph p hp S hS' W
  let targets : List (Fin n × P) := ((List.finRange n).filter isEdgeB).map (·, P.route)
  -- Failed links join two distinct routers, and each is one of `F` up to direction.
  have hself : ∀ x ∈ bothWays network F, x.1 ≠ x.2 := by
    intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨a, b⟩, hab, hx⟩ := hx
    obtain ⟨l, hl, hs⟩ := hF _ hab
    have hne : a ≠ b := by
      rintro rfl
      have := no_self
      simp only [List.all_eq_true] at this
      have := Array.all_eq_true'.mp (this a (List.mem_finRange a)) l hl
      simp [hs] at this
    rcases hx with rfl | rfl
    · exact hne
    · exact Ne.symm hne
  have hsame : ∀ x ∈ bothWays network F, ∃ y ∈ F, sameLink x y = true := by
    intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨a, b⟩, hab, hx⟩ := hx
    refine ⟨(a, b), hab, ?_⟩
    rcases hx with rfl | rfl <;> simp [sameLink]
  have hinit : ∀ v, G.Inv v (network.init v) := fun v => inv_empty p S v
  have hconn : ∀ f ∈ targets, Connected (avoiding Root.links (bothWays network F) G.roots)
      (avoiding Edge.links (bothWays network F) G.edges) f.1 f.2 := by
    intro f hf
    simp only [targets, List.mem_map, List.mem_filter] at hf
    obtain ⟨e, ⟨_, he⟩, rfl⟩ := hf
    have hce := cert_of hS' he
    have hr : G.roots = roots W := by simp only [G, graph]
    have he' : G.edges = edgesOf (openLinks S) := by simp only [G, graph]
    rw [hr, he']
    exact conn_edge hce hself hk hsame
  have hφ : ∀ Y : network.system.States, (∀ v, G.Inv v (Y v)) →
      (∀ f ∈ targets, G.Q f.1 f.2 (Y f.1)) → External.Requirement network p S Y := by
    intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
    · have he : isEdgeB i = true := by
        simp only [IsEdge] at hi
        simp [isEdgeB, tierOf, hi]
      obtain ⟨r, hr, hrp, _⟩ := hQ (i, P.route)
        (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, he⟩, rfl⟩)
      exact ⟨r, hr, hrp⟩
    · have := (hY i).2.1 r hr.1 hr.2
      exact ⟨this.2.2.2.1, this.2.2.2.2.1⟩
  exact G.eventuallyStableExcept hinit (bothWays network F) targets hconn _ hφ

end FatTree.Exits.K20
