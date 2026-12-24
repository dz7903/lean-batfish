import experiments.fattree.spec.plain.k12.Model
import experiments.fattree.spec.Properties.EdgeValleyFreeDespiteFailures
import experiments.fattree.runs.trial.Graph

/-!
# VF for the 12-pod fat tree under `plain`, by a converges-before graph

The CB-graph (`Sol.cbGraph`) has, as roots, `edge0_0`'s connected route for the destination
(`conn`), `edge0_0`'s BGP route for it (`best`, which needs `conn`), and every router's
resolution of its neighbors' addresses (`res u`); as edges, for every link that leads one step
away from `edge0_0` in the fat tree (by the depth of the router's location), the route the
neighbor selects (`best`) gives the router a route one AS longer (`best`). Six link-disjoint
chains lead to every edge router (`Sol.cert`), so any 5 failed links leave one of them, and
`SystemCBGraph.eventuallyStable_chains` concludes. The invariant (`Sol.Inv`) says that every
route for the destination follows a walk of the fat tree from `edge0_0`; a walk no longer than
the depth of an edge router is up-then-down.
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

attribute [local irreducible] FatTree.Plain.K12.network FatTree.Plain.K12.snapshot

theorem inv_empty (v : Fin network.size) : Inv v {} := by
  refine ⟨fun r hr _ => ?_, fun _ r hr _ => ?_⟩
  · simp at hr
  · simp at hr

/-- The CB-graph. -/
def cbGraph : SystemCBGraph network.system (FatTree.Quiet network) Pred {} where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨l, hl, hls, _⟩ := mem_edges he
    intro h
    exact (linkFacts hl).sender_ne (by rw [hls, h])
  inv_empty := inv_empty
  inv_update v Y x hx hY := inv_update v Y x hx hY
  root_update r hr Y x hx hY hown := by
    rcases mem_roots hr with rfl | rfl | ⟨v, u, rfl⟩
    · exact root_conn Y x hx
    · exact root_best Y x hx hY (hown .conn (by simp))
    · exact root_res v u Y x hx
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨l, hl, hls, hd, hp, hc, ho⟩ := mem_edges he
    rw [hp] at hsrc
    rw [hc]
    exact edge_best hl hls hd Y x hx hY hsrc (hown _ (by rw [ho]; simp))

theorem good_bgp {v : Fin network.size} {r : Route} (h : Good v r) : r.bgp.isSome = true := by
  by_cases hvo : v = o
  · subst hvo
    unfold Good at h
    rw [if_pos rfl] at h
    have := oFacts.allOk r h
    simp only [originOk, Bool.and_eq_true] at this
    cases hb : r.bgp with
    | none => have := this.2; simp [hb] at this
    | some _ => rfl
  · exact (good_attrs hvo h).2.2.2.2

theorem requirement (Y : Fin network.size → RouterState) (hY : ∀ v, Inv v (Y v))
    (hQ : ∀ f ∈ targets, Q f.1 f.2 (Y f.1)) :
    FatTree.EdgeValleyFreeDespiteFailures.Requirement network Y := by
  intro i hi
  have hedge : (locOf i).isEdge = true := by
    have ht := (facts i).tier
    unfold FatTree.IsEdge FatTree.hostOf at hi
    rw [hi] at ht
    have := Option.some.inj ht
    cases h : locOf i <;> rw [h] at this <;> first | rfl | (simp [Loc.tier] at this)
  have hq : Q i .best (Y i) := hQ (i, .best)
    (List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hedge⟩, rfl⟩)
  obtain ⟨⟨r, hr, hrd, _⟩, hall⟩ := hq
  refine ⟨⟨r, hr, hrd⟩, fun r' ⟨hr', hr'd⟩ => ?_⟩
  have hg := (hY i).1 r' (Or.inr hr') hr'd
  obtain ⟨ls, hls, hw, hlen⟩ := plen_walk hg (good_bgp hg)
  have hc := walk_canon hw (by rw [← hlen]; exact hall r' hr' hr'd)
  refine ⟨_, ?_, canon_upThenDown hedge⟩
  rw [pathTiers_eq, hls, Option.map_some, hc]

theorem bothWays_ok (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2) :
    ∀ x ∈ FatTree.bothWays network F, x.1 ≠ x.2 ∧ ∃ y ∈ F, sameLink x y = true := by
  intro x hx
  simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
  obtain ⟨l, hl, hlj⟩ := hF (i, j) hij
  have hne : i ≠ j := by
    intro h
    exact (linkFacts hl).sender_ne (by rw [hlj, h])
  rcases hx with rfl | rfl
  · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
  · exact ⟨Ne.symm hne, (i, j), hij, by simp [sameLink]⟩

end FatTree.Plain.K12.Sol

namespace FatTree.Plain.K12

open LeanBatfish LeanBatfish.Model

attribute [local irreducible] FatTree.Plain.K12.network FatTree.Plain.K12.snapshot

theorem valley_free_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (EdgeValleyFreeDespiteFailures.Requirement network) :=
  Sol.cbGraph.eventuallyStable_chains (fun v => Sol.inv_empty v) Sol.targets 5 Sol.cert
    Sol.cert_ok _ (fun Y hY hQ => Sol.requirement Y hY hQ) (bothWays network F) F hk
    (Sol.bothWays_ok F hF)

end FatTree.Plain.K12
