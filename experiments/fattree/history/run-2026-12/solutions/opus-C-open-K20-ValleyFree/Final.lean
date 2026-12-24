import experiments.fattree.runs.trial.Graph

/-!
# The CB-graph of the network, and the property

`G` is a `SystemCBGraph` of `network.system` (inputs within `Open network`). Its predicates
`(v, true)` are all connected (checked by computation on the closure), and the requirement
follows from them and the invariant: every router selects a route for the destination, and
every route it selects is of its interface, hence valley-free (`Decode.lean`).
-/

namespace FatTree.Open.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Reasoning
open LeanBatfish.Theory IndexedCBGraph

attribute [local irreducible] network snapshot role

def originFin : Fin network.size := ⟨originIdx, by rw [size_eq]; decide⟩

def roots : List (Root network.size Bool) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := false }) ++
    [{ router := originFin, own := [false], concl := true }]

def edges : List (Edge network.size Bool) :=
  delivLinks.filterMap fun e =>
    if h : e.sender < network.size ∧ e.receiver < network.size then
      some { src := ⟨e.sender, h.1⟩, prem := true, dst := ⟨e.receiver, h.2⟩, own := [false],
             concl := true }
    else none

theorem edge_info {e : Edge network.size Bool} (he : e ∈ edges) :
    ∃ l ∈ (rt e.dst).bgpLinks, l.sender = e.src.val ∧ delivers (role e.src) (role e.dst) = true ∧
      e.prem = true ∧ e.own = [false] ∧ e.concl = true := by
  simp only [edges, List.mem_filterMap] at he
  obtain ⟨s, hs, he⟩ := he
  split at he
  · rename_i h
    cases he
    simp only [delivLinks, List.mem_flatMap, List.mem_range] at hs
    obtain ⟨v, hv, l, hl, hs⟩ := hs
    simp only [delivEntries] at hs
    split at hs
    · rename_i hd
      simp only [List.mem_singleton] at hs
      subst hs
      simp only [Fin.getElem?_fin, Array.getElem?_eq_getElem hv, Option.map_some,
        Option.getD_some, Array.mem_toList_iff] at hl
      exact ⟨l, hl, rfl, hd, rfl, rfl, rfl⟩
    · cases hs
  · cases he

def G : SystemCBGraph network.system (FatTree.Open network) Bool {} where
  Inv := Inv
  Q := Qf
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨l, hl, hs, -⟩ := edge_info he
    obtain ⟨-, hne, -⟩ := link_facts hl
    intro h
    exact hne (by rw [hs, h])
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := inv_update v Y x hx hY
  root_update r hr Y x hx hY hown := by
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · exact nh_root v Y x hx
    · exact origin_root originFin rfl Y x hx hY (hown false (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨l, hl, hs, hd, hp, ho, hc⟩ := edge_info he
    rw [hp] at hsrc
    rw [ho] at hown
    rw [hc]
    exact deliver_edge hl hs hd Y x hx hY hsrc (hown false (by simp))

def targets : List (Fin network.size × Bool) := (List.finRange network.size).map (·, true)

theorem closure_ok :
    (List.finRange network.size).all (fun v => decide ((v, true) ∈ closure roots edges 7)) = true := by
  native_decide

theorem connected_all : ∀ f ∈ targets, Connected G.roots G.edges f.1 f.2 := by
  intro f hf
  simp only [targets, List.mem_map, List.mem_finRange, true_and] at hf
  obtain ⟨v, rfl⟩ := hf
  have := List.all_eq_true.mp closure_ok v (List.mem_finRange v)
  exact connected_of_mem_closure (of_decide_eq_true this)

/-! ## The property -/

theorem vf_of_P (i : Fin network.size) {r : Route} (h : P i r) : FatTree.ValleyFree network i r := by
  have hself := tier_eq i
  have hre := regexes_ok
  have hds := regexes_ds
  simp only [Bool.and_eq_true] at hre hds
  unfold P at h
  revert h hself
  cases role i <;> intro h hself <;> simp only [PR, tierOfRole] at h hself
  · -- `edge0_0`: the empty path.
    have hp : r.asPath = #[] := (AsPath.render_eq_empty_iff _).mp h.1
    refine ⟨[0], ?_, [0], [], rfl, by simp, by simp⟩
    unfold FatTree.pathTiers
    rw [hp]
    simp [hself]
  · exact valleyFree_of_find hre.1.1.1.1.1.1.1 hre.1.1.1.1.1.1.2 hds.1.1.1 check_E hself h.1
  · exact valleyFree_of_find hre.1.1.1.1.1.2 hre.1.1.1.1.2 hds.1.1.2 check_A_core hself h.1
  · exact valleyFree_of_find hre.1.1.1.2 hre.1.1.2 hds.1.2 check_CA hself h.1
  · exact valleyFree_of_find hre.1.1.1.1.1.2 hre.1.1.1.1.2 hds.1.1.2 check_A_edge hself h.1
  · exact valleyFree_of_find hre.1.2 hre.2 hds.2 check_BCA hself h.1

theorem requirement (Y : network.system.States) (hY : ∀ v, Inv v (Y v))
    (hQ : ∀ f ∈ targets, Qf f.1 f.2 (Y f.1)) : ValleyFree.Requirement network Y := by
  intro i
  constructor
  · obtain ⟨b, hb, hbn, -⟩ := hQ (i, true) (by simp [targets])
    exact ⟨b, hb, hbn⟩
  · intro r ⟨hr, hrn⟩
    exact vf_of_P i ((Every.ofKeepsP (hY i)).2.2.1 r hr (by simp [InBlock, blk, hrn]))

theorem valley_free :
    network.system.EventuallyStable (FatTree.Open network) network.init
      (ValleyFree.Requirement network) :=
  G.eventuallyStable (fun _ => keepsBlockP_empty) targets connected_all _ requirement

end FatTree.Open.K20.Proof
