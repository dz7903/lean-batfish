import experiments.fattree.spec.plain.k4.Model
import experiments.fattree.spec.Properties.EdgeValleyFree
import experiments.fattree.runs.trial.Graph

/-!
# V. Edge routers reach the destination along valley-free paths (4 pods, policy `plain`)

The proof builds a converges-before graph of the network (`Sol.graph`, see `Graph.lean`) and
concludes with `SystemCBGraph.eventuallyStable`: the predicates `Q v dst` of all routers are
connected to the CB-roots, and they give the requirement.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

theorem mem_edges {e : Edge network.size Idx} (h : e ∈ edges) :
    ∃ v : Fin network.size, ∃ l ∈ network.routers[v].bgpLinks, v.val ≠ 12 ∧
      dist l.sender + 1 = dist v.val ∧ e.src.val = l.sender ∧ e.dst = v ∧ e.prem = .dst ∧
      e.own = [.conn] ∧ e.concl = .dst := by
  unfold edges at h
  obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h
  split at hv
  · simp at hv
  · rename_i hv12
    unfold edgesInto at hv
    rw [List.mem_filterMap] at hv
    obtain ⟨l, hl, he⟩ := hv
    split at he
    · split at he
      · rename_i hd
        cases he
        exact ⟨v, l, Array.mem_toList_iff.mp hl, by simpa using hv12, by simpa using hd,
          rfl, rfl, rfl, rfl, rfl⟩
      · cases he
    · cases he

theorem mem_roots {r : Root network.size Idx} (h : r ∈ roots) :
    (r.own = [] ∧ r.concl = .conn) ∨ (r.router = v12 ∧ r.own = [.conn] ∧ r.concl = .dst) := by
  unfold roots at h
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_filter,
    beq_iff_eq] at h
  rcases h with ⟨v, rfl⟩ | ⟨v, hv, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨Fin.ext hv, rfl, rfl⟩

/-- The CB-graph. -/
def graph : SystemCBGraph network.system (FatTree.Quiet network) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨v, l, _, _, hd, hsrc, hdst, _⟩ := mem_edges he
    intro h
    rw [hdst] at h
    have : l.sender = v.val := hsrc ▸ congrArg Fin.val h
    rw [this] at hd
    omega
  inv_empty v := ⟨keepsBlock_empty, by intro y hy; simp [RouterState.routes] at hy⟩
  inv_update v Y x hx hY := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, _, hupd, hinv⟩ := update_spec v Y hY
    show Inv v (network.system.update v Y #[])
    rw [hupd]; exact hinv
  root_update r hr Y x hx hY hown := by
    have hx : x = #[] := hx
    subst hx
    rcases mem_roots hr with ⟨_, hc⟩ | ⟨hv, ho, hc⟩
    · rw [hc]
      exact root_conn r.router Y hY
    · rw [hc]
      have hown := hown .conn (by rw [ho]; simp)
      rw [hv] at hown ⊢
      exact root_dst Y hY hown
  edge_update e he Y x hx hY hsrc hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨v, l, hl, hv, hd, hs, hdst, hp, ho, hc⟩ := mem_edges he
    rw [hc]
    have hown := hown .conn (by rw [ho]; simp)
    rw [hp] at hsrc
    rw [hdst] at hown ⊢
    exact edge_dst v hv hl hd e.src hs.symm Y hY hsrc hown

theorem upDownB_sound {l : List Nat} (h : upDownB l = true) : FatTree.UpThenDown l := by
  simp only [upDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

def targets : List (Fin network.size × Idx) := (List.finRange network.size).map (·, .dst)

theorem targets_connected : ∀ f ∈ targets, Connected graph.roots graph.edges f.1 f.2 := by
  intro f hf
  simp only [targets, List.mem_map, List.mem_finRange, true_and] at hf
  obtain ⟨v, rfl⟩ := hf
  have h := connCheck_ok
  simp only [connCheck, List.all_eq_true, List.mem_finRange] at h
  exact Connected.of_connected (h v trivial)

theorem requirement (Y : network.system.States) (hQ : ∀ f ∈ targets, graph.Q f.1 f.2 (Y f.1)) :
    EdgeValleyFree.Requirement network Y := by
  have hdst : ∀ v, Qdst v.val (Y v) := fun v =>
    hQ (v, .dst) (by simp [targets])
  refine ⟨fun i => ?_, fun i hi r hr => ?_⟩
  · obtain ⟨r, hr, hrn⟩ := (hdst i).1
    exact ⟨r, hr, hrn⟩
  · have hrB := ((hdst i).2.1 r hr.1 hr.2).1
    have h := valleyCheck_ok
    simp only [valleyCheck, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
      bne_iff_ne, ne_eq, Array.all_eq_true'] at h
    rcases h i trivial with h | h
    · exact absurd hi h
    · have h := h r hrB
      unfold FatTree.ValleyFree
      revert h
      cases hp : FatTree.pathTiers network i r with
      | none => intro h; cases h
      | some l => intro h; exact ⟨l, rfl, upDownB_sound h⟩

end FatTree.Plain.K4.Sol

namespace FatTree.Plain.K4

open LeanBatfish LeanBatfish.Model

theorem valley_free :
    network.system.EventuallyStable (Quiet network) network.init
      (EdgeValleyFree.Requirement network) :=
  Sol.graph.eventuallyStable (fun v => Sol.graph.inv_empty v) Sol.targets Sol.targets_connected _
    fun Y _ hQ => Sol.requirement Y hQ

end FatTree.Plain.K4
