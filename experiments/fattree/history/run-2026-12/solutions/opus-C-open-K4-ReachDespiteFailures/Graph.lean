import experiments.fattree.runs.trial.Lemmas
/-!
# The CB-graph of the proof
-/
namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- Router `k` (taken modulo the network's size). -/
def fin (k : Nat) : Fin network.size :=
  ⟨k % network.size, Nat.mod_lt _ (by rw [size_eq]; decide)⟩

theorem fin_val {k : Nat} (h : k < network.size) : (fin k).val = k := Nat.mod_eq_of_lt h

/-- The CB-roots: `conn` at every router; `sel` at `edge0_0`, given its `conn`. -/
def roots : List (Root network.size Pd) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
    [{ router := fin 12, own := [.conn], concl := .sel }]

/-- The CB-edges: `sel` over each link of `cbLinks`, given the receiver's `conn`. -/
def edges : List (Edge network.size Pd) :=
  cbLinks.map fun e => { src := fin e.1, prem := .sel, dst := fin e.2, own := [.conn], concl := .sel }

theorem edges_ne : ∀ e ∈ edges, e.src ≠ e.dst := by native_decide

def graph : SystemCBGraph network.system (Open network) Pd {} where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne := edges_ne
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := inv_update v Y x hx hY
  root_update r hr Y x hx hY hown := by
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
      exact conn_update v Y x hx
    · simp only [List.mem_singleton] at h
      subst h
      have h12 : 12 < network.size := by rw [size_eq]; decide
      exact root12_update (fin 12) (fin_val h12) Y x hx hY (hown .conn (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp he
    obtain ⟨hv, -, hu, -, -⟩ := cb_link huv
    refine edge_update (u := fin u) (v := fin v) ?_ Y x hx hY hsrc (hown .conn (by simp))
    rw [fin_val hu, fin_val hv]; exact huv

/-- The edge routers, whose `sel` the property needs. -/
def targets : List (Fin network.size × Pd) :=
  ((List.finRange network.size).filter fun i => decide (12 ≤ i.val)).map (·, .sel)

/-- Two link-disjoint chains to each target, found by search and checked by `chainsOk`. -/
def cert (f : Fin network.size × Pd) : List Chain := findChains roots edges 2 f.1 f.2

theorem cert_ok : ∀ f ∈ targets, chainsOk roots edges 1 f.1 f.2 (cert f) = true := by
  native_decide

end FatTree.Open.K4.Proof
