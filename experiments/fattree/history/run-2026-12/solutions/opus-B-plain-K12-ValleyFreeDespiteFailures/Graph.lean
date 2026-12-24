import experiments.fattree.runs.trial.Converge

/-!
# The CB-graph: its roots and edges, and the chains certificate
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

attribute [local irreducible] FatTree.Plain.K12.network FatTree.Plain.K12.snapshot

abbrev n : Nat := network.size

/-- Every router's next hops resolve, for each of its sessions. -/
def resRoots : List (Root n Pred) :=
  (List.finRange n).flatMap fun v =>
    (network.routers[v].bgpLinks.toList.map fun l => { router := v, concl := .res l.sender })

def roots : List (Root n Pred) :=
  [{ router := o, concl := .conn }, { router := o, own := [.conn], concl := .best }] ++ resRoots

/-- The edge from the sender of `l` to `v`, if it leads away from `edge0_0`. -/
def edgeOf (v : Fin n) (l : BgpLink) : Option (Edge n Pred) :=
  if h : l.sender < n then
    if (locOf v).depth = (locOf l.sender).depth + 1 then
      some { src := ⟨l.sender, h⟩, prem := .best, dst := v, own := [.res l.sender], concl := .best }
    else none
  else none

def edges : List (Edge n Pred) :=
  (List.finRange n).flatMap fun v => network.routers[v].bgpLinks.toList.filterMap (edgeOf v)

theorem mem_roots {r : Root n Pred} (h : r ∈ roots) :
    r = { router := o, concl := .conn } ∨ r = { router := o, own := [.conn], concl := .best } ∨
      ∃ v u, r = { router := v, concl := .res u } := by
  simp only [roots, resRoots, List.cons_append, List.nil_append, List.mem_cons, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_map] at h
  rcases h with h | h | ⟨v, l, _, rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨v, l.sender, rfl⟩)

theorem mem_edges {e : Edge n Pred} (h : e ∈ edges) :
    ∃ l ∈ network.routers[e.dst].bgpLinks, l.sender = e.src.val ∧
      (locOf e.dst).depth = (locOf e.src).depth + 1 ∧ e.prem = .best ∧ e.concl = .best ∧
      e.own = [.res e.src.val] := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at h
  obtain ⟨v, l, hl, he⟩ := h
  unfold edgeOf at he
  split at he
  · split at he
    · rename_i hlt hd
      cases he
      exact ⟨l, Array.mem_toList_iff.mp hl, rfl, hd, rfl, rfl, rfl⟩
    · cases he
  · cases he

/-! ## The certificate -/

/-- The position of the edge from `u` to `w`. -/
def edgeIdx (u w : Nat) : Nat := edges.findIdx fun e => e.src.val == u && e.dst.val == w

/-- The neighbors of router `v`. -/
def nbrs (v : Nat) : List Nat := (network.routers[v]!).bgpLinks.toList.map (·.sender)

/-- Six link-disjoint chains from `edge0_0` to edge router `v`. -/
def cert (f : Fin n × Pred) : List Chain :=
  let v := f.1.val
  match locOf v with
  | .O => List.replicate 6 { root := 1, edges := [] }
  | .E0 => (nbrs v).map fun a => { root := 1, edges := [edgeIdx oi a, edgeIdx a v] }
  | .E1 => (nbrs v).map fun a =>
      -- a core of `a`'s group, and the aggregation router of pod 0 it is linked to
      let c := ((nbrs a).filter fun c => locOf c == .C).headD 0
      let a0 := ((nbrs c).filter fun a0 => locOf a0 == .A0).headD 0
      { root := 1, edges := [edgeIdx oi a0, edgeIdx a0 c, edgeIdx c a, edgeIdx a v] }
  | _ => []

def targets : List (Fin n × Pred) :=
  ((List.finRange n).filter fun (v : Fin n) => (locOf v.val).isEdge).map fun v => (v, Pred.best)

theorem cert_ok : ∀ f ∈ targets, chainsOk roots edges 5 f.1 f.2 (cert f) = true := by
  have : targets.all (fun f => chainsOk roots edges 5 f.1 f.2 (cert f)) = true := by native_decide
  simpa using this

end FatTree.Plain.K12.Sol
