import experiments.fattree.runs.trial.Root
import experiments.fattree.runs.trial.Final

/-!
# The converges-before graph of the network for the destination

Converged predicates (`Q`): for every router, `Res` (its main RIB resolves its BGP neighbors'
addresses) and `Sel` (it selects a route for the destination, of its interface, that it sends
on); for the origin, also `Conn` (its connected route for the destination is in its main RIB).

* Roots: `Res` at every router; `Conn` at the origin; `Sel` at the origin, from its own `Conn`.
* Edges: `Sel` over the links origin → pod-0 aggregation, pod-0 aggregation → core, core →
  other aggregation routers, pod-0 aggregation → pod-0 edge, aggregation → edge of its pod, with
  the receiver's own `Res`.

The invariant is `KeepsBlockP` with the interfaces (`Keep.lean`).
-/

namespace FatTree.Irregular.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

attribute [local irreducible] FatTree.Irregular.K20.network FatTree.Irregular.K20.snapshot

inductive Ix where
  | res | conn | sel
  deriving DecidableEq, Repr

def Q (v : Fin network.size) : Ix → RouterState → Prop
  | .res => Res v
  | .conn => Conn
  | .sel => Sel v

def oFin : Fin network.size := ⟨originIdx, by rw [size_eq]; decide⟩

def roots : List (Root network.size Ix) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .res }) ++
    [{ router := oFin, concl := .conn }, { router := oFin, own := [.conn], concl := .sel }]

def edges : List (Edge network.size Ix) :=
  (List.finRange network.size).flatMap fun v =>
    network.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < network.size then
        if cbPair (clsOf l.sender) (clsOf v) then
          some { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.res], concl := .sel }
        else none
      else none

theorem mem_edges {e : Edge network.size Ix} (he : e ∈ edges) :
    ∃ v : Fin network.size, ∃ l ∈ network.routers[v].bgpLinks, ∃ h : l.sender < network.size,
      cbPair (clsOf l.sender) (clsOf v) = true ∧
      e = { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.res], concl := .sel } := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at he
  obtain ⟨v, l, hl, he⟩ := he
  split at he
  · rename_i h
    split at he
    · rename_i hcb
      exact ⟨v, l, Array.mem_toList_iff.mp hl, h, hcb, (Option.some.inj he).symm⟩
    · cases he
  · cases he

theorem o_val : oFin.val = originIdx := rfl

def graph : SystemCBGraph network.system (FatTree.Quiet network) Ix {} where
  Inv v x := KeepsBlockP blk (P v) x
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨v, l, hl, h, -, rfl⟩ := mem_edges he
    intro heq
    exact (sender_lt v hl).2 (congrArg Fin.val heq)
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := inv_step v Y x hx hY
  root_update r hr Y x hx hY hown := by
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨v, rfl⟩ | rfl | rfl
    · exact root_res v Y x hx
    · exact root_conn oFin o_val Y x hx
    · exact root_sel oFin o_val Y x hx hY (hown .conn (by simp))
  edge_update e he Y x hx hY hQ hown := by
    obtain ⟨v, l, hl, h, hcb, rfl⟩ := mem_edges he
    exact edge_sel v l hl hcb h Y x hx hY hQ (hown .res (by simp))





/-! ## Connectivity

Every router other than the origin has a CB-edge from a router of a lower class (`feedB`,
checked by computation on the topology), so every `Sel` is connected to the roots. -/

def lvl : Cls → Nat
  | .o => 0 | .a0 => 1 | .c => 2 | .e0 => 2 | .a => 3 | .e => 4

theorem lvl_lt {s r : Cls} (h : cbPair s r = true) : lvl s < lvl r := by
  cases s <;> cases r <;> simp_all [cbPair, lvl]

def feedB : Bool :=
  (List.finRange network.size).all fun v => v.val == originIdx ||
    network.routers[v].bgpLinks.any fun l =>
      decide (l.sender < network.size) && cbPair (clsOf l.sender) (clsOf v)

theorem feed_ok : feedB = true := by native_decide

theorem feed (v : Fin network.size) (hv : v.val ≠ originIdx) :
    ∃ l ∈ network.routers[v].bgpLinks, ∃ h : l.sender < network.size,
      cbPair (clsOf l.sender) (clsOf v) = true := by
  have h := feed_ok
  simp only [feedB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    beq_iff_eq] at h
  rcases h v with h | h
  · exact absurd h hv
  · obtain ⟨l, hl, hc⟩ := Array.any_eq_true'.mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨l, hl, hc.1, hc.2⟩

theorem conn_res (v : Fin network.size) : Connected roots edges v .res :=
  .root ({ router := v, concl := .res } : Root network.size Ix) (by simp [roots]) (by simp)

theorem conn_origin : Connected roots edges oFin .sel :=
  .root ({ router := oFin, own := [.conn], concl := .sel } : Root network.size Ix) (by simp [roots]) (by
    intro j hj
    simp only [List.mem_singleton] at hj
    subst hj
    exact .root ({ router := oFin, concl := .conn } : Root network.size Ix) (by simp [roots]) (by simp))

theorem conn_sel : ∀ n (v : Fin network.size), lvl (clsOf v) ≤ n → Connected roots edges v .sel := by
  intro n
  induction n with
  | zero =>
    intro v hv
    have hc : clsOf v = .o := by revert hv; cases clsOf v <;> simp [lvl]
    have : v = oFin := Fin.ext ((cls_o_iff v).mp hc)
    subst this
    exact conn_origin
  | succ n ih =>
    intro v hv
    by_cases ho : v.val = originIdx
    · have : v = oFin := Fin.ext ho
      subst this
      exact conn_origin
    · obtain ⟨l, hl, h, hcb⟩ := feed v ho
      have he : ({ src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.res], concl := .sel } :
          Edge network.size Ix) ∈ edges := by
        simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
        exact ⟨v, l, Array.mem_toList_iff.mpr hl, by simp [h, hcb]⟩
      refine .edge _ he (ih _ ?_) (by
        intro j hj
        simp only [List.mem_singleton] at hj
        subst hj
        exact conn_res v)
      have := lvl_lt hcb
      simp only at this ⊢
      omega

theorem connected_sel (v : Fin network.size) : Connected roots edges v .sel :=
  conn_sel 4 v (by cases clsOf v <;> simp [lvl])

end FatTree.Irregular.K20.Proof
