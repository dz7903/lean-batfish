import experiments.fattree.runs.trial.K12
import experiments.fattree.spec.Properties.ReachDespiteFailures

/-!
# The CB-graph of the fat tree with 12 pods under `plain`

Predicates (`Pred`): `conn` (the main RIB resolves the router's BGP neighbors), `dstMain`
(`edge0_0`'s main RIB holds its connected route for the destination) and `route` (the router
selects a route for the destination, with an AS path of at most its hop distance to
`edge0_0`). CB-roots: `conn` everywhere, `dstMain` and `route` (own: `dstMain`) at `edge0_0`.
CB-edges: `route` over every BGP session from a router at distance `d` to one at `d + 1`
(own: `conn`).
-/

set_option linter.unusedSimpArgs false

namespace FatTree.Sol.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
open FatTree.Plain.K12 FatTree.Sol

inductive Pred
  | conn
  | dstMain
  | route
  deriving DecidableEq, Repr, Hashable

abbrev n : Nat := network.size

theorem facts : Facts network oIdx D (asDOf asTable) :=
  facts_of_check _ _ _ _ (by native_decide)

theorem oIdx_lt : oIdx < n := by native_decide

def oFin : Fin n := ⟨oIdx, oIdx_lt⟩

def rtOf (N : Network) (v : Fin N.size) : Router := N.routers[v]

/-- The router at `v`. -/
def rt (v : Fin n) : Router := rtOf network v

/-- The invariant. -/
def Inv (v : Fin n) (s : RouterState) : Prop := InvN network D (asDOf asTable) v.val s

/-- The converged predicates. -/
def Q (v : Fin n) : Pred → RouterState → Prop
  | .conn => QConn (rt v)
  | .dstMain => QDstMain (rt v)
  | .route => QRoute (D v.val)

def roots : List (Root n Pred) :=
  (List.finRange n).map (fun v => { router := v, concl := .conn }) ++
    [{ router := oFin, concl := .dstMain }, { router := oFin, own := [.dstMain], concl := .route }]

/-- The edge over session `l` into router `v`, if it goes one hop away from `edge0_0`. -/
def edgeOf (v : Fin n) (l : BgpLink) : Option (Edge n Pred) :=
  if h : l.sender < n ∧ D v.val = D l.sender + 1 ∧ v.val ≠ oIdx then
    some { src := ⟨l.sender, h.1⟩, prem := .route, dst := v, own := [.conn], concl := .route }
  else none

def edges : List (Edge n Pred) :=
  (List.finRange n).flatMap fun v => (rt v).bgpLinks.toList.filterMap (edgeOf v)

theorem mem_edges {e : Edge n Pred} (he : e ∈ edges) :
    ∃ v : Fin n, ∃ l ∈ (rt v).bgpLinks, ∃ h : l.sender < n,
      D v.val = D l.sender + 1 ∧ v.val ≠ oIdx ∧
      e = { src := ⟨l.sender, h⟩, prem := .route, dst := v, own := [.conn], concl := .route } := by
  simp only [edges, List.mem_flatMap, List.mem_filterMap, Array.mem_toList_iff] at he
  obtain ⟨v, _, l, hl, he⟩ := he
  unfold edgeOf at he
  split at he
  · rename_i h
    cases he
    exact ⟨v, l, hl, h.1, h.2.1, h.2.2, rfl⟩
  · cases he

theorem getElem?_fin (v : Fin n) : network.routers[v.val]? = some (rt v) := by
  simp [rt, rtOf]

theorem states_inv {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) :
    ∀ k, InvN network D (asDOf asTable) k (network.states Y k) := by
  intro k
  unfold Network.states
  split
  · rename_i h; exact hY ⟨k, h⟩
  · exact invN_empty k

theorem states_fin (Y : Fin n → RouterState) (v : Fin n) : network.states Y v.val = Y v := by
  simp [Network.states]

theorem update_step (v : Fin n) (Y : Fin n → RouterState) (x : Input) (hx : Quiet network v x) :
    ∃ st, (rt v).step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y x = st := by
  have hx' : x = #[] := hx
  subst hx'
  exact update_ok network facts.step v Y #[] (by simp)

/-- **The CB-graph.** -/
def graph : SystemCBGraph network.system (Quiet network) Pred ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨v, l, hl, h, _, _, rfl⟩ := mem_edges he
    intro heq
    have hne := ((facts.routers v.val _ (getElem?_fin v)).links l hl).ne
    exact hne (congrArg Fin.val heq)
  inv_empty v := invN_empty v.val
  inv_update v Y x hx hY := by
    obtain ⟨st, hst, heq⟩ := update_step v Y x hx
    show Inv v (network.system.update v Y x)
    rw [heq]
    exact step_inv facts (getElem?_fin v) (states_inv hY) hst
  root_update r hr Y x hx hY hown := by
    obtain ⟨st, hst, heq⟩ := update_step r.router Y x hx
    show Q r.router r.concl (network.system.update r.router Y x)
    rw [heq]
    simp only [roots, List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff,
      or_false] at hr
    rcases hr with ⟨v, _, rfl⟩ | rfl | rfl
    · exact conn_root facts (getElem?_fin v) (states_inv hY) hst
    · exact dstMain_root facts (getElem?_fin oFin) (states_inv hY) hst
    · have h := hown .dstMain (by simp)
      have h' : QDstMain (rt oFin) (network.states Y oIdx) := by
        have := states_fin Y oFin
        simp only [oFin] at this
        rw [this]; exact h
      exact route_root facts (getElem?_fin oFin) (states_inv hY) h' hst
  edge_update e he Y x hx hY hprem hown := by
    obtain ⟨v, l, hl, hlt, hD, hvo, rfl⟩ := mem_edges he
    obtain ⟨st, hst, heq⟩ := update_step v Y x hx
    show QRoute (D v.val) (network.system.update v Y x)
    rw [heq]
    have hsrc : QRoute (D l.sender) (network.states Y l.sender) := by
      have := states_fin Y ⟨l.sender, hlt⟩
      simp only at this
      rw [this]; exact hprem
    have hconn : QConn (rt v) (network.states Y v.val) := by
      have := states_fin Y v
      rw [this]; exact hown .conn (by simp)
    exact route_edge facts (getElem?_fin v) hvo hl hD (states_inv hY) hsrc hconn hst

end FatTree.Sol.K12
