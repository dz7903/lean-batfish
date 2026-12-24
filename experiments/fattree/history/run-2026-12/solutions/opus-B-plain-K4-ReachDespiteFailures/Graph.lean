import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph of the 4-pod fat tree under `plain`, for the destination `dst`

* Invariant of router `v`: it keeps the block of `dst` in `U v` (`KeepsBlock`).
* `Q v conn`: the next hops of `v`'s sessions resolve in its main RIB, and at `edge0_0` its
  connected route for `dst` is in its main RIB. A CB-root at every router: base routes always
  win in the main RIB.
* `Q v route`: `v` selects a route for `dst` that it advertises, all its best paths for `dst`
  are good (`G v`) and so are the routes of its main RIB for `dst` (`Gm v`). A CB-root at
  `edge0_0`, which originates `dst`, and a CB-edge over every link to a router one hop farther
  from `edge0_0`.
-/

namespace FatTree.Plain.K4.CB

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
  LeanBatfish.Reasoning

inductive Idx
  | conn
  | route
  deriving DecidableEq, Hashable, Repr

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

/-- The invariant. -/
def Inv (v : Fin network.size) (X : RouterState) : Prop := KeepsBlock blk (U v) X

/-- Router `k` in state `X` advertises its best path `r`. -/
def Advertised (k : Router) (X : RouterState) (r : Route) : Prop :=
  (Rib.ofRoutes X.main).isActive r = true ∨
    (k.config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self)

/-- The converged predicates. -/
def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn, X =>
    (∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
    (v.val = origin → connRoute ∈ X.main)
  | .route, X =>
    (∃ r ∈ X.bgpBest, r.network = FatTree.dst ∧ Advertised network.routers[v] X r) ∧
    Every (Fits blk (G v)) X.bgpBest ∧ Every (Fits blk (Gm v)) X.main

def originFin : Fin network.size := ⟨origin, by rw [size_eq]; decide⟩

def rootsL : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := .conn }) ++
    [{ router := originFin, own := [.conn], concl := .route }]

def edgesOf (v : Fin network.size) : List (Edge network.size Idx) :=
  network.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size ∧ dist l.sender + 1 = dist v.val then
      some { src := ⟨l.sender, h.1⟩, prem := .route, dst := v, own := [.conn], concl := .route }
    else none

def edgesL : List (Edge network.size Idx) := (List.finRange network.size).flatMap edgesOf

theorem mem_edgesL {e : Edge network.size Idx} (he : e ∈ edgesL) :
    ∃ l ∈ network.routers[e.dst].bgpLinks, l.sender = e.src.val ∧
      dist e.src.val + 1 = dist e.dst.val ∧ e.prem = .route ∧ e.own = [.conn] ∧
      e.concl = .route := by
  obtain ⟨v, -, he⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp he
  split at he
  · rename_i h
    cases he
    exact ⟨l, Array.mem_toList_iff.mp hl, rfl, h.2, rfl, rfl, rfl⟩
  · cases he

/-! ## Reading states -/

theorem states_fin (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

theorem states_lt (Y : Fin network.size → RouterState) {k : Nat} (hk : k < network.size) :
    network.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

theorem inv_states {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

theorem blk_iff {p : Prefix} : blk p = true ↔ p = FatTree.dst := by
  simp [blk]

/-! ## One update -/

/-- An update of router `v`, with no input, is its step. -/
theorem update_step (v : Fin network.size) (Y : Fin network.size → RouterState) {x : Input}
    (hx : FatTree.Quiet network v x) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network stepCheck_ok v Y x (by simp [FatTree.Quiet] at hx; simp [hx])

theorem step_inv {v : Fin network.size} {Y : Fin network.size → RouterState} {x : Input}
    (hx : FatTree.Quiet network v x) (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st) :
    Inv v st := by
  obtain ⟨hidx, -, -, -, -, -, -, -, hc⟩ := shape v
  have := step_block hst hc (inv_states hY _)
    (by simp [FatTree.Quiet] at hx; simp [hx]) (fun l _ => inv_states hY _) (fun l _ => inv_states hY _)
    (fun l _ => inv_states hY _)
  rw [hidx] at this
  exact this

theorem inv_update' (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x) (hY : ∀ w, Inv w (Y w)) :
    Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, hu⟩ := update_step v Y hx
  rw [hu]
  exact step_inv hx hY hst

end FatTree.Plain.K4.CB
