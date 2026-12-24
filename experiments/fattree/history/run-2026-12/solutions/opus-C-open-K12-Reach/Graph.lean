import experiments.fattree.runs.trial.Lemmas
import LeanBatfishLib.CBGraph.System

/-!
# The converges-before graph

Predicates (`Pred`), stated on the routers' tables:

* `conn`: the router's main RIB resolves the address of every BGP neighbor;
* `orig`: the main RIB has a routing route for `dst` (at `edge0_0`: its connected route);
* `sel`: the router selects a BGP route for `dst` that it sends to its neighbors: active in its
  main RIB, or originated by itself.

Roots: `conn` at every router; `orig`, then `sel` from `orig`, at `edge0_0`. Edges: `sel` at the
sender and `conn` at the receiver give `sel` at the receiver, over the links that carry `dst`:
`edge0_0` to the aggregation routers of pod 0, those to the cores and to the other edge routers
of pod 0, the cores to the aggregation routers of the other pods, those to their edge routers.
-/

namespace FatTree.Open.K12.Trial

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Open.K12.network

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory
  LeanBatfish.Theory.IndexedCBGraph Std.WP

inductive Pred
  | conn | orig | sel
  deriving DecidableEq, Repr

/-- The converged predicates. -/
def Qf (v : Fin network.size) : Pred → RouterState → Prop
  | .conn, x => ∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true
  | .orig, x => ∃ y ∈ x.main, y.network = dst ∧ y.nonRouting = false
  | .sel, x => ∃ b ∈ x.bgpBest, b.network = dst ∧ b.bgp.isSome = true ∧
      ((Rib.ofRoutes x.main).isActive b = true ∨
        (b.bgp.map (·.receivedFrom) = some .self ∧
          network.routers[v].config.exportBgpFromBgpRib = true))

/-- `edge0_0`. -/
def e00F : Fin network.size := ⟨108, e00Facts.lt⟩

def roots : List (Root network.size Pred) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
    [{ router := e00F, concl := .orig }, { router := e00F, own := [.orig], concl := .sel }]

def edges : List (Edge network.size Pred) :=
  (List.finRange network.size).flatMap fun v =>
    (network.routers[v]).bgpLinks.toList.filterMap fun l =>
      if h : l.sender < network.size ∧ deliverRoles (roleOf l.sender) (roleOf v) = true then
        some { src := ⟨l.sender, h.1⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
      else none

theorem mem_edges {e : Edge network.size Pred} (he : e ∈ edges) :
    ∃ (v : Fin network.size) (l : BgpLink), l ∈ network.routers[v].bgpLinks ∧
      ∃ h : l.sender < network.size,
      deliverRoles (roleOf l.sender) (roleOf v) = true ∧
      e = { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel } := by
  obtain ⟨v, _, he⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp he
  split at he
  · rename_i h
    cases he
    exact ⟨v, l, Array.mem_toList_iff.mp hl, h.1, h.2, rfl⟩
  · cases he

theorem deliver_not_e00 {s d : Role} (h : deliverRoles s d = true) : d ≠ .e00 := by
  intro hd; subst hd; cases s <;> simp [deliverRoles] at h

/-! ## Updates -/

/-- The update of router `v`, as its step. -/
theorem update_step (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Open network v x) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network stepCheck_ok v Y x (open_nh hx)

theorem conn_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Open network v x) (hY : ∀ w, Inv w (Y w)) : Qf v .conn (network.system.update v Y x) := by
  have hinv := inv_update v Y x hx hY
  obtain ⟨st, hst, heq⟩ := update_step v Y x hx
  rw [heq] at hinv ⊢
  obtain ⟨p, hp, hbgp, hmain⟩ := step_shape v hst
  intro l hl
  obtain ⟨_, _, _, _, c, hc, hcn, hcr⟩ := (facts v).links l hl
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty
    (rs := network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting))
    ⟨c, Array.mem_append_left _ hc, hcn, hcr⟩
  have hfwd := (AllFwd.tables hinv.2).1 y (by rw [hmain]; exact hy)
  rw [hmain]
  exact resolvable_mainRib hy hfwd (by decide) hyn

theorem orig_update (v : Fin network.size) (he : v = e00F) (Y : Fin network.size → RouterState)
    (x : Input) (hx : Open network v x) : Qf v .orig (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step v Y x hx
  rw [heq]
  obtain ⟨p, hp, hbgp, hmain⟩ := step_shape v hst
  obtain ⟨c, hc, hcn, hcr⟩ := e00Facts.base
  have hc' : c ∈ network.routers[v].base := by
    subst he; rw [← getElem_fin]; exact hc
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty
    (rs := network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting))
    ⟨c, Array.mem_append_left _ hc', hcn, hcr⟩
  have hnr := (Array.mem_filter.mp (mem_bestBy hy)).2
  refine ⟨y, by rw [hmain]; exact hy, hyn, by simpa using hnr⟩

/-- Every candidate for `dst` fits the router's interface and is a BGP route. -/
theorem cands_fit (v : Fin network.size) {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv w (Y w)) {p : BgpProcess} (hp : network.routers[v].bgp = some p)
    {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : network.routers[v].bgpCandidates network.routers p (network.states Y)
      (network.states Y v) oldMain input = .ok cands) :
    ∀ c ∈ cands, c.network = dst → PI v c ∧ c.bgp.isSome = true := by
  have := bgpCandidates_fits (block := block) (Q := fun z => PI v z ∧ z.bgp.isSome = true)
    (Pold := PI v) (Pk := PI) (M := fun _ _ => True) h (facts v).announcements
    (by obtain ⟨q, hq, hagg, _⟩ := (facts v).bgp; rw [hq] at hp; cases hp; exact hagg)
    (orig_strong v p hp)
    (fun ip s hs x _ hin y hy => absurd hy
      (import_none_of_rejects ((facts v).ext _ hs) (inBlock_iff.mp hin)))
    (fun l hl _ _ => ((facts v).links l hl).2.2.1)
    (fun l hl _ _ => ((facts v).links l hl).2.2.2.1)
    (send_strong v)
    (Every.ofKeepsP (states_inv hY v).1).1
    (fun _ _ _ => trivial)
    (fun l _ => (Every.ofKeepsP (states_inv hY l.sender).1).1)
    (fun l _ => (Every.ofKeepsP (states_inv hY l.sender).1).2.2.1)
  intro c hc hn
  exact this c hc (inBlock_iff.mpr hn)

/-- A router other than `edge0_0` that selects a route for `dst` sends one. -/
theorem sel_of_best (v : Fin network.size) (hv : roleOf v ≠ .e00) {st : RouterState}
    (hinv : Inv v st)
    (hmain : st.main = mainRib (network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)))
    {b : Route} (hb : b ∈ st.bgpBest) (hbn : b.network = dst) : Qf v .sel st := by
  have hbi : PI v b := (Every.ofKeepsP hinv.1).2.2.1 b hb (inBlock_iff.mpr hbn)
  have hbb := iface_bgp hv hbi
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty
    (rs := network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbb.2.2]⟩), hbn, hbb.2.2⟩
  have hyrs := mem_mainRib hy
  rcases Array.mem_append.mp hyrs with hyb | hyb
  · exact absurd ((facts v).base y hyb (by simp [block, hyn])).1 hv
  · have hyb := (Array.mem_filter.mp hyb).1
    have hyi : PI v y := (Every.ofKeepsP hinv.1).2.2.1 y hyb (inBlock_iff.mpr (hyn))
    refine ⟨y, hyb, hyn, (iface_bgp hv hyi).1, Or.inl ?_⟩
    rw [hmain]
    exact isActive_mainRib hy

end FatTree.Open.K12.Trial
