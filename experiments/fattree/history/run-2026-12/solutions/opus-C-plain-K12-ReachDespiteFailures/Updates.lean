import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.RouterFacts
import experiments.fattree.runs.trial.MainRib
-- import experiments.fattree.runs.trial.Vcs

/-!
# The conditions of the CB-graph on one router's update
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Smt

set_option maxRecDepth 100000

/-- The destination as a block. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

/-- The interfaces, by router index. -/
abbrev P (i : Nat) : Route → Prop := Iface (dist i)

/-- Nothing comes from outside. -/
abbrev M (_ : Nat) (_ : Ip) (_ : Route) : Prop := False

/-- The invariant of router `v`: its routes for the destination are in its interface. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP blk (P v.val) x

/-- `conn`: the main RIB resolves the neighbors' addresses, and holds the router's connected
routes for the destination. -/
def Conn (v : Fin network.size) (x : RouterState) : Prop :=
  (∀ l ∈ (network.routers[v.val]!).bgpLinks,
    Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  (∀ b ∈ (network.routers[v.val]!).base, b.nonRouting = false → b.admin = 0 → b.metric = 0 →
    b ∈ x.main)

/-- `lvl d`: the routes for the destination in the main RIB and the best paths have at most `d`
ASes, and there is a best path for the destination. -/
def Lvl (d : Nat) (x : RouterState) : Prop :=
  (∀ y ∈ x.main ++ x.bgpBest, y.network = FatTree.dst → y.asPath.length ≤ d) ∧
  ∃ y ∈ x.bgpBest, y.network = FatTree.dst ∧ y.bgp.isSome = true

def Qp (v : Fin network.size) : Pred → RouterState → Prop
  | .conn => Conn v
  | .lvl d => Lvl d

/-! ## Updates succeed -/

theorem stepCheck_ok : network.stepCheck = true := by
  have h := allFacts_ok
  unfold allFacts at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

theorem step_ok' (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x) :
    ∃ st, (network.routers[v.val]!).step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st := by
  obtain ⟨st, h1, h2⟩ := update_ok network stepCheck_ok v Y x (by
    intro a ha; rw [hx] at ha; simp at ha)
  rw [getElem_fin] at h1
  exact ⟨st, h1, h2⟩

theorem states_eq (Y : Fin network.size → RouterState) (k : Nat) (hk : k < network.size) :
    network.states Y k = Y ⟨k, hk⟩ := by
  unfold Network.states; rw [dif_pos hk]

theorem keeps_states (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w)) (k : Nat)
    (hk : k < network.size) : KeepsBlockP blk (P k) (network.states Y k) := by
  rw [states_eq Y k hk]; exact hY ⟨k, hk⟩

/-- The routes of an updated main RIB: base routes and best paths. -/
theorem main_parts (v : Fin network.size) {X : Nat → RouterState} {x : Input} {st : RouterState}
    (hst : (network.routers[v.val]!).step network.routers X x = .ok st) :
    ∀ y ∈ st.main, y ∈ (network.routers[v.val]!).base ∨ y ∈ st.bgpBest := by
  have hf := rf v
  obtain ⟨ospfRes, isisRes, stat, gens, ho, hi, -, hs, hg, -, -, hmain⟩ := step_parts hst
  have ho' : ospfRes.2.2.2.2 = #[] := by
    unfold Router.ospfStep at ho; rw [hf.ospf] at ho
    simp only [pure, Except.pure, Except.ok.injEq] at ho; rw [← ho]
  have hi' : isisRes.2.2 = #[] := by
    unfold Router.isisStep at hi; rw [hf.isis] at hi
    simp only [pure, Except.pure, Except.ok.injEq] at hi; rw [← hi]
  have hs' : stat = #[] := by
    unfold Router.activeStatics at hs; rw [hf.statics] at hs
    simp only [Array.toList_empty, Router.collect, pure, Except.pure, Except.ok.injEq] at hs
    rw [← hs]
  have hg' : gens = #[] := by
    unfold Router.generated at hg; rw [hf.generated] at hg
    simp only [Array.isEmpty_empty, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hg
    rw [← hg]
  obtain ⟨p, hp, hmp, -, -⟩ := hf.bgp
  intro y hy
  rw [hmain, ho', hi', hs', hg', hp] at hy
  have hy := mem_mainRib hy
  simp only [Array.append_empty, Array.mem_append, Array.mem_filter] at hy
  rcases hy with hy | ⟨hy, -⟩
  · exact Or.inl hy
  · right
    unfold exposed at hy
    simp only [hmp, Bool.not_false, ↓reduceIte] at hy
    exact hy


/-- A router sends, over a session without add-path that advertises inactive routes, the export
of each of its best paths. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

open Std.WP in
/-- What a triple says of a result. -/
theorem holds_of_triple {α : Type} {x : EvalM α} {Q : α → Prop} {E : String → Prop}
    (ht : Triple x True Q E) {a : α} (h : x = .ok a) : Q a := by
  have := (Triple.iff.mp ht) trivial
  subst h
  exact this


theorem isBgp_of_ifaceB {d : Nat} {r : Route} (h : IfaceB d r) : r.isBgpRoute = true := by
  obtain ⟨a, ha, -, -, hg, -⟩ := h
  simp [Route.isBgpRoute, ha, hg]

end FatTree.Plain.K12.Sol
