import experiments.fattree.runs.trial.Model

/-!
# The converges-before graph

Two converged predicates per router (`I = Bool`):

* `false`: what the router's own main RIB must hold for the next update to go right: the
  addresses of its neighbors resolve (and, at `edge0_0`, its connected route to the destination
  is there, to be redistributed into BGP);
* `true`: the router selects a route for the destination along a shortest path (`Sel`), and its
  main RIB uses it.

CB-roots: `false` at every router (its base routes are always in its main RIB), `true` at
`edge0_0` (it originates the destination). CB-edges: `true` over every link `w → v` along a
shortest path (`dist v = dist w + 1`), with `v`'s own predicate `false`.
-/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory Std.WP
open IndexedCBGraph

/-- The invariant. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP blk (Intf v) x

/-- The addresses of the router's neighbors resolve in its main RIB. -/
def Resolves (v : Fin network.size) (x : RouterState) : Prop :=
  ∀ l ∈ network.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true

/-- The main RIB has a routing route for the destination. -/
def HasConn (x : RouterState) : Prop :=
  ∃ y ∈ x.main, y.network = FatTree.dst ∧ y.nonRouting = false

/-- The router selects a route for the destination along a shortest path. -/
def QB (v : Fin network.size) (x : RouterState) : Prop :=
  if v.val = 12 then ∃ b ∈ x.bgpBest, b.network = FatTree.dst ∧ OwnBgp b
  else (∃ b ∈ x.bgpBest, b.network = FatTree.dst ∧ (Rib.ofRoutes x.main).isActive b = true) ∧
    (∀ r ∈ x.bgpBest, r.network = FatTree.dst → Sel v r) ∧
    (∀ r ∈ x.main, r.network = FatTree.dst → Sel v r)

/-- The converged predicates. -/
def Q (v : Fin network.size) : Bool → RouterState → Prop
  | false, x => if v.val = 12 then HasConn x else Resolves v x
  | true, x => QB v x

def roots : List (Root network.size Bool) :=
  (List.finRange network.size).map (fun v => { router := v, concl := false }) ++
  (if h : 12 < network.size then [{ router := ⟨12, h⟩, own := [false], concl := true }] else [])

def edgesOf (v : Fin network.size) : List (Edge network.size Bool) :=
  if v.val = 12 then [] else
  network.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size ∧ dist v = dist l.sender + 1 then
      some { src := ⟨l.sender, h.1⟩, prem := true, dst := v, own := [false], concl := true }
    else none

def edges : List (Edge network.size Bool) := (List.finRange network.size).flatMap edgesOf

/-- Every router's predicate `true` is connected to the roots. -/
theorem connected_all :
    (List.finRange network.size).all (fun v => connected roots edges v true) = true := by
  native_decide

theorem mem_roots {r : Root network.size Bool} (hr : r ∈ roots) :
    (r.own = [] ∧ r.concl = false) ∨ (r.router.val = 12 ∧ r.own = [false] ∧ r.concl = true) := by
  simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hr
  rcases hr with ⟨v, rfl⟩ | hr
  · exact Or.inl ⟨rfl, rfl⟩
  · split at hr
    · simp only [List.mem_singleton] at hr; subst hr; exact Or.inr ⟨rfl, rfl, rfl⟩
    · cases hr

theorem mem_edges {e : Edge network.size Bool} (he : e ∈ edges) :
    e.dst.val ≠ 12 ∧ e.prem = true ∧ e.own = [false] ∧ e.concl = true ∧
      ∃ l ∈ network.routers[e.dst].bgpLinks, l.sender = e.src.val ∧
        dist e.dst = dist e.src + 1 := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and] at he
  obtain ⟨v, he⟩ := he
  unfold edgesOf at he
  split at he
  · cases he
  · rename_i hv
    obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp he
    split at he
    · rename_i h
      simp only [Option.some.injEq] at he
      subst he
      exact ⟨hv, rfl, rfl, rfl, l, Array.mem_toList_iff.mp hl, rfl, h.2⟩
    · cases he

theorem mainRib_nonRouting {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_dedup hy)).1
  simpa using (Array.mem_filter.mp this).2

/-- An update of router `v` in a quiet network: its state after the update, its BGP step and
main RIB. -/
theorem update_shape (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Quiet network v x) :
    ∃ st p, network.system.update v Y x = st ∧ network.routers[v].bgp = some p ∧
      (Bgp.ribSettings p).multipath = false ∧
      network.routers[v].bgpStep network.routers (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) #[] = .ok (st.bgp, st.bgpBest) ∧
      st.main = mainRib (network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  have hx' : x = #[] := hx
  subst hx'
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok v Y #[] (by simp)
  obtain ⟨p, hp, hm, hbgp, hmain⟩ := step_shape v hst
  rw [states_eq] at hbgp
  exact ⟨st, p, heq, hp, hm, hbgp, hmain⟩

/-- The best paths of an update are among its candidates. -/
theorem best_cands {v : Fin network.size} {Y : Fin network.size → RouterState} {st : RouterState}
    {p : BgpProcess} (hp : network.routers[v].bgp = some p)
    (hbgp : network.routers[v].bgpStep network.routers (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) #[] = .ok (st.bgp, st.bgpBest)) :
    ∃ cands, network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) #[] = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨cands, hc, by rw [← hsel]⟩

/-- **CB-root `false`**: a router's base routes are in its main RIB after every update. -/
theorem root_false (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Quiet network v x) : Q v false (network.system.update v Y x) := by
  obtain ⟨st, p, heq, hp, _, hbgp, hmain⟩ := update_shape v Y x hx
  rw [heq]
  have hbase := of_allRouters chk_base v
  simp only [Bool.and_eq_true, Array.all_eq_true', beq_iff_eq] at hbase
  show if v.val = 12 then HasConn st else Resolves v st
  split
  · rename_i h12
    have hv : v = ⟨12, fin12⟩ := Fin.ext h12
    subst hv
    have h12 := chk_base12
    rw [← getElem_12] at h12
    obtain ⟨c, hc, hcb⟩ := Array.any_eq_true'.mp h12
    have hnr := (hbase.1 c hc).1.1.2
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := network.routers[(⟨12, fin12⟩ : Fin _)].base ++
      st.bgpBest.filter (!·.nonRouting)) ⟨c, Array.mem_append_left _ hc,
        by simpa [blk] using hcb, hnr⟩
    rw [← hmain] at hy
    exact ⟨y, hy, hyn, mainRib_nonRouting (hmain ▸ hy)⟩
  · rename_i h12
    intro l hl
    have hnh := of_allRouters chk_nexthop v
    simp only [Array.all_eq_true', Array.any_eq_true', beq_iff_eq] at hnh
    obtain ⟨c, hc, hcn⟩ := hnh l hl
    have hcb := hbase.1 c hc
    have hc' : c ∈ (network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)).filter
        (!·.nonRouting) := Array.mem_filter.mpr ⟨Array.mem_append_left _ hc, by simp [hcb.1.1.2]⟩
    obtain ⟨y, hy, hyn, hpref⟩ := bestBy_least (key := Rib.mainPreference) hc'
    have hy' : y ∈ mainRib (network.routers[v].base ++ st.bgpBest.filter (!·.nonRouting)) := hy
    have hadm : y.admin = 0 := by
      simp only [Rib.mainPreference, Rib.morePreferred, hcb.1.2, hcb.2, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, Nat.not_lt, Bool.and_eq_false_imp, beq_iff_eq] at hpref
      omega
    have hyf : y.nonForwarding = false := by
      rcases Array.mem_append.mp (mem_mainRib hy') with hyb | hyb
      · exact (hbase.1 y hyb).1.1.1
      · exfalso
        obtain ⟨hyb, hynr⟩ := Array.mem_filter.mp hyb
        obtain ⟨cands, hcands, hsel⟩ := best_cands hp hbgp
        rw [hsel] at hyb
        have hyc := mem_selectBgp (Or.inr hyb)
        have hemp := of_allRouters chk_empty v
        have hbgpc := of_allRouters chk_bgp v
        have hlinks := of_allRouters chk_links v
        simp only [Bool.and_eq_true, Array.isEmpty_iff] at hemp
        rw [hp] at hbgpc
        simp only [Bool.and_eq_true, Array.isEmpty_iff] at hbgpc
        simp only [Bool.and_eq_true, Array.all_eq_true', decide_eq_true_eq] at hlinks
        have := bgpCandidates_admin hcands hemp.2 hemp.1.1.1.2 hbgpc.1 (m := 1)
          (by rw [hemp.1.1.2]; simp) (fun l hl => (hlinks l hl).2) y hyc (by simpa using hynr)
        omega
    rw [hmain]
    exact resolvable_mainRib hy' hyf (len := 31) (by decide) (by rw [hyn]; simpa using hcn)

end FatTree.Plain.K4.Sol
