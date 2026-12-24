import experiments.fattree.runs.trial.LiveLemmas
import experiments.fattree.spec.Properties.ValleyFree
import LeanBatfishLib.CBGraph.System

/-!
# The converges-before graph

Three converged predicates per router (`Idx`):

* `conn`: its main RIB resolves the addresses of its BGP neighbors (its connected subnets);
* `orig`: its main RIB has a connected route for the destination (only used at `edge0_0`);
* `best`: it selects a BGP route for the destination, of its interface, that it sends on: one
  active in its main RIB, or, at `edge0_0`, the one it originates.

Roots: `conn` at every router, `orig` at `edge0_0`, and `best` at `edge0_0` from its own `orig`.
Edges: `best` over the sessions of `tree` (`edge0_0` → `aggr0_x` → cores and `edge0_1` → the
other pods' aggregation routers → their edge routers), each also using the receiver's own `conn`.
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory
  LeanBatfish.Theory.IndexedCBGraph Std.WP

inductive Idx | conn | orig | best
  deriving DecidableEq, Repr

/-- The converged predicates. -/
def Q (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, x => ∀ l ∈ N.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true
  | .orig, x => ∃ y ∈ x.main, y.network = FatTree.dst ∧ y.bgp = none ∧ y.generated = false ∧
      y.protocol = .connected
  | .best, x => ∃ b ∈ x.bgpBest, b.network = FatTree.dst ∧ IfaceB v.val b ∧
      (v.val = 12 ∨ (Rib.ofRoutes x.main).isActive b = true)

theorem snd_eq {a b : Array Route} {c : Array Route × Array Route} (h : (a, b) = c) : b = c.2 := by
  rw [← h]

theorem bgp_some (v : Fin N.size) : ∃ p, N.routers[v].bgp = some p ∧
    p.aggregates.all (outsideB blk ·.network) = true ∧ (Bgp.ribSettings p).multipath = false := by
  have h := f_bgp v
  cases hp : N.routers[v].bgp with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at h
    exact ⟨p, rfl, h⟩

/-! ## The candidates and best paths of an update are in the interface -/

theorem cands_ifaceB (v : Fin N.size) (Y : Fin N.size → RouterState) (hY : ∀ w, Inv w (Y w))
    {p : BgpProcess} (hp : N.routers[v].bgp = some p) {oldMain : Rib} {x : Input}
    (hx : FatTree.Quiet N v x) {cands : Array Route}
    (hc : N.routers[v].bgpCandidates N.routers p (N.states Y) (N.states Y N.routers[v].index)
      oldMain x = .ok cands) :
    Every (FitsP blk (IfaceB N.routers[v].index)) cands :=
  bgpCandidates_fits (Pold := Iface N.routers[v].index) (Pk := Iface) (M := fun _ _ => False) hc
    (f_announcements v)
    (by obtain ⟨p', hp', ha, _⟩ := bgp_some v; rw [hp] at hp'; cases hp'; exact ha)
    (fun name mech hnm pol hpol y hy hin => origin_fitsB v p hp name mech hnm pol hpol y hy hin)
    (by intro ip s h; rw [f_external v] at h; simp at h)
    (fun l hl _ _ => (link_facts hl).2.1)
    (fun l hl _ _ => (link_facts hl).2.2.2)
    (fun l hl k hk y hy hin => send_fitsB v hl hk y hy hin)
    (Every.ofKeepsP (keeps_states Y hY _)).1
    (by intro a ha; rw [show x = #[] from hx] at ha; simp at ha)
    (fun _ _ => (Every.ofKeepsP (keeps_states Y hY _)).1)
    (fun _ _ => (Every.ofKeepsP (keeps_states Y hY _)).2.2.1)

theorem best_ifaceB (v : Fin N.size) (Y : Fin N.size → RouterState) (hY : ∀ w, Inv w (Y w))
    (x : Input) (hx : FatTree.Quiet N v x) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) x = .ok st) :
    ∀ b ∈ st.bgpBest, b.network = FatTree.dst → IfaceB v.val b := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨p, hp, _⟩ := bgp_some v
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  intro b hb hn
  have hb' : b ∈ cands := mem_selectBgp (Or.inr (by rw [← snd_eq hres]; exact hb))
  have := cands_ifaceB v Y hY hp hx hc b hb' (inBlock_iff.mpr hn)
  rwa [index_eq] at this

/-! ## Roots -/

theorem root_conn (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Quiet N v x) : Q v .conn (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N step_check v Y x (quiet_ok v x hx)
  rw [heq]
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro l hl
  have h := Array.all_eq_true'.mp (connFacts_ok v) l hl
  obtain ⟨c, hc, hcn⟩ := Array.any_eq_true'.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hcn
  obtain ⟨⟨⟨⟨hnet, h0⟩, h1⟩, hnr⟩, hnf⟩ := hcn
  rw [hmain]
  refine resolvable_mainRib (mem_mainRib_zero ?_ hnr h0 h1) hnf (by decide) hnet
  exact Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hc))))

theorem root_orig (v : Fin N.size) (hv : v.val = 12) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Quiet N v x) : Q v .orig (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N step_check v Y x (quiet_ok v x hx)
  rw [heq]
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have h := origFact_ok v hv
  obtain ⟨c, hc, hcn⟩ := Array.any_eq_true'.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
    Option.isNone_iff_eq_none] at hcn
  obtain ⟨⟨⟨⟨⟨⟨hnet, h0⟩, h1⟩, hnr⟩, hbn⟩, hg⟩, hpr⟩ := hcn
  refine ⟨c, ?_, hnet, hbn, hg, hpr⟩
  rw [hmain]
  exact mem_mainRib_zero (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hc))))) hnr h0 h1

theorem root_best (v : Fin N.size) (hv : v.val = 12) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Quiet N v x) (hY : ∀ w, Inv w (Y w)) (ho : Q v .orig (Y v)) :
    Q v .best (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N step_check v Y x (quiet_ok v x hx)
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨p, hp, _⟩ := bgp_some v
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨y, hy, hyn, hyb, hyg, hyp⟩ := ho
  obtain ⟨hrp, _⟩ := bgp12 hv hp
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp (pol12_ok v hv)
  have hpol' := hpol
  rw [cfg_eq v, hv] at hpol'
  have ht := redist_live p pol hpol' y hyn hyb hyg hyp
  rw [← hv, ← cfg_eq v] at ht
  obtain ⟨o, ho, z, rfl, -⟩ := of_triple_ok ht
  have hy' : y ∈ (N.states Y N.routers[v].index).main := by
    rw [index_eq, states_eq]; exact hy
  obtain ⟨w, hw, hwn⟩ := cands_orig hc (by rw [hrp]; exact hpol) hy' ho
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hw
  have hb' : b ∈ st.bgpBest := by rw [snd_eq hres]; exact hb
  have hbd : b.network = FatTree.dst := by rw [hbn, hwn, Reasoning.redistribute_network ho, hyn]
  exact ⟨b, hb', hbd, best_ifaceB v Y hY x hx hst b hb' hbd, Or.inl hv⟩

/-! ## Edges -/

theorem edge_best (u v : Fin N.size) (huv : (u.val, v.val) ∈ tree) (Y : Fin N.size → RouterState)
    (x : Input) (hx : FatTree.Quiet N v x) (hY : ∀ w, Inv w (Y w)) (hu : Q u .best (Y u))
    (hv : Q v .conn (Y v)) : Q v .best (N.system.update v Y x) := by
  have hv12 : v.val ≠ 12 := tree_not12 _ huv
  obtain ⟨st, hst, heq⟩ := update_ok N step_check v Y x (quiet_ok v x hx)
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨p, hp, _, hmp⟩ := bgp_some v
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  -- The session from `u`.
  obtain ⟨l, hl, hls⟩ := Array.any_eq_true'.mp (tree_links v u huv)
  simp only [beq_iff_eq] at hls
  have hk : N.routers[l.sender]? = some N.routers[u] := by
    rw [hls]; exact Array.getElem?_eq_getElem u.isLt
  -- What `u` selects, and what the session delivers of it.
  obtain ⟨b, hb, hbn, hbI, hkeep⟩ := hu
  have hlive := liveOk _ (mem_liveLinks (Array.getElem_mem _) hl
    (by rw [hls]; exact (index_eq v).symm ▸ huv)) b (by intro q hq; cases hq; exact hbn)
    (show IfaceB l.sender b by rw [hls]; exact hbI)
  obtain ⟨e, he, z, hz, hzn⟩ := through_of_triple hlive
  simp only [specOf, liveTable] at he hz hzn
  rw [hls, ← cfg_eq u] at he
  have hcv : configAt FatTree.Irregular.K4.snapshot (N.routers[v.val]).index = N.routers[v].config := by
    rw [index_eq' v]; exact (cfg_eq v).symm
  rw [hcv] at hz
  -- `u` sends it.
  obtain ⟨pu, hpu, _⟩ := bgp_some u
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hsu : N.states Y l.sender = Y u := by rw [hls]; exact states_eq Y u
  rw [hsu] at hxs
  have hexp : e ∈ xs := by
    refine exports_mem' hxs hpu (link_facts hl).2.1 hb ?_ he
    rcases hkeep with h12 | hact
    · obtain ⟨_, _, a, ha, _, _, hbody⟩ := hbI
      rw [h12] at hbody
      exact Or.inr ⟨f_fromRib u, by simp [ha, hbody.2.2]⟩
    · exact Or.inl hact
  -- `v` takes it as a candidate.
  have hres' : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    unfold resolvedIn
    rw [hzn]
    simp only [Bool.or_eq_true]
    right
    rw [index_eq, states_eq]
    exact hv l hl
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs (by rw [hsu]; exact hxs) e hexp z hz
    hres'
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, (Reasoning.importRoute_network hz).1, (Reasoning.exportRoute_network he).1, hbn]
  -- So `v` selects a route for the destination.
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hy
  have hb'best : b' ∈ st.bgpBest := by rw [snd_eq hres]; exact hb'
  have hb'd : b'.network = FatTree.dst := hb'n.trans hyn
  have hI := best_ifaceB v Y hY x hx hst
  have hb'nr : b'.nonRouting = false := by
    obtain ⟨_, h, _⟩ := hI b' hb'best hb'd
    exact h.resolve_left hv12
  -- And one that is active in its main RIB.
  have hbase : N.routers[v].base.all (outsideB blk ·.network) = true := by
    refine Array.all_eq_true'.mpr fun y hy => ?_
    have := Array.all_eq_true'.mp (f_base v) y hy
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with h | ⟨⟨h, _⟩, _⟩
    · exact h
    · exact absurd h hv12
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP hst (blockRouter v) hbase (keeps_states Y hY _)
    (fun _ _ => keeps_states Y hY _) (fun _ _ => keeps_states Y hY _)
  simp only [hp, exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
  have hmem : b' ∈ others ++ st.bgpBest.filter (fun x => !x.nonRouting) :=
    Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb'best, by simp [hb'nr]⟩)
  obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty (p := FatTree.dst) ⟨b', hmem, hb'd, hb'nr⟩
  have hy'best : y' ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib hy') with h | h
    · exact absurd (inBlock_iff.mpr hy'n) (hoth y' h)
    · exact (Array.mem_filter.mp h).1
  refine ⟨y', hy'best, hy'n, hI y' hy'best hy'n, Or.inr ?_⟩
  rw [hmain]
  exact isActive_mainRib hy'

end FatTree.Irregular.K4.Trial
