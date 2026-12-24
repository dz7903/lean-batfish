import experiments.fattree.runs.trial.Edge
import experiments.fattree.runs.trial.OriginStep


/-!
# The conditions of the CB-graph on one router's update: the proofs
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Smt LeanBatfish.Staged

set_option maxRecDepth 100000

variable (hinv : ∀ l ∈ invTable.links, invTable.Vc l)
  (hdel : ∀ l ∈ delTable.links, delTable.Vc l)

/-! ## The invariant -/


include hinv in
/-- What a neighbor sends, imported, is in the receiver's interface (from `invOk`). -/
theorem send_fits (v : Fin network.size) :
    ∀ l ∈ (network.routers[v.val]!).bgpLinks, ∀ k, network.routers[l.sender]? = some k →
      ∀ x, P l.sender x → InBlock blk x →
      SendFitsP blk (P (network.routers[v.val]!).index) k l.session.reverse
        (network.routers[v.val]!).config l.session x := by
  intro l hl k hk x hP hin
  have hxn : x.network = FatTree.dst := by simpa [InBlock, blk] using hin
  rw [(rf v).index]
  rcases hP with ⟨hb, hg, h0⟩ | hB
  · refine ⟨fun y hy => ?_, fun _ y hy z hz _ => ?_⟩
    · exfalso
      simp [Bgp.exportRoute, Bgp.preExport, hb, pure, Except.pure] at hy
    · rw [exportMainRibRoute_not_generated hg] at hy
      exact Or.inr (inv_main hinv v hl hk hxn hb hg h0 hy hz).1
  · refine ⟨fun y hy z hz _ => Or.inr (inv_bgp hinv v hl hk hxn hB hy hz).1, fun hnb => ?_⟩
    rw [isBgp_of_ifaceB hB] at hnb
    cases hnb

include hinv in
theorem blockRouter (v : Fin network.size) :
    BlockRouterP network blk P M network.routers[v.val]! := by
  have hf := rf v
  have outside_all : ∀ (rs : Array Route), rs = #[] → rs.all (outsideB blk ·.network) = true := by
    intro rs h; subst h; simp
  refine ⟨?_, outside_all _ hf.statics, ?_, outside_all _ hf.ospfLocal, outside_all _ hf.isisLocal1,
    outside_all _ hf.isisLocal2, ?_, ?_, ?_⟩
  · intro b hb hin
    rcases hf.base b hb with h | ⟨he, hbn, hg, -, -⟩
    · exfalso
      simp only [outside, bne_iff_ne, ne_eq] at h
      simp only [InBlock, blk, beq_iff_eq] at hin
      exact h hin
    · left
      refine ⟨hbn, hg, ?_⟩
      rw [hf.index, he]; exact dist_e00
  · rw [hf.generated]; simp
  · unfold OspfOwnP; rw [hf.ospf]; trivial
  · unfold IsisOwnP; rw [hf.isis]; trivial
  · refine ⟨by rw [hf.announcements]; simp, ?_, ?_, ?_, ?_, ?_, send_fits hinv v⟩
    · intro p hp
      obtain ⟨p', hp', -, hagg, -⟩ := hf.bgp
      rw [hp'] at hp; cases hp; rw [hagg]; simp
    · intro p hp name mech hnm pol hpol x hx hin
      by_cases hb : x.isBgpRoute = true
      · intro y hy; rw [redistribute_bgpRoute hb] at hy; cases hy
      · rcases hx with ⟨hxb, hxg, h0⟩ | hB
        · have hv : v.val = e00 := eq_e00_of_dist v.isLt (by rw [← hf.index]; exact h0)
          have hxn : x.network = FatTree.dst := by simpa [InBlock, blk] using hin
          rw [hv] at hp hnm hpol ⊢
          obtain ⟨p', hp', -, -, hind⟩ := (rf ⟨e00, e00_lt⟩).bgp
          rw [hp'] at hp; cases hp
          have hrn := redistName_e00
          rw [hp'] at hrn
          simp only [Option.map_some, Option.some.injEq] at hrn
          simp only [bgpOrigination, (rf ⟨e00, e00_lt⟩).fromRib, ↓reduceIte, hrn, hind,
            List.mem_cons, List.mem_singleton, Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
          rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp only [Option.bind_some, redistPol_eq, Option.some.injEq] at hpol
            subst hpol
            intro z hz _
            have := of_triple (redist_vc _ x hxn hxb hxg) hz z rfl
            rw [(rf ⟨e00, e00_lt⟩).index]
            change Iface (dist e00) z
            rw [dist_e00]
            exact Or.inr this.1
          · simp at hpol
        · exact absurd (isBgp_of_ifaceB hB) hb
    · intro ip s hs; rw [hf.externalPeers] at hs; simp at hs
    · intro l hl k _
      exact (hf.links l hl).2.2.2.1
    · intro l hl k _
      rw [(hf.links l hl).2.2.2.2.2.1]; simp

include hinv in
theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState)
    (x : Input) (hx : FatTree.Quiet network v x) (hY : ∀ w, Inv w (Y w)) :
    Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := step_ok' v Y x hx
  rw [heq]
  have hf := rf v
  have h := step_blockP (P := P) (M := M) hst (blockRouter hinv v)
    (by rw [hf.index]; exact keeps_states Y hY v.val v.isLt)
    (by intro a ha; rw [hx] at ha; simp at ha)
    (by intro l hl; rw [hf.ospfLinks] at hl; simp at hl)
    (by intro l hl; rw [hf.isisLinks] at hl; simp at hl)
    (fun l hl => keeps_states Y hY l.sender (hf.links l hl).1)
  rw [hf.index] at h
  exact h

theorem conn_update (v : Fin network.size) (Y : Fin network.size → RouterState)
    (x : Input) (hx : FatTree.Quiet network v x) (hY : ∀ w, Inv w (Y w)) :
    Conn v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := step_ok' v Y x hx
  rw [heq]
  have hf := rf v
  obtain ⟨ospfRes, isisRes, stat, gens, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  have hbase : ∀ b ∈ (network.routers[v.val]!).base, b.nonRouting = false → b.admin = 0 →
      b.metric = 0 → b ∈ st.main := by
    intro b hb h1 h2 h3
    rw [hmain]
    exact mem_mainRib_zero (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hb))))) h1 h2 h3
  refine ⟨fun l hl => ?_, hbase⟩
  obtain ⟨b, hb, hcov⟩ := (hf.links l hl).2.2.2.2.2.2.1
  simp only [coversB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcov
  obtain ⟨⟨⟨⟨⟨-, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hcov
  have hbm := hbase b hb h4 h2 h3
  rw [hmain] at hbm ⊢
  exact resolvable_of_zero hbm h2 h3 h5 h6

include hinv in
theorem origin_update (Y : Fin network.size → RouterState)
    (x : Input) (hx : FatTree.Quiet network e00F x) (hY : ∀ w, Inv w (Y w))
    (hc : Conn e00F (Y e00F)) :
    Lvl 0 (network.system.update e00F Y x) :=
  lvl0_update hinv e00F rfl Y x hx hY hc

include hinv hdel in
theorem edge_update (e : IndexedCBGraph.Edge network.size Pred) (he : e ∈ cbEdges)
    (Y : Fin network.size → RouterState)
    (x : Input) (hx : FatTree.Quiet network e.dst x) (hY : ∀ w, Inv w (Y w))
    (hsrc : Qp e.src e.prem (Y e.src)) (hown : ∀ j ∈ e.own, Qp e.dst j (Y e.dst)) :
    Qp e.dst e.concl (network.system.update e.dst Y x) := by
  simp only [cbEdges, List.mem_flatMap] at he
  obtain ⟨v, -, he⟩ := he
  simp only [edgesTo, List.mem_filterMap] at he
  obtain ⟨l, hl, he⟩ := he
  split at he
  · rename_i hu
    split at he
    · rename_i hd
      cases he
      exact lvl_update hinv hdel v (Array.mem_toList_iff.mp hl) hu hd Y x hx hY hsrc
        (hown .conn (by simp [mkEdge]))
    · cases he
  · cases he

end FatTree.Plain.K12.Sol
