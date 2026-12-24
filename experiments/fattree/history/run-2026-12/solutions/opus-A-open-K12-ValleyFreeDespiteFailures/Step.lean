import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Helpers

/-!
# One router's update, for a network that passes the checks
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

variable {N : Network} {UU : Array (Array Route)}

/-- The invariant: the router keeps the destination's routes among `U`. -/
def Inv (N : Network) (UU : Array (Array Route)) (i : Fin N.size) (x : RouterState) : Prop :=
  KeepsBlock blk (U UU i.val) x

/-- The state of a router after it updated. -/
def Shape (N : Network) (i : Fin N.size) (x : RouterState) : Prop :=
  x.main = mainRib (N.routers[i].base ++ x.bgpBest.filter (!·.nonRouting)) ∧
  ∀ r ∈ x.bgpBest, r.nonRouting = false → 1 ≤ r.admin

/-- The router selects a route for the destination. -/
def Has (x : RouterState) : Prop := ∃ r ∈ x.bgpBest, r.network = FatTree.dst

theorem blk_iff {p : Prefix} : blk p = true ↔ p = FatTree.dst := by simp [blk]

theorem checks_of (h : allChecksB N UU = true) : N.stepCheck = true ∧ ∀ i : Fin N.size,
    shapeB N i.val N.routers[i] = true ∧ extOkB N.routers[i] = true ∧
      N.blockRouterCheck blk (U UU) menu0 N.routers[i] = true := by
  simp only [allChecksB, Bool.and_eq_true] at h
  refine ⟨h.1, fun i => ?_⟩
  have h2 := h.2
  rw [Array.all_eq_true] at h2
  have := h2 i.val (by simp)
  simp only [Array.getElem_mapIdx, Bool.and_eq_true, id] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem open_nextHop {i : Fin N.size} {x : Input} (hx : FatTree.Open N i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; simp [FatTree.announcement, Route.nextHopIp?]

theorem states_val (Y : Fin N.size → RouterState) (i : Fin N.size) : N.states Y i.val = Y i := by
  simp [Network.states, i.isLt]

theorem states_keeps {Y : Fin N.size → RouterState} (hY : ∀ k, Inv N UU k (Y k)) (k : Nat) :
    KeepsBlock blk (U UU k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY ⟨k, ‹_›⟩
  · exact keepsBlock_empty

structure ShapeFacts (N : Network) (i : Nat) (r : Router) : Prop where
  index : r.index = i
  statics : r.conditionalStatics = #[]
  gens : r.vrf.generatedRoutes = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  ann : r.announcements = #[]
  keepsAdmin : r.config.keepsAdmin = true
  links : ∀ l ∈ r.bgpLinks, l.sender ≠ i ∧ l.sender < N.size ∧ l.session.reverse.additionalPaths = false ∧
    1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)
  ext : ∀ e ∈ r.externalPeers, 1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)
  bgp : ∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧ p.aggregates = #[]

theorem shapeFacts {i : Nat} {r : Router} (h : shapeB N i r = true) : ShapeFacts N i r := by
  simp only [shapeB, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    Array.all_eq_true', decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hcs⟩, hgen⟩, hospf⟩, hisis⟩, hann⟩, -⟩, hka⟩, hlinks⟩, hext⟩, hbgp⟩ := h
  refine ⟨hidx, hcs, hgen, hospf, hisis, hann, hka, fun l hl => ?_, hext, ?_⟩
  · have := hlinks l hl
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · split at hbgp
    · rename_i p hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at hbgp
      exact ⟨p, hp, hbgp.1, hbgp.2⟩
    · cases hbgp

theorem upd_ok (hc : allChecksB N UU = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    {x : Input} (hx : FatTree.Open N i x) :
    ∃ st, N.routers[i].step N.routers (N.states Y) x = .ok st ∧ N.system.update i Y x = st :=
  update_ok N (checks_of hc).1 i Y x (open_nextHop hx)

/-- The invariant is kept. -/
theorem inv_update (hc : allChecksB N UU = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    {x : Input} (hx : FatTree.Open N i x) (hY : ∀ k, Inv N UU k (Y k)) :
    Inv N UU i (N.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := upd_ok hc i Y hx
  rw [heq]
  obtain ⟨hshape, hext, hblock⟩ := (checks_of hc).2 i
  have hf := shapeFacts hshape
  have := step_block' hst hblock (by rw [hf.index]; exact states_keeps hY _) ?_
    (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
  · rw [hf.index] at this; exact this
  · intro a _ hin
    right
    intro e he z hz
    simp only [extOkB, Array.all_eq_true'] at hext
    have := hext e he
    split at this
    · rename_i pol hpol
      exact importRoute_rejects hpol this (blk_iff.mp hin) hz
    · cases this

/-- Every update gives a state of the router's shape. -/
theorem shape_update (hc : allChecksB N UU = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    {x : Input} (hx : FatTree.Open N i x) : Shape N i (N.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := upd_ok hc i Y hx
  rw [heq]
  obtain ⟨hshape, -, -⟩ := (checks_of hc).2 i
  unfold Shape
  generalize N.routers[i] = r at hst hshape ⊢
  have hf := shapeFacts hshape
  obtain ⟨p, hp, hmp, hagg⟩ := hf.bgp
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, -, -, hmain⟩ :=
    step_parts hst
  have e1 : ospfRes = (#[], #[], #[], #[], #[]) := by
    simp [Router.ospfStep, hf.ospf, pure, Except.pure] at hospf; exact hospf.symm
  have e2 : isisRes = (#[], #[], #[]) := by
    simp [Router.isisStep, hf.isis, pure, Except.pure] at hisis; exact hisis.symm
  have e3 : stat = #[] := by
    simp [Router.activeStatics, hf.statics, Router.collect, pure, Except.pure] at hstat
    exact hstat
  have e4 : gens = #[] := by
    simp [Router.generated, hf.gens, pure, Except.pure] at hgens; exact hgens
  subst e1 e2 e3 e4
  refine ⟨?_, ?_⟩
  · rw [hmain]
    simp [hp, exposed, hmp]
  · obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
    intro r' hr hnr
    have hr' : r' ∈ (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (N.states Y r.index).main)
        (N.states Y r.index).bgp cands).2 := by
      rw [← hsel]; exact hr
    exact bgpCandidates_admin hcands hf.keepsAdmin hf.ann hagg (m := 1) hf.ext
      (fun l hl => (hf.links l hl).2.2.2) r' (mem_selectBgp (Or.inr hr')) hnr

theorem resolved_of {r : Router} {main extra : Array Route} {z : Route}
    (hm : main = mainRib (r.base ++ extra)) (h : resolvesB r z = true) :
    resolvedIn (Rib.ofRoutes main) z = true := by
  unfold resolvesB at h
  unfold resolvedIn
  split
  · rename_i nh hnh
    rw [hnh] at h
    simp only [Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · right
      obtain ⟨b, hb, hbc⟩ := Array.any_eq_true'.mp h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hbc
      obtain ⟨⟨⟨⟨hnf, hnr⟩, ha⟩, hme⟩, hnet⟩ := hbc
      have hbm := mem_mainRib_zero (Array.mem_append_left extra hb) hnr ha hme
      rw [hm]
      exact resolvable_mainRib hbm hnf b.network.len.isLt hnet
  all_goals rfl

/-- **Propagation over one link.** -/
theorem has_update (hc : allChecksB N UU = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    {x : Input} (hx : FatTree.Open N i x) (hY : ∀ k, Inv N UU k (Y k)) (j : Fin N.size)
    (l : BgpLink) (hl : l ∈ N.routers[i].bgpLinks) (hprop : propB N UU j.val N.routers[i] l = true)
    (hsj : Shape N j (Y j)) (hhj : Has (Y j)) (hsi : Shape N i (Y i)) :
    Has (N.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := upd_ok hc i Y hx
  rw [heq]
  obtain ⟨hshape, -, -⟩ := (checks_of hc).2 i
  obtain ⟨hshapej, -, -⟩ := (checks_of hc).2 j
  unfold propB at hprop
  rw [show N.routers[j.val]? = some N.routers[j] by simp] at hprop
  unfold Shape at hsi hsj
  generalize hkdef : N.routers[j] = k at hprop hsj hshapej
  generalize N.routers[i] = r at hst hshape hl hprop hsi
  have hf := shapeFacts hshape
  have hfj := shapeFacts hshapej
  obtain ⟨p, hp, -, -⟩ := hf.bgp
  obtain ⟨pk, hpk, -, -⟩ := hfj.bgp
  obtain ⟨-, -, -, -, -, -, hbgp, -, -, -, -, -⟩ := step_parts hst
  rw [hf.index, states_val] at hbgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  simp only [Bool.and_eq_true, beq_iff_eq] at hprop
  obtain ⟨hsender, hall⟩ := hprop
  have hk : N.routers[l.sender]? = some k := by
    rw [hsender, ← hkdef]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hxs' := hxs
  rw [hsender, states_val] at hxs'
  have hU : ∀ y ∈ (Y j).bgpBest, y.network = FatTree.dst → y ∈ U UU j.val := fun y hy hn =>
    (Every.ofKeeps (hY j)).2.2.1 y hy (blk_iff.mpr hn)
  have hP := fun y hy => Array.all_eq_true'.mp hall y hy
  -- a route of `j` for the destination that `j` sends
  obtain ⟨y, hy, hyn, hsel', hkeep⟩ : ∃ y ∈ (Y j).bgpBest, y.network = FatTree.dst ∧
      (y.nonRouting || decide (1 ≤ y.admin)) = true ∧
      (l.session.reverse.advertiseInactive ||
        (k.config.exportBgpFromBgpRib && (y.bgp.map (·.receivedFrom)) == some .self) ||
        Bgp.isReflectable y pk.clientToClientReflection l.session.reverse ||
        (Rib.ofRoutes (Y j).main).isActive y) = true := by
    obtain ⟨r0, hr0, hr0n⟩ := hhj
    have h0 := hP r0 (hU r0 hr0 hr0n)
    simp only [blk_iff.mpr hr0n, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true'] at h0
    cases hnr : r0.nonRouting
    · have hadm := hsj.2 r0 hr0 hnr
      have hbase : k.base.all (!blk ·.network) = true := by
        rcases h0.1.2 with (h | h) | h
        · rw [hnr] at h; cases h
        · simp at h; omega
        · exact h
      obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := k.base ++ (Y j).bgpBest.filter (!·.nonRouting))
        ⟨r0, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hr0, by simp [hnr]⟩), hr0n, hnr⟩
      rcases Array.mem_append.mp (mem_mainRib hy) with hyb | hyb
      · have := Array.all_eq_true'.mp hbase y hyb
        rw [hyn] at this; simp [blk] at this
      · obtain ⟨hyb, hynr⟩ := Array.mem_filter.mp hyb
        simp only [Bool.not_eq_true'] at hynr
        refine ⟨y, hyb, hyn, by simp [hsj.2 y hyb hynr], ?_⟩
        have := isActive_mainRib hy
        rw [← hsj.1] at this
        simp [this]
    · refine ⟨r0, hr0, hr0n, by simp [hnr], ?_⟩
      rcases h0.1.1 with h | h
      · rw [hnr] at h; cases h
      · simp only [Bool.or_eq_true]; exact Or.inl (Or.inl (Or.inr (by simpa using h)))
  have h1 := hP y (hU y hy hyn)
  simp only [blk_iff.mpr hyn, hsel', Bool.not_true, Bool.false_or, Bool.true_and,
    Bool.and_eq_true] at h1
  have h2 := h1.2
  split at h2
  · rename_i e he
    split at h2
    · rename_i z hz
      have hres := resolved_of hsi.1 h2
      have he' := exports_mem' hxs hpk (hf.links l hl).2.2.1 (by rw [hsender, states_val]; exact hy)
        (by rw [hsender, states_val]; exact hkeep) he
      obtain ⟨y', hy', hkey⟩ := (bgpCandidates_mem hcands).2 l hl k hk xs hxs e he' z hz hres
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy'
      rw [← hsel] at hb
      refine ⟨b, hb, ?_⟩
      rw [hbn]
      have := congrArg Prod.fst hkey
      simp only [sourceKey] at this
      rw [this, (importRoute_network hz).1, (exportRoute_network he).1, hyn]
    · simp at h2
  · simp at h2

/-- **The origin selects a route for the destination** once it has updated. -/
theorem origin_update (hc : allChecksB N UU = true) (o : Fin N.size) (Y : Fin N.size → RouterState)
    {x : Input} (hx : FatTree.Open N o x) (horig : originB N.routers[o] = true)
    (hso : Shape N o (Y o)) : Has (N.system.update o Y x) := by
  obtain ⟨st, hst, heq⟩ := upd_ok hc o Y hx
  rw [heq]
  obtain ⟨hshape, -, -⟩ := (checks_of hc).2 o
  unfold Shape at hso
  generalize N.routers[o] = r at hst hshape hso horig
  have hf := shapeFacts hshape
  obtain ⟨p, hp, -, -⟩ := hf.bgp
  obtain ⟨-, -, -, -, -, -, hbgp, -, -, -, -, -⟩ := step_parts hst
  rw [hf.index, states_val] at hbgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  unfold originB at horig
  rw [hp] at horig
  obtain ⟨b, hb, hbc⟩ := Array.any_eq_true'.mp horig
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.any_eq_true] at hbc
  obtain ⟨⟨⟨⟨hbn, hnr⟩, ha⟩, hme⟩, ⟨⟨name, mech⟩, hnm, hred⟩⟩ := hbc
  split at hred
  · rename_i pol hpol
    split at hred
    · rename_i y hy
      have hbm : b ∈ (Y o).main := by
        rw [hso.1]; exact mem_mainRib_zero (Array.mem_append_left _ hb) hnr ha hme
      obtain ⟨y', hy', hyn'⟩ := bgpCandidates_orig hcands hnm hpol hbm hy
      obtain ⟨c, hc', hcn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (Y o).main) (old := (Y o).bgp) hy'
      rw [← hsel] at hc'
      refine ⟨c, hc', ?_⟩
      rw [hcn, hyn', redistribute_network hy, ← blk_iff]; exact hbn
    · cases hred
  · cases hred

end FatTreeProof
