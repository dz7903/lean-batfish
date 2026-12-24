import experiments.fattree.runs.trial.Graph

/-!
# The verification conditions of the CB-graph, from the checks
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

variable {N : Network} {D : Data} {o : Fin N.size} {rounds : Nat}

section
variable (h : allChecks N D o rounds = true)
include h

theorem chk_step : N.stepCheck = true := by
  simp only [allChecks, Bool.and_eq_true] at h; exact h.1.1

theorem chk_router (v : Fin N.size) :
    N.routers[v].index = v.val ∧
    N.blockRouterCheck blk D.U (fun _ _ => #[]) N.routers[v] = true ∧
    connCheck N D v = true ∧
    (D.U v).all (fun b => !blk b.network || vfB N v b) = true ∧
    (v, true) ∈ IndexedCBGraph.closure (roots N o) (edges N D) rounds := by
  simp only [allChecks, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨_, h⟩, _⟩ := h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h v
  exact ⟨h1, h2, h3, h4, h5⟩

theorem chk_origin : originCheck N D o = true := by
  simp only [allChecks, Bool.and_eq_true] at h; exact h.2

end

/-! ## Updates -/

theorem update_eq (hs : N.stepCheck = true) (v : Fin N.size) (Y : N.system.States) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update v Y #[] = st :=
  update_ok N hs v Y #[] (by simp)

theorem states_index {Y : Fin N.size → RouterState} {v : Fin N.size} (hidx : N.routers[v].index = v.val) :
    N.states Y N.routers[v].index = Y v := by
  unfold Network.states
  have h : N.routers[v].index < N.size := hidx ▸ v.isLt
  rw [dite_eq_left_of_eq_true (eq_true h)]
  congr 1
  exact Fin.ext hidx

theorem states_val (Y : Fin N.size → RouterState) (k : Fin N.size) : N.states Y k.val = Y k := by
  unfold Network.states
  rw [dite_eq_left_of_eq_true (eq_true k.isLt)]

theorem states_keeps {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N D w (Y w)) (k : Nat) :
    KeepsBlock blk (D.U k) (N.states Y k) := by
  unfold Network.states
  by_cases hk : k < N.size
  · rw [dite_eq_left_of_eq_true (eq_true hk)]; exact hY ⟨k, hk⟩
  · rw [dite_eq_right_of_eq_false (eq_false hk)]; exact keepsBlock_empty

theorem inv_step {v : Fin N.size} (hidx : N.routers[v].index = v.val)
    (hc : N.blockRouterCheck blk D.U (fun _ _ => #[]) N.routers[v] = true)
    {Y : N.system.States} (hY : ∀ w, Inv N D w (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : Inv N D v st := by
  have := step_block hst hc (states_keeps hY _) (by simp) (fun l _ => states_keeps hY _)
    (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
  rw [hidx] at this
  exact this

/-! ## The root `conn` -/

theorem conn_step {v : Fin N.size} (hcc : connCheck N D v = true) {X : Nat → RouterState}
    {st : RouterState} (hst : N.routers[v].step N.routers X #[] = .ok st) :
    Q N D v false st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  simp only [connCheck, Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true'] at hcc
  obtain ⟨hnh, hcs⟩ := hcc
  have hbase : ∀ c ∈ N.routers[v].base, goodConn c = true → c ∈ st.main := by
    intro c hc hg
    simp only [goodConn, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hg
    rw [hmain]
    refine mem_mainRib_of_zero ?_ hg.1.2 (by show (c.admin, c.metric) = (0, 0); rw [hg.1.1.1, hg.1.1.2])
    simp only [Array.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))
  refine ⟨fun ip hip => ?_, fun c hc => ?_⟩
  · obtain ⟨c, hc, hg⟩ := hnh ip hip
    simp only [beq_iff_eq] at hg
    have hm := hbase c hc hg.1
    have hf : c.nonForwarding = false := by
      simp only [goodConn, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hg
      exact hg.1.2
    rw [hmain] at hm ⊢
    exact resolvable_mainRib hm hf c.network.len.isLt hg.2
  · have := hcs c hc
    simp only [Array.contains_iff_mem] at this
    exact hbase c this.1 this.2

end FatTree.Guarded.K20.Trial

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

variable {N : Network} {D : Data}

theorem mem_U {v : Fin N.size} {x : RouterState} (hx : Inv N D v x) {b : Route}
    (hb : b ∈ x.bgpBest) (hn : b.network = dst) : b ∈ D.U v :=
  hx.1 b (Array.mem_append_right _ hb) (by simp [InBlock, blk, hn])

/-- A router that does not originate the destination keeps active every best path for it. -/
theorem active_step {v : Fin N.size} (hidx : N.routers[v].index = v.val)
    (hc : N.blockRouterCheck blk D.U (fun _ _ => #[]) N.routers[v] = true)
    (hpc : plainCheck N D v = true)
    {Y : N.system.States} (hY : ∀ w, Inv N D w (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st)
    {b : Route} (hb : b ∈ st.bgpBest) (hn : b.network = dst) :
    b.protocol ≠ .connected ∧ (Rib.ofRoutes st.main).isActive b = true := by
  have hinv := inv_step hidx hc hY hst
  simp only [plainCheck, Bool.and_eq_true, Array.all_eq_true'] at hpc
  obtain ⟨⟨⟨hbase, hmp⟩, hU⟩, hsame⟩ := hpc
  have hbU := mem_U hinv hb hn
  have hblk : blk b.network = true := by simp [blk, hn]
  have hb' := hU b hbU
  simp only [hblk, Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at hb'
  refine ⟨hb'.1, ?_⟩
  simp only [sameKey, Array.all_eq_true'] at hsame
  obtain ⟨others, hout, hmain⟩ := step_main_block hst hc (by rw [Array.all_eq_true']; exact hbase)
    (states_keeps hY _) (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
  split at hmp
  · rename_i p hp
    simp only [Bool.not_eq_true'] at hmp
    rw [hp] at hmain
    simp only [exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
    rw [hmain]
    apply isActive_mainRib
    refine mem_mainRib_of_min (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hb'.2]⟩))
      hb'.2 ?_
    intro y hy hyn _
    rcases Array.mem_append.mp hy with hy | hy
    · exact absurd (show blk y.network = true by simp [blk, hyn, hn]) (hout y hy)
    · have hyb := (Array.mem_filter.mp hy).1
      have hyU := mem_U hinv hyb (hyn.trans hn)
      have := hsame y hyU
      simp only [show blk y.network = true by simp [blk, hyn, hn], Bool.not_true, Bool.false_or,
        Array.all_eq_true'] at this
      have := this b hbU
      simp only [hblk, Bool.not_true, Bool.false_or, beq_iff_eq] at this
      rw [this]
      simp [Rib.morePreferred]
  · cases hmp

end FatTree.Guarded.K20.Trial

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

variable {N : Network} {D : Data}

/-- **The CB-edge**: once `u` selects a route that it exports, `v` selects one too. -/
theorem edge_step (hs : N.stepCheck = true) {u v : Fin N.size}
    (hidx : N.routers[v].index = v.val)
    (hc : N.blockRouterCheck blk D.U (fun _ _ => #[]) N.routers[v] = true)
    (hec : edgeCheck N D u v = true)
    {Y : N.system.States} (hY : ∀ w, Inv N D w (Y w)) (hsel : Q N D u true (Y u))
    (hconn : Q N D v false (Y v)) : Q N D v true (N.system.update v Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_eq hs v Y
  rw [hupd]
  simp only [edgeCheck, Bool.and_eq_true, Array.any_eq_true'] at hec
  obtain ⟨⟨⟨_, hubgp⟩, hpc⟩, l, hl, hlink⟩ := hec
  obtain ⟨b, hb, hbn, hbp, hkeep⟩ := hsel
  have hbU := mem_U (hY u) hb hbn
  simp only [linkOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Array.all_eq_true'] at hlink
  obtain ⟨⟨hsender, hap⟩, hall⟩ := hlink
  have hb' := hall b hbU
  simp only [show blk b.network = true by simp [blk, hbn], Bool.not_true, Bool.false_or,
    show (b.protocol == RoutingProtocol.connected) = false by simpa using hbp] at hb'
  split at hb'
  case h_2 => cases hb'
  rename_i z hz
  simp only [Bool.and_eq_true] at hb'
  obtain ⟨hzb, hnh⟩ := hb'
  obtain ⟨e, he, hz⟩ := transfer_spec hz
  -- The router's BGP step.
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  have hpc' := hpc
  simp only [plainCheck, Bool.and_eq_true] at hpc'
  obtain ⟨⟨⟨_, hmp⟩, _⟩, _⟩ := hpc'
  split at hmp
  case h_2 => cases hmp
  rename_i p hp
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
  have hk : N.routers[l.sender]? = some N.routers[u] := by
    rw [hsender]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hXu : N.states Y l.sender = Y u := by
    rw [hsender]; exact states_val Y u
  rw [hXu] at hxs
  obtain ⟨pu, hpu⟩ := Option.isSome_iff_exists.mp hubgp
  have hex : e ∈ xs := exports_mem' hxs hpu hap hb hkeep he
  have hXv : N.states Y N.routers[v].index = Y v := states_index hidx
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs (by rw [hXu]; exact hxs) e hex z hz
    (by
      unfold resolvedIn
      rw [hXv]
      split
      · rename_i nh hnhz
        simp only [nhOk, hnhz, Array.contains_iff_mem] at hnh
        simp [hconn.1 nh hnh]
      · rfl)
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main)
      (N.states Y N.routers[v].index).bgp cands).2 := by
    rw [← hres]
  rw [← hbest] at hb'
  have hb'dst : b'.network = dst := by
    rw [hb'n, show y.network = z.network from congrArg Prod.fst hyk]
    simpa [blk] using hzb
  obtain ⟨hprot, hact⟩ := active_step hidx hc hpc hY hst hb' hb'dst
  exact ⟨b', hb', hb'dst, hprot, by simp [keepB, hact]⟩

end FatTree.Guarded.K20.Trial

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

variable {N : Network} {D : Data}

/-- **The CB-root of the origin**: once its main RIB holds its connected routes, it selects
the route it originates. -/
theorem origin_step (hs : N.stepCheck = true) {o : Fin N.size}
    (hidx : N.routers[o].index = o.val)
    (hc : N.blockRouterCheck blk D.U (fun _ _ => #[]) N.routers[o] = true)
    (hoc : originCheck N D o = true)
    {Y : N.system.States} (hY : ∀ w, Inv N D w (Y w))
    (hconn : Q N D o false (Y o)) : Q N D o true (N.system.update o Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_eq hs o Y
  rw [hupd]
  simp only [originCheck, Bool.and_eq_true, Array.isEmpty_iff] at hoc
  obtain ⟨hann, hoc⟩ := hoc
  split at hoc
  case h_2 => cases hoc
  rename_i p hp
  simp only [Bool.and_eq_true, Array.isEmpty_iff, Array.any_eq_true', List.any_eq_true,
    Array.all_eq_true'] at hoc
  obtain ⟨⟨hagg, c, hcC, ⟨name, mech⟩, hpol, hred⟩, hU⟩ := hoc
  split at hred
  case h_2 => cases hred
  rename_i pol hfind
  split at hred
  case h_2 => cases hred
  rename_i y hy
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
  have hXo : N.states Y N.routers[o].index = Y o := states_index hidx
  obtain ⟨y', hy', hy'n⟩ := bgpCandidates_originated hcands hpol hfind
    (by rw [hXo]; exact hconn.2 c hcC) hy
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[o].index).main)
    (old := (N.states Y N.routers[o].index).bgp) hy'
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[o].index).main)
      (N.states Y N.routers[o].index).bgp cands).2 := by
    rw [← hres]
  rw [← hbest] at hb
  have hbdst : b.network = dst := by rw [hbn, hy'n]; simpa [blk] using hred
  have hprot := bgpCandidates_protocol hcands hann hagg b hbc
  have hbU := mem_U (inv_step hidx hc hY hst) hb hbdst
  have := hU b hbU
  simp only [show blk b.network = true by simp [blk, hbdst], Bool.not_true, Bool.false_or,
    show (b.protocol == RoutingProtocol.connected) = false by simpa using hprot] at this
  exact ⟨b, hb, hbdst, hprot, by simp only [keepB, this, Bool.true_or]⟩

end FatTree.Guarded.K20.Trial

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

variable {N : Network} {D : Data} {o : Fin N.size} {rounds : Nat}

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : UpThenDown l := by
  simp only [upThenDownB, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨k, _, hup, hdown⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, hup, hdown⟩

theorem vf_of {i : Fin N.size} {r : Route} (h : vfB N i r = true) : FatTree.ValleyFree N i r := by
  unfold vfB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upThenDown_of h⟩
  · cases h

/-- The CB-graph of the network. -/
def cbGraph (h : allChecks N D o rounds = true) :
    SystemCBGraph N.system (Quiet N) Bool ({} : RouterState) where
  Inv := Inv N D
  Q := Q N D
  roots := roots N o
  edges := edges N D
  edge_ne := by
    intro e he
    simp only [edges, List.mem_map, List.mem_filter] at he
    obtain ⟨uv, ⟨_, hec⟩, rfl⟩ := he
    simp only [edgeCheck, Bool.and_eq_true, bne_iff_ne] at hec
    exact hec.1.1.1
  inv_empty := fun _ => keepsBlock_empty
  inv_update := by
    intro v Y x hx hY
    cases hx
    obtain ⟨st, hst, hupd⟩ := update_eq (chk_step h) v Y
    rw [hupd]
    exact inv_step (chk_router h v).1 (chk_router h v).2.1 hY hst
  root_update := by
    intro r hr Y x hx hY hown
    cases hx
    simp only [roots, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with rfl | ⟨v, rfl⟩
    · exact origin_step (chk_step h) (chk_router h o).1 (chk_router h o).2.1 (chk_origin h) hY
        (hown false (by simp))
    · obtain ⟨st, hst, hupd⟩ := update_eq (chk_step h) v Y
      show Q N D v false (N.system.update v Y #[])
      rw [hupd]
      exact conn_step (chk_router h v).2.2.1 hst
  edge_update := by
    intro e he Y x hx hY hsrc hown
    cases hx
    simp only [edges, List.mem_map, List.mem_filter] at he
    obtain ⟨uv, ⟨_, hec⟩, rfl⟩ := he
    exact edge_step (chk_step h) (chk_router h uv.2).1 (chk_router h uv.2).2.1 hec hY hsrc
      (hown false (by simp [mkEdge]))

/-- **Every router reaches the destination along valley-free paths**, for a network that
passes the checks. -/
theorem valley_free_of (h : allChecks N D o rounds = true) :
    N.system.EventuallyStable (Quiet N) N.init (ValleyFree.Requirement N) := by
  refine (cbGraph h).eventuallyStable (X := N.init) (fun _ => keepsBlock_empty)
    ((List.finRange N.size).map fun v => (v, true)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    exact IndexedCBGraph.connected_of_mem_closure (chk_router h v).2.2.2.2
  · intro Y hY hQ i
    obtain ⟨b, hb, hbn, _⟩ := hQ (i, true) (by simp)
    refine ⟨⟨b, hb, hbn⟩, fun r hr => ?_⟩
    have hrU := mem_U (hY i) hr.1 hr.2
    have := (chk_router h i).2.2.2.1
    simp only [Array.all_eq_true'] at this
    have := this r hrU
    simp only [show blk r.network = true by simp [blk, hr.2], Bool.not_true, Bool.false_or] at this
    exact vf_of this

end FatTree.Guarded.K20.Trial
