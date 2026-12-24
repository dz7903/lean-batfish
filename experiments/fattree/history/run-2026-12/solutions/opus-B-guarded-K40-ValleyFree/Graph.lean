import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph of a fat tree under the policy `guarded`

For any network `N` and plan `P` that pass the checks (`allOk N P`), a `SystemCBGraph` of the
network, from which the valley-free requirement is eventually stable:

* the invariant of router `v`: its routes for the destination are among `P.u v` (`KeepsBlock`),
  its routes are usable for forwarding, and its main RIB holds routing routes only;
* the converged predicates: `conn` (the main RIB resolves the next hops of what the router
  learns), `dstMain` (the origin's main RIB has a route for the destination) and `best` (the
  router selects a route for the destination that it sends on);
* the CB-roots: `conn` at every router, `dstMain` at the origin, and `best` at the origin given
  `dstMain`; the CB-edges: `best` over each edge of the plan's tree, given `conn`.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
  LeanBatfish.Policy Reasoning

variable (N : Network) (P : Plan)

def Inv (v : Fin N.size) (x : RouterState) : Prop :=
  KeepsBlock block (P.u v) x ∧ AllFwd x ∧ ∀ y ∈ x.main, y.nonRouting = false

def Q (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, x => ∀ ip ∈ P.nh v, Bgp.resolvable (Rib.ofRoutes x.main) ip = true
  | .dstMain, x => ∃ y ∈ x.main, y.network = dst
  | .best, x => ∃ b ∈ x.bgpBest, b.network = dst ∧ candLike b = true ∧
      ((Rib.ofRoutes x.main).isActive b = true ∨ b.bgp.map (·.receivedFrom) = some .self)

variable {N P}

/-! ## The checks, unpacked -/

theorem ok_step (h : allOk N P = true) : N.stepCheck = true := by
  simp only [allOk, Bool.and_eq_true] at h; exact h.1.1.1.1

theorem ok_origin (h : allOk N P = true) :
    (match N.routers[P.origin]? with
      | some r => originB r (P.u P.origin)
      | none => false) = true := by
  simp only [allOk, Bool.and_eq_true] at h; exact h.1.1.1.2

theorem ok_edge (h : allOk N P = true) {e : Nat × Nat} (he : e ∈ P.edges) :
    edgeB N P e = true := by
  simp only [allOk, Bool.and_eq_true, Array.all_eq_true'] at h; exact h.1.1.2 e he

theorem ok_router (h : allOk N P = true) (i : Fin N.size) : routerB N P i = true := by
  simp only [allOk, Bool.and_eq_true, List.all_eq_true] at h; exact h.1.2 i (List.mem_finRange i)

theorem ok_chains (h : allOk N P = true) :
    ∀ f ∈ targets N, chainsOk (roots N P) (edges N P) 0 f.1 f.2
      [{ root := 0, edges := P.chain.getD f.1 [] }] = true := by
  simp only [allOk, Bool.and_eq_true, List.all_eq_true] at h; exact h.2

theorem block_dst : block dst = true := by simp [block]

structure RouterFacts (N : Network) (P : Plan) (i : Fin N.size) : Prop where
  index : N.routers[i].index = i.val
  bgp : bgpOkB N.routers[i] = true
  blk : N.blockRouterCheck block P.u (fun _ _ => #[]) N.routers[i] = true
  fwd : fwdRouterB N.routers[i] = true
  keep : keepB N.routers[i] (P.u i) = true
  conn : connB N.routers[i] (P.nh i) = true
  vf : ∀ w ∈ P.u i, block w.network = true → valleyFreeB N i w = true

theorem facts (h : allOk N P = true) (i : Fin N.size) : RouterFacts N P i := by
  have := ok_router h i
  simp only [routerB, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', Bool.or_eq_true,
    Bool.not_eq_true'] at this
  obtain ⟨⟨⟨⟨⟨⟨hi, hb⟩, hk⟩, hf⟩, hke⟩, hc⟩, hv⟩ := this
  refine ⟨hi, hb, hk, hf, hke, hc, fun w hw hin => ?_⟩
  rcases hv w hw with h | h
  · rw [hin] at h; cases h
  · exact h

/-! ## States read by an update -/

theorem states_keeps {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N P w (Y w)) (k : Nat) :
    KeepsBlock block (P.u k) (N.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).1
  · exact keepsBlock_empty

theorem states_fwd {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N P w (Y w)) (k : Nat) :
    AllFwd (N.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).2.1
  · simp [AllFwd, RouterState.routes, Every]

theorem states_self (Y : Fin N.size → RouterState) (v : Fin N.size) :
    N.states Y v.val = Y v := by
  simp [Network.states]

theorem states_index (h : allOk N P = true) (Y : Fin N.size → RouterState) (v : Fin N.size) :
    N.states Y N.routers[v].index = Y v := by
  rw [(facts h v).index, states_self]

/-- An update succeeds, on no input. -/
theorem upd (h : allOk N P = true) {v : Fin N.size} {Y : Fin N.size → RouterState} {x : Input}
    (hx : Quiet N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update v Y x = st := by
  have hx : x = #[] := hx
  subst hx
  exact update_ok N (ok_step h) v Y #[] (by simp)

/-- An update keeps the invariant. -/
theorem inv_step (h : allOk N P = true) {v : Fin N.size} {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N P w (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : Inv N P v st := by
  have hf := facts h v
  refine ⟨?_, ?_, ?_⟩
  · have := step_block hst hf.blk (states_keeps hY _) (by simp) (fun l _ => states_keeps hY _)
      (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
    rwa [hf.index] at this
  · exact step_fwd hst hf.fwd (states_fwd hY) (by simp)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
    intro y hy
    rw [hmain] at hy
    exact nonRouting_of_mainRib hy

/-! ## The router selects a route for the destination -/

/-- A route for the destination among the candidates of an update makes the router select one
that it sends on. -/
theorem best_concl (h : allOk N P = true) {v : Fin N.size} {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N P w (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) {p : BgpProcess}
    (hp : N.routers[v].bgp = some p) {cands : Array Route}
    (hc : N.routers[v].bgpCandidates N.routers p (N.states Y) (N.states Y N.routers[v].index)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main) #[] = .ok cands)
    (hsel : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main) (N.states Y N.routers[v].index).bgp
      cands).2)
    {y : Route} (hy : y ∈ cands) (hyd : y.network = dst) : Q N P v .best st := by
  have hf := facts h v
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hy
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  rw [← hsel] at hb
  rw [hyd] at hbn
  have hbg := hf.bgp
  simp only [bgpOkB, hp, Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true',
    decide_eq_true_eq] at hbg
  obtain ⟨⟨⟨⟨⟨_, hka⟩, hann⟩, hagg⟩, hext⟩, hlink⟩ := hbg
  have hext' : N.routers[v.val].externalPeers = #[] := hext
  have hadm := bgpCandidates_admin hc hka hann hagg (m := 1)
    (fun e he => by simp only [Fin.getElem_fin] at hext' he; rw [hext'] at he; simp at he) hlink b hbc
  have hcand : candLike b = true := by
    unfold candLike
    cases hnr : b.nonRouting
    · simpa using hadm hnr
    · rfl
  refine ⟨b, hb, hbn, hcand, ?_⟩
  have hinv := inv_step h hY hst
  have hbU : b ∈ P.u v := (Every.ofKeeps hinv.1).2.2.1 b hb (by simp [InBlock, hbn, block_dst])
  have hk := hf.keep
  simp only [keepB, hp, Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
    Bool.and_eq_true] at hk
  rcases hk b hbU with ((hb1 | hb1) | hb1) | ⟨⟨hnr, hbase⟩, hmp⟩
  · rw [hbn, block_dst] at hb1; cases hb1
  · rw [hcand] at hb1; cases hb1
  · exact Or.inr hb1
  · left
    have hbase' : N.routers[v].base.all (outsideB block ·.network) = true :=
      Array.all_eq_true'.mpr hbase
    obtain ⟨others, hoth, hmain⟩ := step_main_block hst hf.blk hbase' (states_keeps hY _)
      (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
    simp only [hp] at hmain
    have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
      simp [exposed, hmp]
    rw [hexp] at hmain
    have hin : b ∈ mainRib (others ++ st.bgpBest.filter (!·.nonRouting)) := by
      refine mem_mainRib_of_only (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩))
        hnr fun y' hy' hyn _ => ?_
      rcases Array.mem_append.mp hy' with hy' | hy'
      · exact absurd (by simp [InBlock, hyn, hbn, block_dst]) (hoth y' hy')
      · have hy'b := (Array.mem_filter.mp hy').1
        rw [hsel] at hy'b hb
        exact selectBgp_unique hy'b hb hyn
    rw [hmain]
    exact isActive_mainRib hin

/-! ## The verification conditions -/

/-- The parts of an update's BGP step. -/
theorem bgp_parts (h : allOk N P = true) {v : Fin N.size} {Y : Fin N.size → RouterState}
    {st : RouterState} (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) :
    ∃ p, N.routers[v].bgp = some p ∧ ∃ cands,
      N.routers[v].bgpCandidates N.routers p (N.states Y) (N.states Y N.routers[v].index)
        (Rib.ofRoutes (N.states Y N.routers[v].index).main) #[] = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p)
        (Rib.ofRoutes (N.states Y N.routers[v].index).main) (N.states Y N.routers[v].index).bgp
        cands).2 := by
  have hbg := (facts h v).bgp
  unfold bgpOkB at hbg
  split at hbg
  · cases hbg
  · rename_i p hp
    obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
    obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
    exact ⟨p, hp, cands, hc, congrArg Prod.snd hres⟩

theorem root_conn (h : allOk N P = true) {v : Fin N.size} {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N P w (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : Q N P v .conn st := by
  intro ip hip
  have hc := (facts h v).conn
  simp only [connB, Array.all_eq_true', Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq] at hc
  obtain ⟨c, hcb, hnr, hcn⟩ := hc ip hip
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨y, hy, hyn⟩ : ∃ y ∈ st.main, y.network = c.network := by
    rw [hmain]; exact mainRib_nonempty ⟨c, by (try simp only [Fin.getElem_fin] at hcb); simp [hcb], rfl, hnr⟩
  have hfwd := (AllFwd.tables (inv_step h hY hst).2.1).1 y hy
  rw [hmain] at hy ⊢
  exact resolvable_mainRib hy hfwd c.network.len.isLt (hyn.trans hcn)

theorem origin_lt (h : allOk N P = true) : P.origin < N.size := by
  have := ok_origin h
  split at this
  · rename_i r hr
    exact (Array.getElem?_eq_some_iff.mp hr).1
  · cases this

theorem root_dstMain (h : allOk N P = true) {Y : Fin N.size → RouterState}
    {st : RouterState}
    {o : Fin N.size} (hoo : o.val = P.origin)
    (hst : N.routers[o].step N.routers (N.states Y) #[] = .ok st) :
    Q N P o .dstMain st := by
  have ho := ok_origin h
  rw [← hoo, Array.getElem?_eq_getElem o.isLt] at ho
  simp only [originB, Bool.and_eq_true, Array.any_eq_true', Bool.not_eq_true', beq_iff_eq] at ho
  obtain ⟨c, hcb, hnr, hcn⟩ := ho.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  show ∃ y ∈ st.main, y.network = dst
  rw [hmain]
  exact mainRib_nonempty ⟨c, by (try simp only [Fin.getElem_fin] at hcb); simp [hcb], hcn, hnr⟩

theorem root_best (h : allOk N P = true) {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv N P w (Y w)) {st : RouterState}
    {o : Fin N.size} (hoo : o.val = P.origin)
    (hst : N.routers[o].step N.routers (N.states Y) #[] = .ok st)
    (hown : Q N P o .dstMain (Y o)) :
    Q N P o .best st := by
  obtain ⟨y0, hy0, hy0n⟩ := hown
  have hy0U : y0 ∈ P.u o := (Every.ofKeeps (hY o).1).1 y0 hy0 (by simp [InBlock, hy0n, block_dst])
  have hy0r := (hY o).2.2 y0 hy0
  obtain ⟨p, hp, cands, hc, hsel⟩ := bgp_parts (v := o) h hst
  have ho := ok_origin h
  rw [← hoo, Array.getElem?_eq_getElem o.isLt] at ho
  simp only [originB, Bool.and_eq_true] at ho
  have ho2 := ho.2
  have hp' : N.routers[o.val].bgp = some p := hp
  rw [hp'] at ho2
  simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true] at ho2
  rcases ho2 y0 hy0U with (h1 | h1) | ⟨⟨name, mech⟩, hm, hz⟩
  · rw [hy0n, block_dst] at h1; cases h1
  · rw [hy0r] at h1; cases h1
  · simp only at hz
    split at hz
    · rename_i pol hpol
      split at hz
      · rename_i z hzr
        simp only [beq_iff_eq] at hz
        have hx : y0 ∈ (N.states Y N.routers[o].index).main := by
          rw [states_index h]; exact hy0
        obtain ⟨y, hy, hyn⟩ := bgpCandidates_orig hc hm hpol hx hzr
        exact best_concl h hY hst hp hc hsel hy (hyn.trans hz)
      · cases hz
    · cases hz

theorem edge_best (h : allOk N P = true) {u v : Fin N.size} (he : (u.val, v.val) ∈ P.edges)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N P w (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st)
    (hsrc : Q N P u .best (Y u)) (hown : Q N P v .conn (Y v)) : Q N P v .best st := by
  obtain ⟨p, hp, cands, hc, hsel⟩ := bgp_parts h hst
  obtain ⟨b, hb, hbn, hbc, hkeep⟩ := hsrc
  have hbU : b ∈ P.u u := (Every.ofKeeps (hY u).1).2.2.1 b hb (by simp [InBlock, hbn, block_dst])
  have hed := ok_edge h he
  simp only [edgeB] at hed
  rw [Array.getElem?_eq_getElem u.isLt, Array.getElem?_eq_getElem v.isLt] at hed
  simp only [Bool.and_eq_true, Array.any_eq_true', Array.all_eq_true', beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at hed
  obtain ⟨_, l, hl, ⟨⟨hls, hap⟩, hall⟩⟩ := hed
  have hsend : sendsB N.routers[u.val] N.routers[v.val] l (P.nh v) b = true := by
    rcases hall b hbU with (h1 | h1) | h1
    · rw [hbn, block_dst] at h1; cases h1
    · rw [hbc] at h1; cases h1
    · exact h1
  unfold sendsB at hsend
  split at hsend
  · rename_i e hex
    split at hsend
    · rename_i z hz
      simp only [Bool.and_eq_true, beq_iff_eq] at hsend
      obtain ⟨hzn, hnh⟩ := hsend
      have hbgu := (facts h u).bgp
      unfold bgpOkB at hbgu
      split at hbgu
      · cases hbgu
      · rename_i pu hpu
        simp only [Bool.and_eq_true] at hbgu
        have hk : N.routers[l.sender]? = some N.routers[u] := by
          rw [hls]; exact Array.getElem?_eq_getElem u.isLt
        obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
        have hsu : N.states Y l.sender = Y u := by rw [hls]; exact states_self Y u
        rw [hsu] at hxs
        have hex' := exports_mem' hxs hpu (by simpa using hap) hb
          (hkeep.imp id fun hs => ⟨hbgu.1.1.1.1.1, hs⟩) hex
        have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
          rw [states_index h]
          unfold resolvedIn
          split
          · rename_i ip hip
            rw [hip] at hnh
            simp only [Array.contains_iff_mem] at hnh
            simp [hown ip hnh]
          · rfl
        obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs (by rw [hsu]; exact hxs) e
          hex' z hz hres
        exact best_concl h hY hst hp hc hsel hy ((congrArg Prod.fst hyk).trans hzn)
    · cases hsend
  · cases hsend

/-! ## The CB-graph -/

theorem mem_roots {r : Root N.size Idx} (hr : r ∈ roots N P) :
    (∃ h : P.origin < N.size, r = { router := ⟨P.origin, h⟩, own := [.dstMain], concl := .best }) ∨
    (∃ h : P.origin < N.size, r = { router := ⟨P.origin, h⟩, own := [], concl := .dstMain }) ∨
    r.own = [] ∧ r.concl = .conn := by
  unfold roots at hr
  rcases List.mem_append.mp hr with hr | hr
  · split at hr
    · rename_i h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Or.inl ⟨h, rfl⟩
      · exact Or.inr (Or.inl ⟨h, rfl⟩)
    · cases hr
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)

theorem mem_edges {e : Edge N.size Idx} (he : e ∈ edges N P) :
    (e.src.val, e.dst.val) ∈ P.edges ∧ e.prem = .best ∧ e.own = [.conn] ∧ e.concl = .best := by
  unfold edges at he
  obtain ⟨⟨u, v⟩, hm, hf⟩ := List.mem_filterMap.mp he
  by_cases hh : u < N.size ∧ v < N.size
  · simp only [hh, and_self, dite_true, Option.some.injEq] at hf
    subst hf
    exact ⟨Array.mem_toList_iff.mp hm, rfl, rfl, rfl⟩
  · simp [hh] at hf

/-- **The CB-graph.** -/
def graph (h : allOk N P = true) : SystemCBGraph N.system (Quiet N) Idx {} where
  Inv := Inv N P
  Q := Q N P
  roots := roots N P
  edges := edges N P
  edge_ne e he := by
    obtain ⟨hm, _⟩ := mem_edges he
    have := ok_edge h hm
    simp only [edgeB] at this
    rw [Array.getElem?_eq_getElem e.src.isLt, Array.getElem?_eq_getElem e.dst.isLt] at this
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    exact fun heq => this.1 (congrArg Fin.val heq)
  inv_empty v := ⟨keepsBlock_empty, by simp [AllFwd, RouterState.routes, Every], by simp⟩
  inv_update v Y x hx hY := by
    obtain ⟨st, hst, heq⟩ := upd (Y := Y) h hx
    have := inv_step h hY hst
    rw [← heq] at this
    exact this
  root_update r hr Y x hx hY hown := by
    obtain ⟨st, hst, heq⟩ := upd (Y := Y) h hx
    rw [show N.system.update r.router Y x = st from heq]
    rcases mem_roots hr with ⟨ho, rfl⟩ | ⟨ho, rfl⟩ | ⟨_, hc⟩
    · exact root_best h hY rfl hst (hown .dstMain (by simp))
    · exact root_dstMain h rfl hst
    · rw [hc]; exact root_conn h hY hst
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨st, hst, heq⟩ := upd (Y := Y) h hx
    rw [show N.system.update e.dst Y x = st from heq]
    obtain ⟨hm, hp, ho, hc⟩ := mem_edges he
    rw [hc]
    rw [hp] at hsrc
    exact edge_best h hm hY hst hsrc (hown .conn (by simp [ho]))

theorem valleyFree_of_B {N : Network} {i : Fin N.size} {r : Route} (h : valleyFreeB N i r = true) :
    FatTree.ValleyFree N i r := by
  unfold valleyFreeB at h
  split at h
  · rename_i l hl
    refine ⟨l, hl, ?_⟩
    simp only [upThenDownB, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨k, _, h1, h2⟩ := h
    exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩
  · cases h

/-- **The requirement is eventually stable**, for a network and plan that pass the checks. -/
theorem valley_free_of_ok (h : allOk N P = true) :
    N.system.EventuallyStable (Quiet N) N.init (ValleyFree.Requirement N) := by
  refine (graph h).eventuallyStable (X := N.init) (fun v => (graph h).inv_empty v) (targets N)
    ?_ _ ?_
  · intro f hf
    have := connected_of_chainsOk (F := []) (ok_chains h f hf) [] (Nat.le_refl _) (by simp)
    simp only [avoiding_nil] at this
    exact this
  · intro Y hY hQ i
    refine ⟨?_, ?_⟩
    · obtain ⟨b, hb, hbn, _⟩ := hQ (i, .best) (by simp [targets])
      exact ⟨b, hb, hbn⟩
    · intro r ⟨hr, hrn⟩
      have hin : block r.network = true := by simp [hrn, block_dst]
      have hrU : r ∈ P.u i := (Every.ofKeeps (hY i).1).2.2.1 r hr hin
      exact valleyFree_of_B ((facts h i).vf r hrU hin)

end FatTree.Trial
