import experiments.fattree.runs.trial.Checks

/-!
# The CB-graph of the fat tree

Two converged predicates per router (`Ix`): `conn`, its connected routes resolve the
next hops of its sessions and its own routes for the destination are in its main RIB; `sel`,
it selects a route for the destination that it sends on. The invariant keeps the routes for the
destination among `U` and every route usable for forwarding.
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph LeanBatfish.Reasoning

inductive Ix | conn | sel
  deriving DecidableEq, Repr

def Inv (i : Fin network.size) (x : RouterState) : Prop :=
  KeepsBlock blk (U i.val) x ∧ AllFwd x

def Qconn (i : Fin network.size) (x : RouterState) : Prop :=
  (∀ l ∈ network.routers[i].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  ∀ c ∈ network.routers[i].base, blk c.network = true → c ∈ x.main

def Qsel (i : Fin network.size) (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧
    ((Rib.ofRoutes x.main).isActive r ||
      (network.routers[i].config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self)) = true ∧
    (r.nonRouting = false → 20 ≤ r.admin)

def Q (i : Fin network.size) : Ix → RouterState → Prop
  | .conn => Qconn i
  | .sel => Qsel i

def rootList : List (Root network.size Ix) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := .conn }) ++
  ((List.finRange network.size).filter origChk).map fun v =>
    { router := v, own := [.conn], concl := .sel }

def edgeList : List (Edge network.size Ix) :=
  (List.finRange network.size).flatMap fun u =>
    ((List.finRange network.size).filter fun v => edgeChk u v).map fun v =>
      { src := u, prem := .sel, dst := v, own := [.conn], concl := .sel }

/-! ## Facts about every router -/

structure RouterFacts (i : Fin network.size) : Prop where
  index : network.routers[i].index = i.val
  bgp : network.routers[i].bgp.isSome = true
  fwd : fwdRouterB network.routers[i] = true
  block : network.blockRouterCheck blk U (fun _ _ => #[]) network.routers[i] = true
  keepsAdmin : network.routers[i].config.keepsAdmin = true
  ann : network.routers[i].announcements.isEmpty = true
  agg : (match network.routers[i].bgp with
    | some p => p.aggregates.isEmpty
    | none => true) = true
  ext : network.routers[i].externalPeers.isEmpty = true
  linkAdmin : network.routers[i].bgpLinks.all (fun l =>
    decide (20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))) = true
  linkConn : network.routers[i].bgpLinks.all (fun l => network.routers[i].base.any fun c =>
    !c.nonRouting && c.network == Prefix.make l.session.remoteIp c.network.len) = true
  baseNr : network.routers[i].base.all (fun c => !blk c.network || !c.nonRouting) = true
  connDst : (U i).all (fun y => !blk y.network || y.nonRouting ||
    network.routers[i].base.all fun c => !blk c.network || y == c) = true
  vf : (U i).all (fun r => !blk r.network || vfB i r) = true

theorem facts (i : Fin network.size) : RouterFacts i := by
  have := routerChk_all i
  simp only [routerChk, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩ := this
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

theorem states_val (Y : Fin network.size → RouterState) (i : Fin network.size) :
    network.states Y i.val = Y i := by
  simp [Network.states]

theorem states_inv {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact ⟨keepsBlock_empty, by simp [AllFwd, RouterState.routes, Every]⟩

theorem inv_empty' (i : Fin network.size) : Inv i {} :=
  ⟨keepsBlock_empty, by simp [AllFwd, RouterState.routes, Every]⟩

/-- An update with no input is the router's step. -/
theorem stepOf (i : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, network.routers[i].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update i Y #[] = st :=
  update_ok network stepCheck_ok i Y #[] (by simp)

/-- What an update keeps: the block and usable routes. -/
theorem step_inv {i : Fin network.size} {Y : Fin network.size → RouterState} {st : RouterState}
    (hY : ∀ w, Inv w (Y w))
    (h : network.routers[i].step network.routers (network.states Y) #[] = .ok st) : Inv i st := by
  have F := facts i
  refine ⟨?_, ?_⟩
  · have := step_block (input := #[]) h F.block (by rw [F.index]; exact (states_inv hY _).1)
      (by simp) (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
      (fun l _ => (states_inv hY _).1)
    rwa [F.index] at this
  · exact step_fwd h F.fwd (fun k => (states_inv hY k).2) (by simp)


theorem bgp_some (i : Fin network.size) : ∃ p, network.routers[i].bgp = some p :=
  Option.isSome_iff_exists.mp (facts i).bgp

/-- The selected BGP routes that are routing routes have at least eBGP's distance. -/
theorem best_admin {i : Fin network.size} {Y : Fin network.size → RouterState} {st : RouterState}
    (h : network.routers[i].step network.routers (network.states Y) #[] = .ok st) :
    ∀ w ∈ st.bgpBest, w.nonRouting = false → 20 ≤ w.admin := by
  have F := facts i
  obtain ⟨p, hp⟩ := bgp_some i
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  intro w hw hnr
  have h2 := congrArg Prod.snd hsel
  simp only at h2
  rw [h2] at hw
  have hwc := mem_selectBgp (Or.inr hw)
  have hagg := F.agg
  rw [hp] at hagg
  refine bgpCandidates_admin hcands F.keepsAdmin (by simpa using F.ann) (by simpa using hagg)
    ?_ ?_ w hwc hnr
  · intro e he
    have := F.ext
    simp only [Array.isEmpty_iff] at this
    rw [this] at he; simp at he
  · intro l hl
    have := Array.all_eq_true'.mp F.linkAdmin l hl
    simpa using this

theorem mem_U_of_best {i : Fin network.size} {x : RouterState} (h : KeepsBlock blk (U i.val) x)
    {r : Route} (hr : r ∈ x.bgpBest) (hn : r.network = FatTree.dst) : r ∈ U i.val :=
  (Every.ofKeeps h).2.2.1 r hr (by simp [InBlock, blk, hn])

theorem mem_U_of_main {i : Fin network.size} {x : RouterState} (h : KeepsBlock blk (U i.val) x)
    {r : Route} (hr : r ∈ x.main) (hn : blk r.network = true) : r ∈ U i.val :=
  (Every.ofKeeps h).1 r hr hn

/-! ## The CB-roots -/

theorem root_conn (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) : Qconn i (network.system.update i Y #[]) := by
  have F := facts i
  obtain ⟨st, hstep, hupd⟩ := stepOf i Y
  rw [hupd]
  have hinv := step_inv hY hstep
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain0⟩ := step_parts hstep
  obtain ⟨rs, hmain, hbase⟩ : ∃ rs, st.main = mainRib rs ∧ ∀ c ∈ network.routers[i].base, c ∈ rs :=
    ⟨_, hmain0, fun c hc => by repeat (first | exact hc | apply Array.mem_append_left)⟩
  have hfwd := hinv.2.tables.1
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨c, hc, hcok⟩ := Array.any_eq_true'.mp (Array.all_eq_true'.mp F.linkConn l hl)
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcok
    obtain ⟨hcnr, hcnet⟩ := hcok
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := c.network)
      ⟨c, hbase c hc, rfl, hcnr⟩
    rw [hmain]
    refine resolvable_mainRib hy ?_ c.network.len.isLt (by rw [hyn]; exact hcnet)
    exact hfwd y (by rw [hmain]; exact hy)
  · intro c hc hcb
    have hcnr : c.nonRouting = false := by
      have := Array.all_eq_true'.mp F.baseNr c hc
      simpa [hcb] using this
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := c.network)
      ⟨c, hbase c hc, rfl, hcnr⟩
    have hy' : y ∈ st.main := by rw [hmain]; exact hy
    have hyU := mem_U_of_main hinv.1 hy' (by rw [hyn]; exact hcb)
    have := Array.all_eq_true'.mp F.connDst y hyU
    simp only [hyn, hcb, nonRouting_of_mem_mainRib hy, Bool.not_true, Bool.false_or,
      Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    have hyc := this c hc
    simp only [hcb] at hyc
    rcases hyc with h | h
    · cases h
    · rw [← h]; exact hy'

theorem root_sel (i : Fin network.size) (hi : origChk i = true) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) (hown : Qconn i (Y i)) : Qsel i (network.system.update i Y #[]) := by
  have F := facts i
  obtain ⟨st, hstep, hupd⟩ := stepOf i Y
  rw [hupd]
  have hinv := step_inv hY hstep
  obtain ⟨p, hp⟩ := bgp_some i
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hstep
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  simp only [origChk, hp, Bool.and_eq_true] at hi
  obtain ⟨horig, hself⟩ := hi
  obtain ⟨⟨name, mech⟩, hnm, hpolc⟩ := List.any_eq_true.mp horig
  split at hpolc
  · rename_i pol hpol
    obtain ⟨c, hc, hcok⟩ := Array.any_eq_true'.mp hpolc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcok
    obtain ⟨⟨hcb, _⟩, hred⟩ := hcok
    split at hred
    · rename_i y hy
      have hcm : c ∈ (network.states Y network.routers[i].index).main := by
        rw [F.index, states_val]; exact hown.2 c hc hcb
      obtain ⟨y', hy', hy'n⟩ := bgpCandidates_originated hcands hnm hpol hcm hy
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (network.states Y network.routers[i].index).main)
        (old := (network.states Y network.routers[i].index).bgp) hy'
      have h2 := congrArg Prod.snd hsel
      simp only at h2
      have hb' : b ∈ st.bgpBest := by rw [h2]; exact hb
      have hbn' : b.network = FatTree.dst := by
        rw [hbn, hy'n, redistribute_network hy]; simpa [blk] using hcb
      have hbU := mem_U_of_best hinv.1 hb' hbn'
      have hadm := best_admin hstep b hb'
      refine ⟨b, hb', hbn', ?_, hadm⟩
      have := Array.all_eq_true'.mp hself b hbU
      have hcand : candOK b = true := by
        unfold candOK
        cases hnr : b.nonRouting
        · simp [hadm hnr]
        · rfl
      simp only [hbn', blk, beq_self_eq_true, Bool.not_true, Bool.false_or, hcand] at this
      rw [this, Bool.or_true]
    · cases hred
  · cases hpolc


/-! ## The CB-edges -/

theorem edge_sel (u v : Fin network.size) (hchk : edgeChk u v = true)
    (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w)) (hsrc : Qsel u (Y u))
    (hown : Qconn v (Y v)) : Qsel v (network.system.update v Y #[]) := by
  have F := facts v
  obtain ⟨st, hstep, hupd⟩ := stepOf v Y
  rw [hupd]
  have hinv := step_inv hY hstep
  simp only [edgeChk, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨_, hbase⟩, hnr⟩, hmp⟩, hany⟩ := hchk
  obtain ⟨l, hl, hlok⟩ := Array.any_eq_true'.mp hany
  obtain ⟨p, hp⟩ := bgp_some v
  obtain ⟨pu, hpu⟩ := bgp_some u
  rw [hp] at hmp
  simp only [Bool.not_eq_true'] at hmp
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hstep
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  -- The route `u` selects is sent to `v` and accepted.
  obtain ⟨x, hx, hxn, hxkeep, hxadm⟩ := hsrc
  have hxU := mem_U_of_best (hY u).1 hx hxn
  simp only [linkOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hlok
  obtain ⟨⟨hls, hap⟩, hall⟩ := hlok
  have hxok := Array.all_eq_true'.mp hall x hxU
  have hcand : candOK x = true := by
    unfold candOK
    cases hnr : x.nonRouting
    · simp [hxadm hnr]
    · rfl
  simp only [hxn, blk, beq_self_eq_true, Bool.not_true, Bool.false_or, hcand] at hxok
  split at hxok
  · rename_i e he
    split at hxok
    · rename_i z hz
      simp only [beq_iff_eq] at hxok
      have hk : network.routers[l.sender]? = some network.routers[u] := by
        rw [hls]; simp
      obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
      have hsu : network.states Y l.sender = Y u := by rw [hls]; exact states_val Y u
      rw [hsu] at hxs
      have hex := exports_mem' hxs hpu hap hx hxkeep he
      have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[v].index).main) z
          = true := by
        rw [F.index, states_val]
        unfold resolvedIn
        rw [hxok]
        simp [hown.1 l hl]
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs (by rw [hsu]; exact hxs)
        e hex z hz hres
      have hyn : y.network = FatTree.dst := by
        have := congrArg Prod.fst hyk
        simp only [sourceKey] at this
        rw [this, (importRoute_network hz).1, (exportRoute_network he).1, hxn]
      -- `v` selects a route for the destination.
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (network.states Y network.routers[v].index).main)
        (old := (network.states Y network.routers[v].index).bgp) hy
      have h2 := congrArg Prod.snd hsel
      simp only at h2
      have hb' : b ∈ st.bgpBest := by rw [h2]; exact hb
      have hbn' : b.network = FatTree.dst := hbn.trans hyn
      have hbU := mem_U_of_best hinv.1 hb' hbn'
      have hbnr : b.nonRouting = false := by
        have := Array.all_eq_true'.mp hnr b hbU
        simpa [hbn', blk] using this
      -- It is in the main RIB, where the only routes for the destination are BGP's best.
      obtain ⟨others, hoth, hmain⟩ := step_main_block hstep F.block hbase
        (by rw [F.index]; exact (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
        (fun l _ => (states_inv hY _).1)
      simp only [hp, exposed, hmp, Bool.not_false, if_true] at hmain
      obtain ⟨w, hw, hwn⟩ := mainRib_nonempty (p := FatTree.dst)
        ⟨b, Array.mem_append_right others ((Array.mem_filter (p := fun x : Route => !x.nonRouting) (xs := st.bgpBest)).mpr ⟨hb', by simp [hbnr]⟩), hbn', hbnr⟩
      have hwrs := mem_mainRib hw
      rcases Array.mem_append.mp hwrs with hwo | hwf
      · exact absurd (by simp [InBlock, blk, hwn]) (hoth w hwo)
      · have hwb := (Array.mem_filter.mp hwf).1
        refine ⟨w, hwb, hwn, ?_, best_admin hstep w hwb⟩
        rw [hmain, isActive_mainRib hw, Bool.true_or]
    · simp at hxok
  · simp at hxok

end FatTree.Guarded.K4.Proof
