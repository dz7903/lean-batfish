import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph of the fat tree with 12 pods under `guarded`

The invariant, the converged predicates and the verification conditions of the CB-graph
(`SystemCBGraph`) that proves `valley_free_despite_failures`.
-/

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph LeanBatfish.Reasoning

attribute [local irreducible] FatTree.Guarded.K12.network

/-! ## Facts from the checks -/

theorem getElem_eq_getD {α : Type} [Inhabited α] (a : Array α) (i : Fin a.size) :
    a[i] = a.getD i.val default := by
  simp [Array.getD, i.isLt]

/-- Router `v`. -/
abbrev R (v : Fin network.size) : Router := network.routers.getD v.val default

theorem R_mem (v : Fin network.size) : R v ∈ network.routers := by
  simp only [R, Array.getD, v.isLt, ↓reduceDIte]
  exact Array.getElem_mem _

theorem index_eq (i : Fin network.size) : (R i).index = i.val := by
  have := chk_index
  simp only [List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies] at this
  exact this i

theorem block_ok (i : Fin network.size) : network.blockRouterCheck blk U menu (R i) = true := by
  have := chk_block
  simp only [Array.all_eq_true'] at this
  exact this _ (R_mem i)

theorem fwd_ok (i : Fin network.size) : fwdRouterB (R i) = true := by
  have := chk_fwd
  simp only [Array.all_eq_true'] at this
  exact this _ (R_mem i)

theorem cfg_ok (i : Fin network.size) : (R i).config.exportBgpFromBgpRib = true ∧
    ∃ p, (R i).bgp = some p ∧ (Bgp.ribSettings p).multipath = false := by
  have := chk_cfg
  simp only [Array.all_eq_true'] at this
  have h := this _ (R_mem i)
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  revert h
  cases (R i).bgp with
  | none => simp
  | some p => simp


theorem states_fin {Y : Fin network.size → RouterState} (i : Fin network.size) :
    network.states Y i.val = Y i := by
  simp [Network.states, i.isLt]

/-! ## The invariant -/

/-- The invariant: what the router holds for the destination is among `U`, and every route it
holds is usable for forwarding. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlock blk (U v.val) x ∧ AllFwd x

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, RouterState.routes, Every]

theorem inv_empty (v : Fin network.size) : Inv v {} := ⟨keepsBlock_empty, allFwd_empty⟩

theorem states_inv {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · rename_i h; exact hY ⟨k, h⟩
  · exact ⟨keepsBlock_empty, allFwd_empty⟩

/-- Updates succeed. -/
theorem upd (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Quiet network v x) :
    ∃ st, (R v).step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st := by
  have hx' : x = #[] := hx
  subst hx'
  obtain ⟨st, h1, h2⟩ := update_ok network chk_step v Y #[] (by simp)
  rw [getElem_eq_getD] at h1
  exact ⟨st, h1, h2⟩

theorem inv_step {v : Fin network.size} {Y : Fin network.size → RouterState} {x : Input}
    (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (h : (R v).step network.routers (network.states Y) x = .ok st) : Inv v st := by
  have hx' : x = #[] := hx
  subst hx'
  refine ⟨?_, ?_⟩
  · have := step_block h (block_ok v) (states_inv hY _).1 (by simp)
      (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
      (fun l _ => (states_inv hY _).1)
    rwa [index_eq] at this
  · exact step_fwd h (fwd_ok v) (fun k => (states_inv hY k).2) (by simp)

theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  obtain ⟨st, h, he⟩ := upd v Y x hx
  rw [he]
  exact inv_step hx hY h

/-! ## Valley-freedom -/

theorem upThenDown_of {l : List Nat} (h : upDownB l = true) : UpThenDown l := by
  simp only [upDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem valleyFree_of {i : Fin network.size} {r : Route} (h : vfB i r = true) :
    ValleyFree network i r := by
  unfold vfB at h
  split at h
  · rename_i l hl; exact ⟨l, hl, upThenDown_of h⟩
  · cases h

theorem mem_U_of_selects {v : Fin network.size} {x : RouterState} (hx : Inv v x) {r : Route}
    (hr : r ∈ x.bgpBest) (hn : r.network = dst) : r ∈ U v.val :=
  hx.1.1 r (by simp [hr]) (by simp [InBlock, blk, hn])

theorem valleyFree_of_inv {v : Fin network.size} {x : RouterState} (hx : Inv v x) {r : Route}
    (hr : Selects x r) : ValleyFree network v r := by
  have hU := mem_U_of_selects hx hr.1 hr.2
  have := chk_vf
  simp only [List.all_eq_true, List.mem_finRange, Array.all_eq_true', Bool.or_eq_true,
    Bool.not_eq_true', true_implies] at this
  rcases this v r hU with h | h
  · simp [blk, hr.2] at h
  · exact valleyFree_of h

/-! ## The converged predicates -/

/-- `conn`: the main RIB has a route for each of the router's own networks; `route`: the router
selects a route for the destination that it sends on (active in its main RIB, or, at the
origin, originated). -/
def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn, x => ∃ rs, x.main = mainRib rs ∧
      ∀ c ∈ connOf v.val, ∃ y ∈ mainRib rs, y.network = c.network
  | .route, x => ∃ b ∈ x.bgpBest, b.network = dst ∧
      (if v.val = origin then b.nonRouting = true else (Rib.ofRoutes x.main).isActive b = true)

theorem mainRib_nonRouting {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_bestBy hy)).2
  simpa using this

theorem keeps_main {U' : Array Route} {x : RouterState} (h : KeepsBlock blk U' x) :
    Every (Fits blk U') x.main := fun y hy => h.1 y (by simp [hy])

theorem keeps_best {U' : Array Route} {x : RouterState} (h : KeepsBlock blk U' x) :
    Every (Fits blk U') x.bgpBest := fun y hy => h.1 y (by simp [hy])

/-! ## The CB-roots -/

theorem conn_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Quiet network v x) : Q v .conn (network.system.update v Y x) := by
  obtain ⟨st, h, he⟩ := upd v Y x hx
  rw [he]
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  refine ⟨_, hmain, fun c hc => ?_⟩
  simp only [connOf, Array.mem_filter, Bool.not_eq_true'] at hc
  refine mainRib_nonempty ⟨c, ?_, rfl, hc.2⟩
  repeat apply Array.mem_append_left
  exact hc.1

theorem originOk_spec :
    (R originFin).announcements = #[] ∧
    (∃ p, (R originFin).bgp = some p ∧ p.aggregates = #[]) ∧
    (∀ y ∈ U origin, blk y.network = true → y.nonRouting = true →
      y.bgp.map (·.receivedFrom) = some .self) ∧
    (∀ y ∈ U origin, blk y.network = true → y.nonRouting = false → origOk y = true) ∧
    noImportOrigin = true := by
  have := chk_origin
  simp only [originOk, Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true', Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
  refine ⟨h1, ?_, ?_, ?_, h5⟩
  · revert h2
    show (match (R originFin).bgp with | some p => p.aggregates.isEmpty | none => false) = true → _
    cases (R originFin).bgp with
    | none => simp
    | some p => simp
  · intro y hy hb hn
    rcases h3 y hy with (h | h) | h
    · rw [hb] at h; cases h
    · rw [hn] at h; cases h
    · exact h
  · intro y hy hb hn
    rcases h4 y hy with (h | h) | h
    · rw [hb] at h; cases h
    · rw [hn] at h; cases h
    · exact h

theorem origOk_spec {y : Route} (h : origOk y = true) :
    ∃ p, (R originFin).bgp = some p ∧ ∃ name mech, (name, mech) ∈ bgpOrigination (R originFin).config p ∧
      ∃ pol, name.bind (R originFin).config.routingPolicies.find? = some pol ∧
      ∃ z, Bgp.redistribute (R originFin).config p pol mech y = .ok (some z) ∧ z.network = dst := by
  unfold origOk at h
  revert h
  show (match (R originFin).bgp with
    | some p => (bgpOrigination (R originFin).config p).any fun (name, mech) =>
      match name.bind (R originFin).config.routingPolicies.find? with
      | some pol =>
        match Bgp.redistribute (R originFin).config p pol mech y with
        | .ok (some z) => z.network == dst
        | _ => false
      | none => false
    | none => false) = true → _
  cases hp : (R originFin).bgp with
  | none => simp
  | some p =>
    intro h
    simp only [List.any_eq_true] at h
    obtain ⟨⟨name, mech⟩, hm, h⟩ := h
    refine ⟨p, rfl, name, mech, hm, ?_⟩
    revert h
    cases hpol : name.bind (R originFin).config.routingPolicies.find? with
    | none => simp
    | some pol =>
      intro h
      refine ⟨pol, rfl, ?_⟩
      revert h
      cases hr : Bgp.redistribute (R originFin).config p pol mech y with
      | error e => intro h; dsimp only at h; rw [hr] at h; cases h
      | ok o =>
        cases o with
        | none => intro h; dsimp only at h; rw [hr] at h; cases h
        | some z => intro h; dsimp only at h; rw [hr] at h; exact ⟨z, rfl, by simpa using h⟩


theorem noImportOrigin_spec (h : noImportOrigin = true) {l : BgpLink} (hl : l ∈ (R originFin).bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) :
    l.session.reverse.additionalPaths = false ∧
    (∀ g ∈ l.session.reverse.localEnd.peer.generatedRoutes, outsideB blk g.network = true) ∧
    ∀ x ∈ U l.sender, blk x.network = true →
      noImp (R originFin).config l.session (Bgp.exportRoute k.config l.session.reverse x) = true ∧
      (x.isBgpRoute = false → noImp (R originFin).config l.session
        (Bgp.exportMainRibRoute k.config l.session.reverse x (genAttr k)) = true) := by
  unfold noImportOrigin at h
  simp only [Array.all_eq_true'] at h
  have h := h l hl
  rw [hk] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun g hg => by simpa [outsideB] using h2 g hg, fun x hx hb => ?_⟩
  rcases h3 x hx with h | ⟨h, h'⟩
  · rw [hb] at h; cases h
  · refine ⟨h, fun hx' => ?_⟩
    rcases h' with h' | h'
    · rw [hx'] at h'; cases h'
    · exact h'

theorem noImp_false {c : Configuration} {s : Bgp.Session} {e : EvalM (Option Route)}
    (h : noImp c s e = true) {x y : Route} (he : e = .ok (some x))
    (hi : Bgp.importRoute c s x = .ok (some y)) (hy : blk y.network = true) : False := by
  subst he
  simp only [noImp, hi] at h
  rw [hy] at h
  cases h

/-- At the origin, what the BGP RIB selects for the destination was originated. -/
theorem origin_nonRouting {Y : Fin network.size → RouterState} {x : Input}
    (hx : Quiet network originFin x) (hY : ∀ w, Inv w (Y w)) {p : BgpProcess}
    (hp : (R originFin).bgp = some p) {cands : Array Route}
    (hc : (R originFin).bgpCandidates network.routers p (network.states Y)
      (network.states Y (R originFin).index)
      (Rib.ofRoutes (network.states Y (R originFin).index).main) x = .ok cands)
    {b : Route} (hb : b ∈ cands) (hbn : b.network = dst) : b.nonRouting = true := by
  obtain ⟨hann, ⟨p', hp', hagg⟩, _, _, hnoimp⟩ := originOk_spec
  rw [hp] at hp'
  cases hp'
  have hx' : x = #[] := hx
  rcases bgpCandidates_from hc hb with ⟨pol, mech, x, _, hred⟩ | ⟨a, ha, _⟩ |
      ⟨l, hl, k, hk, xs, hxs, x', hx', himp⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
  · exact redistribute_nonRouting hred
  · rw [hann] at ha; simp at ha
  · exfalso
    obtain ⟨hadd, hgen, hchk⟩ := noImportOrigin_spec hnoimp hl hk
    have hxn : x'.network = dst := by rw [← (importRoute_network himp).1]; exact hbn
    have hks := (states_inv hY l.sender).1
    obtain ⟨x'', hx''U, hx''in, hexp⟩ := exports_inBlock hxs (keeps_best hks) (keeps_main hks)
      hadd hgen hx' (by simp [InBlock, blk, hxn])
    have hbb : blk b.network = true := by simp [blk, hbn]
    rcases hexp with hexp | ⟨hbgp, hexp⟩
    · exact noImp_false (hchk x'' hx''U hx''in).1 hexp himp hbb
    · exact noImp_false ((hchk x'' hx''U hx''in).2 hbgp) hexp himp hbb
  · subst hx'; simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys b hy
    rw [hagg] at ha; simp at ha

theorem origin_update (Y : Fin network.size → RouterState) (x : Input)
    (hx : Quiet network originFin x) (hY : ∀ w, Inv w (Y w))
    (hown : Q originFin .conn (Y originFin)) :
    Q originFin .route (network.system.update originFin Y x) := by
  -- The origin's main RIB has a route for the destination, which it redistributes.
  have hc0 := chk_originConn
  simp only [Array.any_eq_true, beq_iff_eq] at hc0
  obtain ⟨i, hi, hc0⟩ := hc0
  obtain ⟨rs, hrs, hcov⟩ := hown
  obtain ⟨y, hy, hyn⟩ := hcov _ (Array.getElem_mem hi)
  rw [hc0] at hyn
  have hyU : y ∈ U origin := (hY originFin).1.1 y (by simp [hrs, hy]) (by simp [InBlock, blk, hyn])
  obtain ⟨_, _, _, horig, _⟩ := originOk_spec
  obtain ⟨p, hp, name, mech, hm, pol, hpol, z, hred, hzn⟩ :=
    origOk_spec (horig y hyU (by simp [blk, hyn]) (mainRib_nonRouting hy))
  -- The update.
  obtain ⟨st, h, he⟩ := upd originFin Y x hx
  rw [he]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hold : network.states Y (R originFin).index = Y originFin := by
    rw [index_eq]; exact states_fin originFin
  have hyold : y ∈ (network.states Y (R originFin).index).main := by rw [hold, hrs]; exact hy
  obtain ⟨c, hc', hcn⟩ := bgpCandidates_originated hc hm hpol hyold hred
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y (R originFin).index).main)
    (old := (network.states Y (R originFin).index).bgp) hc'
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (network.states Y (R originFin).index).main)
      (network.states Y (R originFin).index).bgp cands).2 := congrArg Prod.snd hsel
  rw [hcn, hzn] at hbn
  refine ⟨b, hbest ▸ hb, hbn, ?_⟩
  simp only [originFin, ↓reduceIte]
  exact origin_nonRouting hx hY hp hc (mem_selectBgp (Or.inr hb)) hbn


/-! ## The CB-edges -/

theorem edgeOk_spec {u v : Fin network.size} (h : edgeOk u.val v.val = true) :
    u ≠ v ∧ v.val ≠ origin ∧ (R v).base.all (outsideB blk ·.network) = true ∧
    (∀ b ∈ U v.val, blk b.network = true → b.nonRouting = false) ∧
    ∃ l ∈ (R v).bgpLinks, l.sender = u.val ∧ l.session.reverse.additionalPaths = false ∧
      (R u).bgp.isSome = true ∧ ∀ b ∈ U u.val, blk b.network = true →
        (u.val = origin ∧ b.nonRouting = false) ∨ passB v.val l (R u) b = true := by
  unfold edgeOk at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Array.all_eq_true', Bool.or_eq_true,
    Bool.not_eq_true', Array.any_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨huv, hvo⟩, hbase⟩, hnr⟩, l, hl, ⟨⟨⟨hls, hadd⟩, hbgp⟩, hpass⟩⟩ := h
  refine ⟨fun e => huv (congrArg Fin.val e), hvo, ?_, ?_, l, hl, hls, hadd, hbgp, ?_⟩
  · simp only [Array.all_eq_true', outsideB]
    intro c hc
    simpa using hbase c hc
  · intro b hb hbb
    rcases hnr b hb with h | h
    · rw [hbb] at h; cases h
    · exact h
  · intro b hb hbb
    rcases hpass b hb with (h | h) | h
    · rw [hbb] at h; cases h
    · exact Or.inl h
    · exact Or.inr h

theorem passB_spec {v : Fin network.size} {l : BgpLink} {k : Router} {b : Route}
    (h : passB v.val l k b = true) :
    ∃ e, Bgp.exportRoute k.config l.session.reverse b = .ok (some e) ∧
    ∃ z, Bgp.importRoute (R v).config l.session e = .ok (some z) ∧ z.network = dst ∧
    ∃ nh, z.nextHop = .ip nh ∧ ∃ c ∈ connOf v.val, c.network = Prefix.make nh c.network.len := by
  unfold passB at h
  revert h
  cases hexp : Bgp.exportRoute k.config l.session.reverse b with
  | error _ => simp
  | ok o =>
    cases o with
    | none => simp
    | some e =>
      intro h
      dsimp only at h
      refine ⟨e, rfl, ?_⟩
      revert h
      cases himp : Bgp.importRoute (network.routers.getD v.val default).config l.session e with
      | error _ => simp
      | ok o =>
        cases o with
        | none => simp
        | some z =>
          intro h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          refine ⟨z, rfl, h.1, ?_⟩
          have h2 := h.2
          unfold nhOk at h2
          revert h2
          cases hz : z.nextHop with
          | ip nh =>
            intro h2
            simp only [Array.any_eq_true', beq_iff_eq] at h2
            obtain ⟨c, hc, hcn⟩ := h2
            exact ⟨nh, rfl, c, hc, hcn⟩
          | _ => simp

theorem exposed_single {st : Bgp.RibSettings} (h : st.multipath = false) (kept best : Array Route) :
    exposed st kept best = best := by
  simp [exposed, h]

theorem edge_update {u v : Fin network.size} (hok : edgeOk u.val v.val = true)
    (Y : Fin network.size → RouterState) (x : Input) (hx : Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) (hsrc : Q u .route (Y u)) (hown : Q v .conn (Y v)) :
    Q v .route (network.system.update v Y x) := by
  obtain ⟨_, hvo, hbase, hnr, l, hl, hls, hadd, hubgp, hpass⟩ := edgeOk_spec hok
  obtain ⟨b, hb, hbn, hact⟩ := hsrc
  have hbU := mem_U_of_selects (hY u) hb hbn
  have hbb : blk b.network = true := by simp [blk, hbn]
  obtain ⟨pu, hpu⟩ := Option.isSome_iff_exists.mp hubgp
  -- What `u` sends `v` from its route.
  have hact' : (Rib.ofRoutes (Y u).main).isActive b = true ∨
      ((R u).config.exportBgpFromBgpRib = true ∧ (b.bgp.map (·.receivedFrom)) = some .self) := by
    by_cases hu : u.val = origin
    · simp only [hu, ↓reduceIte] at hact
      right
      refine ⟨(cfg_ok u).1, originOk_spec.2.2.1 b (hu ▸ hbU) hbb hact⟩
    · simp only [hu, ↓reduceIte] at hact
      exact Or.inl hact
  have hpb : passB v.val l (R u) b = true := by
    rcases hpass b hbU hbb with ⟨hu, hn⟩ | h
    · simp only [hu, ↓reduceIte] at hact
      rw [hn] at hact; cases hact
    · exact h
  obtain ⟨e, hexp, z, himp, hzn, nh, hnh, c, hc, hcn⟩ := passB_spec hpb
  -- The update.
  obtain ⟨st, h, heq⟩ := upd v Y x hx
  rw [heq]
  obtain ⟨pv, hpv, hmp⟩ := (cfg_ok v).2
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hc', hsel⟩ := Router.bgpStep_cands hpv hbgp
  have hk : network.routers[l.sender]? = some (R u) := by
    rw [hls]; simp [R, Array.getD, u.isLt]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc' hl hk
  have hsu : network.states Y l.sender = Y u := by rw [hls]; exact states_fin u
  have hxs' := hxs
  rw [hsu] at hxs'
  have hemem : e ∈ xs := exports_mem' hxs' hpu hadd hb hact' hexp
  have hold : network.states Y (R v).index = Y v := by rw [index_eq]; exact states_fin v
  have hres : resolvedIn (Rib.ofRoutes (network.states Y (R v).index).main) z = true := by
    rw [hold]
    obtain ⟨rs, hrs, hcov⟩ := hown
    obtain ⟨w, hw, hwn⟩ := hcov c hc
    have hf : w.nonForwarding = false := (hY v).2.tables.1 w (by rw [hrs]; exact hw)
    have hr := resolvable_mainRib hw hf (ip := nh) (len := c.network.len.val) c.network.len.isLt
      (by rw [hwn]; exact hcn)
    unfold resolvedIn
    rw [hnh, hrs]
    simp [hr]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc').2 l hl (R u) hk xs hxs e hemem z himp hres
  have hyn : y.network = dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hzn]
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings pv)
    (main := Rib.ofRoutes (network.states Y (R v).index).main)
    (old := (network.states Y (R v).index).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings pv)
      (Rib.ofRoutes (network.states Y (R v).index).main)
      (network.states Y (R v).index).bgp cands).2 := congrArg Prod.snd hsel
  rw [hyn] at hb'n
  replace hb' : b' ∈ st.bgpBest := hbest ▸ hb'
  -- The route is active in the new main RIB.
  have hst := inv_step hx hY h
  have hb'nr : b'.nonRouting = false :=
    hnr b' (mem_U_of_selects hst hb' hb'n) (by simp [blk, hb'n])
  obtain ⟨others, hoth, hmain⟩ := step_main_block h (block_ok v) hbase
    (states_inv hY _).1 (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
  rw [hpv] at hmain
  simp only [exposed_single hmp] at hmain
  obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b', Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hb'nr]⟩), hb'n, hb'nr⟩
  have hy'best : y' ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib hy') with h' | h'
    · exact absurd (by simp [InBlock, blk, hy'n]) (hoth y' h')
    · exact (Array.mem_filter.mp h').1
  refine ⟨y', hy'best, hy'n, ?_⟩
  simp only [hvo, ↓reduceIte]
  rw [hmain]
  exact isActive_mainRib hy'


/-! ## The CB-graph -/

theorem edge_spec {e : Edge network.size Idx} (he : e ∈ edges) :
    e.prem = .route ∧ e.own = [.conn] ∧ e.concl = .route ∧ edgeOk e.src.val e.dst.val = true := by
  unfold edges at he
  rw [List.mem_filter] at he
  obtain ⟨he, hok⟩ := he
  refine ⟨?_, ?_, ?_, hok⟩ <;>
  · unfold allEdges at he
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at he
    obtain ⟨v, l, _, he⟩ := he
    split at he
    · simp only [Option.some.injEq] at he
      subst he
      rfl
    · cases he

theorem mem_roots {r : Root network.size Idx} (hr : r ∈ roots) :
    r = { router := originFin, own := [.conn], concl := .route } ∨
      (r.own = [] ∧ r.concl = .conn) := by
  unfold roots at hr
  rcases List.mem_cons.mp hr with h | h
  · exact Or.inl h
  · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
    exact Or.inr ⟨rfl, rfl⟩

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

/-- **The CB-graph.** -/
def G : SystemCBGraph network.system (Quiet network) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := (edgeOk_spec (edge_spec he).2.2.2).1
  inv_empty := inv_empty
  inv_update v Y x hx hY := inv_update v Y x hx hY
  root_update r hr Y x hx hY hown := by
    rcases mem_roots hr with rfl | ⟨_, hc⟩
    · exact origin_update Y x hx hY (hown .conn (by simp))
    · rw [hc]; exact conn_update r.router Y x hx
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨hp, ho, hc, hok⟩ := edge_spec he
    rw [hc]
    rw [hp] at hsrc
    exact edge_update hok Y x hx hY hsrc (hown .conn (by simp [ho]))

theorem chains_ok : ∀ f ∈ targets, chainsOk G.roots G.edges 5 f.1 f.2 (cert f) = true := by
  have := chk_chains
  simp only [List.all_eq_true] at this
  exact this

theorem requirement (Y : Fin network.size → RouterState) (hY : ∀ v, Inv v (Y v))
    (hQ : ∀ f ∈ targets, Q f.1 f.2 (Y f.1)) : ValleyFreeDespiteFailures.Requirement network Y := by
  refine ⟨fun i hi => ?_, fun i r hr => valleyFree_of_inv (hY i) hr⟩
  have hmem : (i, Idx.route) ∈ targets := by
    simp only [targets, edgeRouters, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      Prod.mk.injEq, and_true]
    exact ⟨i, by simpa [IsEdge] using hi, rfl⟩
  obtain ⟨b, hb, hbn, _⟩ := hQ _ hmem
  exact ⟨b, hb, hbn⟩

theorem link_ne {i j : Fin network.size} (h : Link network i j) : i ≠ j := by
  obtain ⟨l, hl, hs⟩ := h
  rw [getElem_eq_getD] at hl
  have := chk_noself
  simp only [List.all_eq_true, List.mem_finRange, Array.all_eq_true', bne_iff_ne, ne_eq,
    true_implies] at this
  intro hij
  subst hij
  exact this i l hl hs

end FatTree.Guarded.K12.Proof
