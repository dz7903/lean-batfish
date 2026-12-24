import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph, for any network that passes the checks

`Facts N o` unpacks `checksB N o = true`. From it, `cbGraph` is a `SystemCBGraph` of
`N.system` with the invariant `KeepsBlock blk (U v)` and the predicates `Q`, and
`valley_free_of` concludes with `SystemCBGraph.eventuallyStable`.
-/

namespace FatTree.Guarded.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

variable {N : Network} {o : Fin N.size}

theorem allFin {p : Fin N.size → Bool} (h : (List.finRange N.size).all p = true)
    (v : Fin N.size) : p v = true :=
  List.all_eq_true.mp h v (List.mem_finRange v)

/-- The checks, unpacked. -/
structure Facts (N : Network) (o : Fin N.size) : Prop where
  step : N.stepCheck = true
  block : ∀ v : Fin N.size, N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[v] = true
  router : ∀ v : Fin N.size, routerOkB N.routers[v] = true
  conn : ∀ v : Fin N.size, connOkB N.routers[v] = true
  index : ∀ v : Fin N.size, N.routers[v].index = v.val
  other : ∀ v : Fin N.size, v ≠ o → otherOkB N.routers[v] = true
  vf : ∀ v : Fin N.size, ∀ r ∈ U v.val, r.network = FatTree.dst → vfB N v r = true
  chains : ∀ v : Fin N.size, chainsOk (rootsOf N o) (edgesOf N o.val) 0 v .has
    (findChains (rootsOf N o) (edgesOf N o.val) 1 v .has) = true
  origin : originOkB N.routers[o] = true

theorem facts (h : checksB N o = true) : Facts N o := by
  simp only [checksB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hs, hb⟩, hr⟩, ho⟩ := h
  have hr' := allFin hr
  have hv : ∀ v : Fin N.size, _ := fun v => by
    have := hr' v
    simp only [routerChecksB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at this
    exact this
  refine ⟨hs, fun v => ?_, fun v => (hv v).1.1.1.1.1, fun v => (hv v).1.1.1.1.2,
    fun v => (hv v).1.1.1.2, fun v hne => ((hv v).1.1.2.resolve_left hne),
    fun v r hr hrn => ?_, fun v => (hv v).2, ho⟩
  · simp only [Array.all_eq_true'] at hb
    exact hb _ (Array.getElem_mem _)
  · have := (hv v).1.2
    simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      ne_eq] at this
    exact (this r hr).resolve_left (by simpa using hrn)

/-! ## Unpacking single checks -/

theorem routerOk_spec {r : Router} (h : routerOkB r = true) :
    ∃ p, r.bgp = some p ∧ r.config.keepsAdmin = true ∧ r.announcements = #[] ∧
      p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false ∧ r.externalPeers = #[] ∧
      ∀ l ∈ r.bgpLinks, 20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session) := by
  unfold routerOkB at h
  split at h
  · rename_i p hp
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true', Array.all_eq_true',
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨ha, hann⟩, hagg⟩, hm⟩, hext⟩, _⟩, _⟩, hl⟩ := h
    exact ⟨p, hp, ha, hann, hagg, hm, hext, hl⟩
  · cases h

theorem edgeOk_spec {net : Array Router} {r : Router} {l : BgpLink} {k : Router}
    (h : edgeOkB net r l = true) (hk : net[l.sender]? = some k) {x : Route}
    (hx : x ∈ U l.sender) (hb : blk x.network = true) (hg : bgpable x = true) :
    (∃ p, k.bgp = some p) ∧ l.session.reverse.additionalPaths = false ∧
      ∃ e z, Bgp.exportRoute k.config l.session.reverse x = .ok (some e) ∧
        Bgp.importRoute r.config l.session e = .ok (some z) ∧ z.network = FatTree.dst ∧
        nhOk r z = true := by
  unfold edgeOkB at h
  rw [hk] at h
  simp only [Bool.and_eq_true, Array.all_eq_true', Option.isSome_iff_exists,
    Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hap⟩, hall⟩ := h
  refine ⟨hp, hap, ?_⟩
  have := hall x hx
  simp only [hb, hg, Bool.not_true, Bool.false_or] at this
  split at this
  · rename_i e he
    split at this
    · rename_i z hz
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      exact ⟨e, z, he, hz, this.1, this.2⟩
    · cases this
  · cases this

theorem mem_edgesOf {o' : Nat} {e : Edge N.size Pred} (he : e ∈ edgesOf N o') :
    ∃ l ∈ N.routers[e.dst].bgpLinks, l.sender = e.src.val ∧
      edgeOkB N.routers N.routers[e.dst] l = true ∧ e.dst.val ≠ o' ∧ e.src ≠ e.dst ∧
      e.prem = .has ∧ e.own = [.conn] ∧ e.concl = .has := by
  unfold edgesOf at he
  simp only [List.mem_flatMap, List.mem_filterMap] at he
  obtain ⟨v, _, l, hl, he⟩ := he
  split at he
  · rename_i hs
    split at he
    · rename_i hok
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
      simp only [Option.some.injEq] at he
      subst he
      refine ⟨l, Array.mem_toList_iff.mp hl, rfl, hok.1.1, hok.1.2, ?_, rfl, rfl, rfl⟩
      intro heq
      exact hok.2 (congrArg Fin.val heq)
    · cases he
  · cases he

/-! ## The invariant and the predicates -/

variable (N) in
/-- The invariant: the routes for the destination are among `U v`. -/
def Inv (v : Fin N.size) (x : RouterState) : Prop := KeepsBlock blk (U v.val) x

variable (N) in
/-- A best path the router sends on (`Router.exportPairs`). -/
def keepR (v : Fin N.size) (x : RouterState) (r : Route) : Bool :=
  (N.routers[v].config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
    (Rib.ofRoutes x.main).isActive r

variable (N) in
/-- The converged predicates. -/
def Q (v : Fin N.size) : Pred → RouterState → Prop
  | .conn, x => ∀ ip ∈ hopIps N.routers[v], Bgp.resolvable (Rib.ofRoutes x.main) ip = true
  | .orig, x => c0 ∈ x.main
  | .has, x => ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ bgpable r = true ∧ keepR N v x r = true

/-! ## One update -/

theorem step_of (F : Facts N o) (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Quiet N v x) : ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧
      N.system.update v Y x = st := by
  have hx : x = #[] := hx
  subst hx
  exact update_ok N F.step v Y #[] (by simp)

theorem states_eq (Y : Fin N.size → RouterState) (v : Fin N.size) : N.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

theorem keeps_states (Y : Fin N.size → RouterState) (hY : ∀ w, Inv N w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

theorem keeps_step (F : Facts N o) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ w, Inv N w (Y w)) {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : KeepsBlock blk (U v.val) st := by
  have := step_block (menu := fun _ _ => #[]) h (F.block v) (keeps_states Y hY _) (by simp)
    (fun l _ => keeps_states Y hY _) (fun l _ => keeps_states Y hY _)
    (fun l _ => keeps_states Y hY _)
  rwa [F.index v] at this

/-- A route of a state that keeps the block, for a network in the block, is one of `U`. -/
theorem mem_U_of_best {k : Nat} {x : RouterState} (hx : KeepsBlock blk (U k) x) {r : Route}
    (hr : r ∈ x.bgpBest) (hn : r.network = FatTree.dst) : r ∈ U k :=
  hx.1 r (by simp [hr]) (by simp [InBlock, blk, hn])

theorem bgp_parts (F : Facts N o) (v : Fin N.size) (Y : Fin N.size → RouterState)
    {st : RouterState} (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st) :
    ∃ p cands, N.routers[v].bgp = some p ∧
      N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) #[] =
        .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts h
  rw [F.index v, states_eq] at hbgp
  obtain ⟨p, hp, -⟩ := routerOk_spec (F.router v)
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨p, cands, hp, hc, by rw [← heq]⟩

/-- A best path is a candidate, so it is redistributed (non-routing) or has distance 20. -/
theorem bgpable_best (F : Facts N o) (v : Fin N.size) {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {cands : Array Route} (hp : N.routers[v].bgp = some p)
    (hc : N.routers[v].bgpCandidates N.routers p X old oldMain #[] = .ok cands)
    {st : Bgp.RibSettings} {m : Rib} {old' : Array Route} {b : Route}
    (hb : b ∈ (selectBgp st m old' cands).2) : bgpable b = true := by
  obtain ⟨p', hp', hka, hann, hagg, _, hext, hl⟩ := routerOk_spec (F.router v)
  rw [hp] at hp'
  cases hp'
  have hbc := mem_selectBgp (Or.inr hb)
  cases hn : b.nonRouting
  · have := bgpCandidates_admin hc hka hann hagg (m := 20) (fun e he => by
      have : e ∈ N.routers[v].externalPeers := he
      rw [hext] at this; simp at this) hl b hbc hn
    simp [bgpable, hn, this]
  · simp [bgpable, hn]

/-! ## The roots -/

theorem conn_root (F : Facts N o) (v : Fin N.size) (Y : Fin N.size → RouterState)
    {st : RouterState} (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st) :
    Q N v .conn st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  intro ip hip
  have hc := F.conn v
  unfold connOkB at hc
  have := List.all_eq_true.mp hc ip hip
  obtain ⟨b, hb, hbc⟩ := Array.any_eq_true'.mp this
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hbc
  obtain ⟨⟨⟨⟨hnet, hadm⟩, hmet⟩, hnr⟩, hnf⟩ := hbc
  rw [hmain]
  exact resolvable_mainRib (mem_mainRib_of_zero (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hb))))) hnr hadm hmet) hnf
    b.network.len.isLt hnet

theorem orig_root (F : Facts N o) (Y : Fin N.size → RouterState)
    {st : RouterState} (h : N.routers[o].step N.routers (N.states Y) #[] = .ok st) :
    Q N o .orig st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  have hc := F.origin
  unfold originOkB at hc
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Array.contains_iff_mem] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨hb, _⟩, hadm⟩, hmet⟩, hnr⟩, _⟩, _⟩, _⟩ := hc
  show c0 ∈ st.main
  rw [hmain]
  exact mem_mainRib_of_zero (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hb))))) hnr hadm hmet

theorem has_root (F : Facts N o) (Y : Fin N.size → RouterState) (hY : ∀ w, Inv N w (Y w))
    (hown : c0 ∈ (Y o).main)
    {st : RouterState} (h : N.routers[o].step N.routers (N.states Y) #[] = .ok st) :
    Q N o .has st := by
  obtain ⟨p, cands, hp, hc, hbest⟩ := bgp_parts F o Y h
  have hk := F.origin
  unfold originOkB at hk
  rw [hp] at hk
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Array.contains_iff_mem,
    List.any_eq_true, Array.all_eq_true', Bool.or_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hc0⟩, _⟩, _⟩, _⟩, ⟨⟨name, mech⟩, hn, hred⟩⟩, hexp⟩, hU⟩ := hk
  simp only [] at hred
  split at hred
  · rename_i pol hpol
    split at hred
    · rename_i y hy
      simp only [beq_iff_eq] at hred
      obtain ⟨z, hz, hzn⟩ := bgpCandidates_originated hc hn hpol hown hy
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (Y o).main) (old := (Y o).bgp) hz
      have hbd : b.network = FatTree.dst := hbn.trans (hzn.trans hred)
      have hbst : b ∈ st.bgpBest := hbest ▸ hb
      have hbg := bgpable_best F o hp hc hb
      have hbU := mem_U_of_best (keeps_step F o Y hY h) hbst hbd
      rw [← F.index o] at hbU
      have hself : (b.bgp.map (·.receivedFrom)) = some .self := by
        have := hU b hbU
        simpa [blk, hbd, hbg] using this
      refine ⟨b, hbst, hbd, hbg, ?_⟩
      simp only [keepR, hself, beq_self_eq_true, Bool.and_true, Bool.or_eq_true]
      exact Or.inl hexp
    · cases hred
  · cases hred

/-! ## The edges -/

theorem has_edge (F : Facts N o) {e : Edge N.size Pred} (he : e ∈ edgesOf N o.val)
    (Y : Fin N.size → RouterState) (hY : ∀ w, Inv N w (Y w))
    (hsrc : Q N e.src .has (Y e.src)) (hconn : Q N e.dst .conn (Y e.dst))
    {st : RouterState} (h : N.routers[e.dst].step N.routers (N.states Y) #[] = .ok st) :
    Q N e.dst .has st := by
  obtain ⟨l, hl, hls, hok, hne, -, -, -, -⟩ := mem_edgesOf he
  obtain ⟨r, hr, hrn, hrg, hrk⟩ := hsrc
  have hrU : r ∈ U l.sender := hls ▸ mem_U_of_best (hY e.src) hr hrn
  have hk : N.routers[l.sender]? = some N.routers[e.src] := by
    rw [hls]; simp
  obtain ⟨⟨pk, hpk⟩, hap, ex, z, hex, hz, hzn, hnh⟩ :=
    edgeOk_spec hok hk hrU (by simp [blk, hrn]) hrg
  obtain ⟨p, cands, hp, hc, hbest⟩ := bgp_parts F e.dst Y h
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hXs : N.states Y l.sender = Y e.src := by rw [hls]; exact states_eq Y e.src
  have hxs' := hxs
  rw [hXs] at hxs'
  have hexm : ex ∈ xs := exports_mem' hxs' hpk hap hr hrk hex
  have hres : resolvedIn (Rib.ofRoutes (Y e.dst).main) z = true := by
    unfold resolvedIn
    unfold nhOk at hnh
    split
    · rename_i nh hnhz
      rw [hnhz] at hnh
      simp only [List.contains_iff_mem] at hnh
      simp [hconn nh hnh]
    · rfl
  obtain ⟨y, hy, hyz⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs ex hexm z hz hres
  have hyn : y.network = FatTree.dst := (congrArg Prod.fst hyz).trans hzn
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y e.dst).main) (old := (Y e.dst).bgp) hy
  have hbd : b.network = FatTree.dst := hbn.trans hyn
  have hbst : b ∈ st.bgpBest := hbest ▸ hb
  have hbU := mem_U_of_best (keeps_step F e.dst Y hY h) hbst hbd
  have hoth := F.other e.dst (fun heq => hne (by rw [heq]))
  simp only [otherOkB, Bool.and_eq_true] at hoth
  obtain ⟨hbase, hnr⟩ := hoth
  simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', F.index] at hnr
  have hbnr : b.nonRouting = false := by
    rcases hnr b hbU with h1 | h1
    · simp [blk, hbd] at h1
    · exact h1
  obtain ⟨_, hp', -, -, -, hmult, -⟩ := routerOk_spec (F.router e.dst)
  rw [hp] at hp'
  cases hp'
  obtain ⟨others, hothers, hmain⟩ := step_main_block h (F.block e.dst) hbase
    (keeps_states Y hY _) (fun l _ => keeps_states Y hY _) (fun l _ => keeps_states Y hY _)
  rw [hp] at hmain
  simp only [] at hmain
  rw [exposed_of_multipath hmult] at hmain
  obtain ⟨w, hw, hwn⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hbst, by simp [hbnr]⟩), hbd, hbnr⟩
  rcases Array.mem_append.mp (mem_mainRib hw) with hwo | hwb
  · exact absurd (by simp [InBlock, blk, hwn]) (hothers w hwo)
  · have hwb' := (Array.mem_filter.mp hwb).1
    refine ⟨w, hwb', hwn, bgpable_best F e.dst hp hc (hbest ▸ hwb'), ?_⟩
    simp only [keepR, Bool.or_eq_true]
    right
    rw [hmain]
    exact isActive_mainRib hw

/-! ## Valley-free routes -/

theorem upDown_of {l : List Nat} (h : upDownB l = true) : FatTree.UpThenDown l := by
  unfold upDownB at h
  obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, hk.1, hk.2⟩

theorem vf_sound {i : Fin N.size} {r : Route} (h : vfB N i r = true) : FatTree.ValleyFree N i r := by
  unfold vfB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upDown_of h⟩
  · cases h

/-! ## The CB-graph -/

instance : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)

/-- The CB-graph of the network. -/
def cbGraph (F : Facts N o) : SystemCBGraph N.system (Quiet N) Pred ({} : RouterState) where
  Inv := Inv N
  Q := Q N
  roots := rootsOf N o
  edges := edgesOf N o.val
  edge_ne e he := by
    obtain ⟨_, _, _, _, _, hne, _⟩ := mem_edgesOf he
    exact hne
  inv_empty _ := keepsBlock_empty
  inv_update v Y x hx hY := by
    obtain ⟨st, hst, hupd⟩ := step_of F v Y x hx
    rw [hupd]
    exact keeps_step F v Y hY hst
  root_update r hr Y x hx hY hown := by
    obtain ⟨st, hst, hupd⟩ := step_of F r.router Y x hx
    rw [hupd]
    simp only [rootsOf, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨v, rfl⟩ | rfl | rfl
    · exact conn_root F v Y hst
    · exact orig_root F Y hst
    · exact has_root F Y hY (hown .orig (by simp)) hst
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨st, hst, hupd⟩ := step_of F e.dst Y x hx
    obtain ⟨_, _, _, _, _, _, hprem, hownl, hconcl⟩ := mem_edgesOf he
    rw [hupd, hconcl]
    rw [hprem] at hsrc
    exact has_edge F he Y hY hsrc (hown .conn (by simp [hownl])) hst

/-- **The property, from the CB-graph**, for any network that passes the checks. -/
theorem valley_free_of (h : checksB N o = true) :
    N.system.EventuallyStable (Quiet N) N.init (FatTree.ValleyFree.Requirement N) := by
  have F := facts h
  refine (cbGraph F).eventuallyStable (X := N.init) (fun _ => keepsBlock_empty)
    ((List.finRange N.size).map fun v => (v, .has)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    have := connected_of_chainsOk (F := []) (F.chains v) [] (by simp) (by simp)
    simp only [avoiding_nil] at this
    exact this
  · intro Y hY hQ i
    obtain ⟨r, hr, hrn, -, -⟩ := hQ (i, .has) (by simp)
    refine ⟨⟨r, hr, hrn⟩, fun r' hr' => ?_⟩
    exact vf_sound (F.vf i r' (mem_U_of_best (hY i) hr'.1 hr'.2) hr'.2)

end FatTree.Guarded.K12.Sol
