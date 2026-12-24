import experiments.fattree.runs.trial.Checks

/-!
# The CB-graph of the fat tree and its verification conditions
-/

namespace FatTree.Guarded.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-! ## The invariant -/

def Inv (v : Fin network.size) (X : RouterState) : Prop :=
  KeepsBlock blk1 (U1 v.val) X ∧ KeepsBlock blk2 (U2 v.val) X

theorem keeps_states {blk : Prefix → Bool} {U : Nat → Array Route}
    {Y : Fin network.size → RouterState}
    (hY : ∀ w : Fin network.size, KeepsBlock blk (U w.val) (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

theorem states_val (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states]

theorem update_spec (v : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, network.routers[v].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y #[] = st :=
  update_ok network stepCheck_ok v Y #[] (by simp)

theorem step_keeps {blk : Prefix → Bool} {U : Nat → Array Route}
    (hc : network.routers.all (network.blockRouterCheck blk U noMenu) = true)
    {v : Fin network.size} {Y : Fin network.size → RouterState} {st : RouterState}
    (h : network.routers[v].step network.routers (network.states Y) #[] = .ok st)
    (hY : ∀ w : Fin network.size, KeepsBlock blk (U w.val) (Y w)) : KeepsBlock blk (U v.val) st := by
  have hc' : network.blockRouterCheck blk U noMenu network.routers[v] = true := by
    simp only [Array.all_eq_true'] at hc; exact hc _ (Array.getElem_mem _)
  have := step_block h hc' (keeps_states hY _) (by simp) (fun l _ => keeps_states hY _)
    (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _)
  rwa [index_ok] at this

theorem step_inv {v : Fin network.size} {Y : Fin network.size → RouterState} {st : RouterState}
    (h : network.routers[v].step network.routers (network.states Y) #[] = .ok st)
    (hY : ∀ w, Inv w (Y w)) : Inv v st :=
  ⟨step_keeps block1_ok h fun w => (hY w).1, step_keeps block2_ok h fun w => (hY w).2⟩

/-- A route of the destination in the BGP best paths of a state within the invariant is one of
`U1`. -/
theorem best_mem_U1 {v : Fin network.size} {X : RouterState} (hX : Inv v X) {r : Route}
    (hr : r ∈ X.bgpBest) (hn : r.network = dst) : r ∈ U1 v.val :=
  (Every.ofKeeps hX.1).2.2.1 r hr (by simp [InBlock, blk1, hn])

theorem main_mem_U1 {v : Fin network.size} {X : RouterState} (hX : Inv v X) {r : Route}
    (hr : r ∈ X.main) (hn : r.network = dst) : r ∈ U1 v.val :=
  (Every.ofKeeps hX.1).1 r hr (by simp [InBlock, blk1, hn])

/-! ## The converged predicates -/

def keepB (v : Fin network.size) (X : RouterState) (r : Route) : Prop :=
  (network.routers[v].config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) = true ∨
    (Rib.ofRoutes X.main).isActive r = true

def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn, X => ∀ nh, connOkB v.val nh = true → Bgp.resolvable (Rib.ofRoutes X.main) nh = true
  | .orig, X => c0 ∈ X.main
  | .sel, X => ∃ r ∈ X.bgpBest, r.network = dst ∧ goodB r = true ∧ keepB v X r


theorem getElem!_routers (v : Fin network.size) : network.routers[v.val]! = network.routers[v] := by
  simp [getElem!_pos, v.isLt]

/-- The main RIB of an update, as `mainRib` of the offered routes, with the base routes first. -/
theorem step_main {v : Fin network.size} {Y : Fin network.size → RouterState} {st : RouterState}
    (h : network.routers[v].step network.routers (network.states Y) #[] = .ok st) :
    ∃ rest, st.main = mainRib (network.routers[v].base ++ rest) := by
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  rw [hmain]; simp only [Array.append_assoc]; exact ⟨_, rfl⟩

/-! ## CB-roots -/

theorem root_conn (v : Fin network.size) (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w)) :
    Q v .conn (network.system.update v Y #[]) := by
  obtain ⟨st, h, hst⟩ := update_spec v Y
  rw [hst]
  have hinv := step_inv h hY
  obtain ⟨rest, hmain⟩ := step_main h
  intro nh hnh
  simp only [connOkB, Array.any_eq_true', Array.all_eq_true', Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, getElem!_routers] at hnh
  obtain ⟨c, hc, ⟨hcnr, hcb⟩, hall⟩ := hnh
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := network.routers[v].base ++ rest) (p := c.network)
    ⟨c, Array.mem_append_left _ hc, rfl, hcnr⟩
  have hyU : y ∈ U2 v.val := (Every.ofKeeps hinv.2).1 y (hmain ▸ hy) (by simp [InBlock, hyn, hcb])
  rcases hall y hyU with hne | ⟨hf, hnet⟩
  · exact absurd hyn hne
  · rw [hmain]
    exact resolvable_mainRib hy hf y.network.len.isLt hnet

theorem root_orig (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w)) :
    Q e00 .orig (network.system.update e00 Y #[]) := by
  obtain ⟨st, h, hst⟩ := update_spec e00 Y
  rw [hst]
  have hinv := step_inv h hY
  obtain ⟨rest, hmain⟩ := step_main h
  show c0 ∈ st.main
  have hc : c0 ∈ network.routers[e00].base := by
    have := c0_base
    rw [show (12 : Nat) = e00.val from rfl, getElem!_routers] at this
    exact Array.contains_iff_mem.mp this
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := network.routers[e00].base ++ rest) (p := c0.network)
    ⟨c0, Array.mem_append_left _ hc, rfl, c0_nonRouting⟩
  have hynr : y.nonRouting = false := by
    have := (Array.mem_filter.mp (mem_bestBy hy)).2
    simpa using this
  have hyU := main_mem_U1 hinv (hmain ▸ hy) (hyn.trans c0_network)
  have := e00_routing
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at this
  rcases this y hyU with (hne | hnr) | heq
  · exact absurd (hyn.trans c0_network) hne
  · rw [hynr] at hnr; cases hnr
  · rw [hmain, ← heq]; exact hy


/-- The BGP candidates of an update are good. -/
theorem good_of_cands {v : Fin network.size} {p : BgpProcess} (hp : network.routers[v].bgp = some p)
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : network.routers[v].bgpCandidates network.routers p X old oldMain input = .ok cands)
    {b : Route} (hb : b ∈ cands) : goodB b = true := by
  have hok : adminOkB network.routers[v] = true := by
    have := admin_ok
    simp only [Array.all_eq_true'] at this
    exact this _ (Array.getElem_mem _)
  simp only [adminOkB, hp, Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true',
    decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hka, hann⟩, hagg⟩, hext⟩, hlink⟩ := hok
  have hext' : network.routers[v.val].externalPeers = #[] := hext
  have := bgpCandidates_admin h hka hann hagg (m := 1) (by simp [hext']) hlink b hb
  unfold goodB
  cases hnr : b.nonRouting
  · have := this hnr; simp; omega
  · simp

/-- The update of a router with a BGP process: its BGP RIB is the selection among candidates. -/
theorem step_bgp {v : Fin network.size} {Y : Fin network.size → RouterState} {st : RouterState}
    (h : network.routers[v].step network.routers (network.states Y) #[] = .ok st)
    {p : BgpProcess} (hp : network.routers[v].bgp = some p) :
    ∃ cands, network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) #[] = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  rw [index_ok, states_val] at hbgp
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨cands, hc, by rw [← heq]⟩

theorem root_sel (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w))
    (hown : Q e00 .orig (Y e00)) : Q e00 .sel (network.system.update e00 Y #[]) := by
  obtain ⟨st, h, hst⟩ := update_spec e00 Y
  rw [hst]
  have hinv := step_inv h hY
  have horig := orig_ok
  unfold origOkB at horig
  rw [show (12 : Nat) = e00.val from rfl, getElem!_routers] at horig
  dsimp only at horig
  split at horig
  case h_2 => cases horig
  rename_i p hp
  obtain ⟨cands, hc, hbest⟩ := step_bgp h hp
  simp only [List.any_eq_true] at horig
  obtain ⟨⟨name, mech⟩, hpol, horig⟩ := horig
  split at horig
  case h_2 => cases horig
  rename_i pol hfind
  split at horig
  case h_2 => cases horig
  rename_i y hred
  obtain ⟨y', hy', hyn'⟩ := bgpCandidates_originated hc hpol hfind hown hred
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y e00).main) (old := (Y e00).bgp) hy'
  have hbdst : b.network = dst := by
    rw [hbn, hyn']; simpa using horig
  rw [← hbest] at hb
  have hgood := good_of_cands hp hc (mem_selectBgp (Or.inr (hbest ▸ hb)))
  refine ⟨b, hb, hbdst, hgood, Or.inl ?_⟩
  have hbU := best_mem_U1 hinv hb hbdst
  have := e00_good
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at this
  rcases this b hbU with (hne | hng) | hk
  · exact absurd hbdst hne
  · rw [hgood] at hng; cases hng
  · rw [show (12 : Nat) = e00.val from rfl, getElem!_routers] at hk
    exact hk


/-! ## CB-edges -/

theorem mem_edgesOf {e : Edge network.size Idx} (he : e ∈ edgesOf) :
    ∃ l ∈ network.routers[e.dst].bgpLinks, l.sender = e.src.val ∧ linkOkB e.dst.val l = true ∧
      e.dst.val ≠ 12 ∧ e.prem = .sel ∧ e.own = [.conn] ∧ e.concl = .sel := by
  simp only [edgesOf, List.mem_flatMap, List.mem_filterMap, Array.mem_toList_iff] at he
  obtain ⟨v, _, l, hl, he⟩ := he
  split at he
  · rename_i hc
    cases he
    exact ⟨l, hl, rfl, hc.2.1, hc.2.2, rfl, rfl, rfl⟩
  · cases he

theorem edge_sel {v src : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hls : l.sender = src.val) (hok : linkOkB v.val l = true) (hv : v.val ≠ 12)
    (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w))
    (hsrc : Q src .sel (Y src)) (hown : Q v .conn (Y v)) :
    Q v .sel (network.system.update v Y #[]) := by
  obtain ⟨st, h, hst⟩ := update_spec v Y
  rw [hst]
  have hinv := step_inv h hY
  obtain ⟨r, hr, hrn, hrg, hrk⟩ := hsrc
  have hrU := best_mem_U1 (hY src) hr hrn
  have hk : network.routers[l.sender]? = some network.routers[src] := by
    simp [hls]
  -- What the link check says.
  unfold linkOkB at hok
  rw [hk] at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Option.isSome_iff_exists] at hok
  obtain ⟨⟨⟨pk, hpk⟩, hap⟩, hall⟩ := hok
  have hr' := hall r (hls ▸ hrU)
  simp only [hrn, hrg, beq_self_eq_true, Bool.and_true, Bool.not_true, Bool.false_or] at hr'
  split at hr'
  case h_2 => cases hr'
  rename_i e he
  split at hr'
  case h_2 => cases hr'
  rename_i z hz
  rw [getElem!_routers] at hz
  simp only [Bool.and_eq_true, beq_iff_eq] at hr'
  obtain ⟨⟨hzn, hzg⟩, hnh⟩ := hr'
  -- The router's own BGP process.
  have hpv : ∃ p, network.routers[v].bgp = some p := by
    have := admin_ok
    simp only [Array.all_eq_true'] at this
    have := this _ (Array.getElem_mem (i := v.val) v.isLt)
    unfold adminOkB at this
    split at this
    · exact ⟨_, ‹_›⟩
    · simp at this
  obtain ⟨p, hp⟩ := hpv
  obtain ⟨cands, hc, hbest⟩ := step_bgp h hp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  rw [hls, states_val] at hxs
  have hexp := exports_mem' hxs hpk hap hr hrk he
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    unfold nhOf at hnh
    split
    · rename_i nh hnz
      rw [hnz] at hnh
      simp [hown nh hnh]
    · rfl
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs (by rw [hls, states_val]; exact hxs)
    e hexp z hz hres
  have hyn : y.network = dst := (congrArg Prod.fst hyk).trans hzn
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  rw [← hbest] at hb
  have hbdst : b.network = dst := hbn.trans hyn
  have hbU := best_mem_U1 hinv hb hbdst
  obtain ⟨hroute, hbase⟩ := others_routing v hv
  have hbnr : b.nonRouting = false := by
    simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hroute
    rcases hroute b hbU with hne | h'
    · exact absurd hbdst hne
    · exact h'
  -- The main RIB.
  obtain ⟨others, hout, hmain⟩ := step_main_block h
    (by have := block1_ok; simp only [Array.all_eq_true'] at this; exact this _ (Array.getElem_mem _))
    hbase (keeps_states (fun w => (hY w).1) _) (fun _ _ => keeps_states (fun w => (hY w).1) _)
    (fun _ _ => keeps_states (fun w => (hY w).1) _)
  rw [hp] at hmain
  dsimp only at hmain
  have hexpo : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [multipath_ok v p hp]
  rw [hexpo] at hmain
  obtain ⟨y2, hy2, hy2n⟩ := mainRib_nonempty
    (rs := others ++ st.bgpBest.filter (!·.nonRouting)) (p := dst)
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbdst, hbnr⟩
  have hy2b : y2 ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib hy2) with h2 | h2
    · exact absurd (by simp [blk1, hy2n] : blk1 y2.network = true) (hout y2 h2)
    · exact (Array.mem_filter.mp h2).1
  refine ⟨y2, hy2b, hy2n, good_of_cands hp hc (mem_selectBgp (Or.inr (hbest ▸ hy2b))), Or.inr ?_⟩
  rw [hmain]
  exact isActive_mainRib hy2


/-! ## The CB-graph -/

theorem mem_roots {r : Root network.size Idx} (hr : r ∈ roots) :
    (r.own = [] ∧ r.concl = .conn) ∨ r = { router := e00, concl := .orig } ∨
      r = { router := e00, own := [.orig], concl := .sel } := by
  simp only [roots, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with ⟨v, _, rfl⟩ | rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The CB-graph of the fat tree for the destination. -/
def graph : SystemCBGraph network.system (Quiet network) Idx {} where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edgesOf
  edge_ne := edges_ne
  inv_empty _ := ⟨keepsBlock_empty, keepsBlock_empty⟩
  inv_update v Y x hx hY := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, h, hst⟩ := update_spec v Y
    rw [hst]
    exact step_inv h hY
  root_update r hr Y x hx hY hown := by
    have hx : x = #[] := hx
    subst hx
    rcases mem_roots hr with ⟨_, hc⟩ | rfl | rfl
    · rw [hc]; exact root_conn r.router Y hY
    · exact root_orig Y hY
    · exact root_sel Y hY (hown .orig (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨l, hl, hls, hok, hv, hprem, howne, hconcl⟩ := mem_edgesOf he
    rw [hconcl]
    rw [hprem] at hsrc
    exact edge_sel hl hls hok hv Y hY hsrc (hown .conn (by simp [howne]))

/-! ## Valley-free routes -/

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : UpThenDown l := by
  simp only [upThenDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem valleyFree_of {i : Fin network.size} {r : Route} (h : vfB i r = true) :
    ValleyFree network i r := by
  unfold vfB at h
  split at h
  · exact ⟨_, ‹_›, upThenDown_of h⟩
  · cases h

/-- The requirement follows from the invariant and the converged predicates of the targets. -/
theorem requirement_of (Y : Fin network.size → RouterState) (hY : ∀ v, Inv v (Y v))
    (hQ : ∀ f ∈ targets, Q f.1 f.2 (Y f.1)) : ValleyFreeDespiteFailures.Requirement network Y := by
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · obtain ⟨r, hr, hrn, _⟩ := hQ (i, .sel) (edge_targets i hi)
    exact ⟨r, hr, hrn⟩
  · have hrU := best_mem_U1 (hY i) hr.1 hr.2
    have := vf_ok i
    simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    rcases this r hrU with hne | hvf
    · exact absurd hr.2 hne
    · exact valleyFree_of hvf

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

theorem main (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ValleyFreeDespiteFailures.Requirement network) := by
  refine graph.eventuallyStable_chains (X := network.init)
    (fun _ => ⟨keepsBlock_empty, keepsBlock_empty⟩) targets 1 cert certs_ok _
    (fun Y hY hQ => requirement_of Y hY hQ) (bothWays network F) F hk ?_
  intro x hx
  simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
  obtain ⟨l, hl, hlj⟩ := hF _ hij
  have hne : i ≠ j := fun h => no_self_links i l hl (by rw [hlj, h])
  rcases hx with rfl | rfl
  · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
  · exact ⟨Ne.symm hne, (i, j), hij, by simp [sameLink]⟩

end FatTree.Guarded.K4.Trial
