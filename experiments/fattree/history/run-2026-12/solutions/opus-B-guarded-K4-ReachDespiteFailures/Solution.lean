import experiments.fattree.runs.trial.Defs

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph FatTree

/-! ## The checks, unpacked -/

theorem checks :
    network.stepCheck = true ∧ (∀ i, routerB i = true) ∧
    (∀ f ∈ targets, chainsOk roots edges 1 f.1 f.2 (cert f) = true) ∧ originIdx < network.size := by
  have h := allChecks_ok
  unfold allChecks at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, fun i => h.1.1.2 i (List.mem_finRange i), h.1.2, h.2⟩

theorem router_parts (i : Fin network.size) :
    network.routers[i].index = i.val ∧
    (∃ p, network.routers[i].bgp = some p ∧ (Bgp.ribSettings p).multipath = false) ∧
    network.routers[i].config.exportBgpFromBgpRib = true ∧
    (∀ l ∈ network.routers[i].bgpLinks, l.sender < network.size ∧ l.sender ≠ i.val) ∧
    network.blockRouterCheck blk U menu network.routers[i] = true ∧
    fwdRouterB network.routers[i] = true ∧
    connB network.routers[i] i.val = true ∧ baseB network.routers[i] i.val = true ∧
    (i.val = originIdx → originB network.routers[i] i.val = true) ∧
    (i.val ≠ originIdx → transitB network.routers[i] i.val = true) := by
  have h := checks.2.1 i
  unfold routerB at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', decide_eq_true_eq, bne_iff_ne,
    ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hidx, hbgp⟩, hexp⟩, hlinks⟩, hblock⟩, hfwd⟩, hconn⟩, hbase⟩, hlast⟩ := h
  refine ⟨hidx, ?_, hexp, hlinks, hblock, hfwd, hconn, hbase, fun ho => ?_, fun ho => ?_⟩
  · revert hbgp
    cases network.routers[i].bgp with
    | none => simp
    | some p => intro h; exact ⟨p, rfl, by simpa using h⟩
  · simpa [ho] using hlast
  · simpa [ho] using hlast


/-! ## Updates -/

theorem states_val (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

theorem upd (v : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, network.routers[v].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y #[] = st := by
  obtain ⟨st, h1, h2⟩ := update_ok network checks.1 v Y #[] (by simp)
  exact ⟨st, h1, h2⟩

theorem inv_states {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · rename_i hk
    exact hY ⟨k, hk⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [Every, AllFwd, RouterState.routes]

theorem step_inv {v : Fin network.size} {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) #[] = .ok st) :
    Inv v st := by
  obtain ⟨hidx, -, -, -, hblock, hfwd, -⟩ := router_parts v
  refine ⟨?_, step_fwd hst hfwd (fun k => (inv_states hY k).2) (by simp)⟩
  have := step_block (menu := menu) hst hblock (by rw [hidx]; exact (inv_states hY _).1)
    (by simp) (fun l _ => (inv_states hY _).1) (fun l _ => (inv_states hY _).1)
    (fun l _ => (inv_states hY _).1)
  rwa [hidx] at this


theorem nonRouting_of_mainRib {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_bestBy hy)).2
  simpa using this

theorem mem_U_of_main {v : Fin network.size} {st : RouterState} (h : Inv v st) {y : Route}
    (hy : y ∈ st.main) (hb : blk y.network = true) : y ∈ U v.val :=
  (Every.ofKeeps h.1).1 y hy hb

theorem mem_U_of_best {v : Fin network.size} {st : RouterState} (h : Inv v st) {y : Route}
    (hy : y ∈ st.bgpBest) (hb : blk y.network = true) : y ∈ U v.val :=
  (Every.ofKeeps h.1).2.2.1 y hy hb

/-- **The CB-roots `conn`.** -/
theorem conn_step {v : Fin network.size} {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) #[] = .ok st) :
    Q v .conn st := by
  obtain ⟨-, -, -, -, -, -, hconn, hbase, -⟩ := router_parts v
  have hinv := step_inv hY hst
  have hfwd := (AllFwd.tables hinv.2).1
  obtain ⟨rs, hrs, hmain⟩ : ∃ rs, (∀ b ∈ network.routers[v].base, b ∈ rs) ∧ st.main = mainRib rs := by
    obtain ⟨ospfRes, isisRes, stat, gens, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
    exact ⟨_, fun b hb => Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hb)))), hmain⟩
  refine ⟨fun z hz => ?_, fun b hb hblk => ?_⟩
  · unfold connB at hconn
    simp only [Array.all_eq_true'] at hconn
    have hz' := hconn z hz
    unfold resolvedIn
    split
    · rename_i nh hnh
      rw [hnh] at hz'
      simp only [Bool.or_eq_true, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true',
        beq_iff_eq] at hz'
      rcases hz' with hagg | ⟨b, hb, hnr, hnet⟩
      · simp [hagg]
      · obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨b, hrs b hb, rfl, hnr⟩
        have hres := resolvable_mainRib hy (hfwd y (hmain ▸ hy)) b.network.len.isLt
          (ip := nh) (by rw [hyn]; exact hnet)
        rw [← hmain] at hres
        simp [hres]
    · rfl
  · unfold baseB at hbase
    simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
      beq_iff_eq] at hbase
    rcases hbase b hb with h | ⟨hnr, honly⟩
    · rw [hblk] at h; cases h
    · obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨b, hrs b hb, rfl, hnr⟩
      have hnr' := nonRouting_of_mainRib hy
      rw [← hmain] at hy
      have hyb : blk y.network = true := by rw [hyn]; exact hblk
      rcases honly y (mem_U_of_main hinv hy hyb) with (h | h) | h
      · rw [hyb] at h; cases h
      · rw [hnr'] at h; cases h
      · exact h ▸ hy


theorem blk_iff {p : Prefix} : blk p = true ↔ p = dst := by
  simp [blk]

/-- **The CB-root `dst` at `edge0_0`.** -/
theorem origin_step {v : Fin network.size} (hv : v.val = originIdx)
    {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (hown : Q v .conn (Y v))
    {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) #[] = .ok st) :
    Q v .dst st := by
  obtain ⟨hidx, ⟨p, hp, -⟩, -, -, -, -, -, -, horig, -⟩ := router_parts v
  have ho := horig hv
  unfold originB at ho
  simp only [hp, Bool.and_eq_true, Array.all_eq_true', Array.isEmpty_iff] at ho
  obtain ⟨⟨⟨⟨hagg, hm⟩, hann⟩, hlinksB⟩, hUall⟩ := ho
  split at hm
  case h_2 => cases hm
  rename_i pol hpol
  obtain ⟨b, hb, hbm⟩ := Array.any_eq_true'.mp hm
  simp only [Bool.and_eq_true] at hbm
  obtain ⟨⟨hblk, -⟩, hred⟩ := hbm
  split at hred
  case h_2 => cases hred
  rename_i y0 hy0
  have hinv := step_inv hY hst
  obtain ⟨-, -, -, -, -, -, hbgp, -⟩ := step_parts hst
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  have hbmain : b ∈ (network.states Y network.routers[v].index).main := by
    rw [hidx, states_val]; exact hown.2 b hb hblk
  obtain ⟨c, hc', hcn⟩ := bgpCandidates_redist hc (name := p.redistributionPolicy)
    (mech := .redistribute) (by split <;> simp) hpol hbmain hy0
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[v].index).main)
    (old := (network.states Y network.routers[v].index).bgp) hc'
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (network.states Y network.routers[v].index).main)
      (network.states Y network.routers[v].index).bgp cands).2 := congrArg Prod.snd heq
  rw [← hbest] at hb'
  have hdst : b'.network = dst := by rw [hb'n, hcn]; exact blk_iff.mp hred
  have hbblk : blk b'.network = true := blk_iff.mpr hdst
  have hcand : b' ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hb'))
  have hnr : b'.nonRouting = true := by
    rcases bgpCandidates_from hc hcand with
      ⟨pol', mech', x, -, hr⟩ | ⟨a, ha, -⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, hz⟩ |
      ⟨a, ha, -⟩ | ⟨ys, hys, hy⟩
    · exact redistribute_nonRouting hr
    · rw [hann] at ha; simp at ha
    · have hlk := hlinksB l hl
      rw [hk] at hlk
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at hlk
      obtain ⟨⟨hadd, hgen⟩, hU⟩ := hlk
      have := received_fits hxs (inv_states hY l.sender).1 hadd hgen hU hx hz hbblk
      simp at this
    · simp at ha
    · obtain ⟨a, ha, -⟩ := Reasoning.aggregateRoutes_network hys b' hy
      rw [hagg] at ha; simp at ha
  have hU := hUall b' (mem_U_of_best hinv hb' hbblk)
  simp only [hbblk, hnr, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hU
  exact ⟨b', hb', hdst, hU.1, Or.inl hU.2⟩


theorem mem_edges {e : Edge network.size Idx} (he : e ∈ edges) :
    e.dst.val ≠ originIdx ∧ e.prem = .dst ∧ e.own = [.conn] ∧ e.concl = .dst ∧
      e.src.val ≠ e.dst.val ∧ ∃ l ∈ network.routers[e.dst].bgpLinks, l.sender = e.src.val ∧
        linkOk network.routers[e.src] network.routers[e.dst] e.src.val e.dst.val l = true := by
  unfold edges at he
  simp only [List.mem_flatMap, List.mem_finRange, true_and] at he
  obtain ⟨v, hv⟩ := he
  split at hv
  · simp at hv
  rename_i hvo
  unfold edgesOf at hv
  simp only [List.mem_filterMap, Array.mem_toList_iff] at hv
  obtain ⟨l, hl, hle⟩ := hv
  split at hle
  case isFalse => cases hle
  rename_i hlt
  split at hle
  case isFalse => cases hle
  rename_i hok
  simp only [Option.some.injEq] at hle
  subst hle
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
  exact ⟨hvo, rfl, rfl, rfl, hok.2, l, hl, rfl, hok.1⟩


/-- **The CB-edges.** -/
theorem edge_step {e : Edge network.size Idx} (he : e ∈ edges)
    {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w))
    (hsrc : Q e.src .dst (Y e.src)) (hown : Q e.dst .conn (Y e.dst)) {st : RouterState}
    (hst : network.routers[e.dst].step network.routers (network.states Y) #[] = .ok st) :
    Q e.dst .dst st := by
  obtain ⟨hv, -, -, -, -, l, hl, hls, hlink⟩ := mem_edges he
  obtain ⟨hidx, ⟨p, hp, hmp⟩, -, -, hblock, -, -, -, -, htrans⟩ := router_parts e.dst
  obtain ⟨-, ⟨pk, hpk, -⟩, hexpk, -⟩ := router_parts e.src
  have ht := htrans hv
  unfold transitB at ht
  simp only [Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at ht
  obtain ⟨hbase, hUt⟩ := ht
  unfold linkOk at hlink
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true] at hlink
  obtain ⟨⟨hadd, -⟩, hUl⟩ := hlink
  obtain ⟨r, hr, hrn, hrp, hkeep⟩ := hsrc
  have hrblk : blk r.network = true := blk_iff.mpr hrn
  have hrl := hUl r (mem_U_of_best (hY e.src) hr hrblk)
  simp only [hrblk, hrp] at hrl
  rcases hrl with hrl | hrl
  · simp at hrl
  split at hrl
  case h_2 => cases hrl
  rename_i e' hexp
  split at hrl
  case h_2 => cases hrl
  rename_i z himp
  simp only [Bool.and_eq_true, Array.contains_iff_mem] at hrl
  obtain ⟨hzU, hzblk⟩ := hrl
  have hinv := step_inv hY hst
  obtain ⟨-, -, -, -, -, -, hbgp, -⟩ := step_parts hst
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  have hk : network.routers[l.sender]? = some network.routers[e.src] := by
    rw [hls]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hstates : network.states Y l.sender = Y e.src := by rw [hls, states_val]
  rw [hstates] at hxs
  have hemem : e' ∈ xs := by
    refine exports_mem' hxs hpk hadd hr ?_ hexp
    rcases hkeep with hself | ⟨⟨rs, hrs⟩, hrm⟩
    · exact Or.inl ⟨hexpk, hself⟩
    · right; rw [hrs] at hrm ⊢; exact isActive_mainRib hrm
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[e.dst].index).main) z
      = true := by
    rw [hidx, states_val]; exact hown.1 z hzU
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs (by rw [hstates]; exact hxs)
    e' hemem z himp hres
  have hyn : y.network = z.network := congrArg (·.1) hyk
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[e.dst].index).main)
    (old := (network.states Y network.routers[e.dst].index).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (network.states Y network.routers[e.dst].index).main)
      (network.states Y network.routers[e.dst].index).bgp cands).2 := congrArg Prod.snd heq
  rw [← hbest] at hb
  have hbblk : blk b.network = true := by rw [hbn, hyn]; exact hzblk
  have hbU : b.nonRouting = false ∧ b.protocol = .bgp := by
    have := hUt b (mem_U_of_best hinv hb hbblk); simpa [hbblk] using this
  obtain ⟨others, hothers, hmain⟩ := step_main_block hst hblock (by
      simp only [Array.all_eq_true']; exact hbase)
    (by rw [hidx]; exact (inv_states hY _).1) (fun _ _ => (inv_states hY _).1)
    (fun _ _ => (inv_states hY _).1)
  simp only [hp, exposed, hmp, Bool.not_false, ite_true] at hmain
  obtain ⟨y2, hy2, hy2n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbU.1]⟩), rfl, hbU.1⟩
  have hy2blk : blk y2.network = true := by rw [hy2n]; exact hbblk
  have hy2best : y2 ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib hy2) with h | h
    · exact absurd hy2blk (hothers y2 h)
    · exact (Array.mem_filter.mp h).1
  rw [← hmain] at hy2
  have hy2U : y2.nonRouting = false ∧ y2.protocol = .bgp := by
    have := hUt y2 (mem_U_of_main hinv hy2 hy2blk); simpa [hy2blk] using this
  exact ⟨y2, hy2best, blk_iff.mp hy2blk, hy2U.2, Or.inr ⟨⟨_, hmain⟩, hy2⟩⟩

end FatTree.Guarded.K4.Proof

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph FatTree

/-! ## The CB-graph -/

theorem inv_empty (v : Fin network.size) : Inv v {} :=
  ⟨⟨by simp [Every], by simp [Every]⟩, by simp [AllFwd, RouterState.routes, Every]⟩

def G : SystemCBGraph network.system (Quiet network) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he h := (mem_edges he).2.2.2.2.1 (congrArg Fin.val h)
  inv_empty := inv_empty
  inv_update v Y x hx hY := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, hst, heq⟩ := upd v Y
    rw [heq]
    exact step_inv hY hst
  root_update r hr Y x hx hY hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, hst, heq⟩ := upd r.router Y
    rw [heq]
    unfold roots at hr
    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and, List.mem_filter,
      decide_eq_true_eq] at hr
    rcases hr with ⟨v, rfl⟩ | ⟨v, hv, rfl⟩
    · exact conn_step hY hst
    · exact origin_step hv hY (hown .conn (by simp)) hst
  edge_update e he Y x hx hY hsrc hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, hst, heq⟩ := upd e.dst Y
    rw [heq]
    obtain ⟨-, hprem, hownl, hconcl, -⟩ := mem_edges he
    rw [hconcl]
    rw [hprem] at hsrc
    exact edge_step he hY hsrc (hown .conn (by rw [hownl]; simp)) hst

end FatTree.Guarded.K4.Proof

namespace FatTree.Guarded.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 1) :
    network.system.EventuallyStableExcept (bothWays network F) (Quiet network) network.init
      (ReachDespiteFailures.Requirement network) := by
  refine Proof.G.eventuallyStable_chains (X := network.init) (fun v => Proof.inv_empty v)
    Proof.targets 1 Proof.cert Proof.checks.2.2.1 _ ?_ (bothWays network F) F hk ?_
  · intro Y _ hQ i hi
    have hmem : (i, Proof.Idx.dst) ∈ Proof.targets := by
      unfold Proof.targets
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, beq_iff_eq,
        Prod.mk.injEq, and_true]
      exact ⟨i, hi, rfl⟩
    obtain ⟨r, hr, hrn, -⟩ := hQ _ hmem
    exact ⟨r, hr, hrn⟩
  · intro x hx
    unfold bothWays at hx
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hl, hxl⟩ := hx
    obtain ⟨bl, hbl, hs⟩ := hF (i, j) hl
    have hne : i ≠ j := by
      intro h
      exact ((Proof.router_parts i).2.2.2.1 bl hbl).2 (by rw [hs, h])
    rcases hxl with rfl | rfl
    · exact ⟨hne, (i, j), hl, by simp [sameLink]⟩
    · exact ⟨Ne.symm hne, (i, j), hl, by simp [sameLink]⟩

end FatTree.Guarded.K4
