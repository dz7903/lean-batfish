import experiments.fattree.runs.trial.Graph

/-!
# The verification conditions of the CB-graph

Each is about one update of one router: `root_conn` and `root_sel` for the CB-roots,
`edge_sel` for the CB-edges.
-/

namespace FatTree.Open.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
  LeanBatfish.Reasoning FatTree

theorem mainRib_least {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false) :
    ∃ y ∈ mainRib rs, y.network = c.network := by
  have hcf : c ∈ rs.filter (fun x : Route => !x.nonRouting) := Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩
  obtain ⟨y, hy, hyn, _⟩ := bestBy_least (key := Rib.mainPreference) hcf
  exact ⟨y, hy, hyn⟩

/-- An update leaves, for each connected route, a usable route of its prefix in the main RIB. -/
theorem root_conn (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Open network v x) (hY : ∀ w, Inv w (Y w)) : Q v .conn (network.system.update v Y x) := by
  obtain ⟨st, hupd, hst, hinv⟩ := update_spec v Y x hx hY
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun c hc hnr => ?_⟩
  obtain ⟨y, hy, hyn⟩ := mainRib_least (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ hc))))) hnr
  refine ⟨y, hy, hyn, ?_⟩
  have hf := (AllFwd.tables hinv.2.1).1
  rw [hmain] at hf
  exact hf y hy

theorem fits_main {w : Fin network.size} {x : RouterState} (h : Inv w x) {y : Route}
    (hy : y ∈ x.main) (hb : y.network = dst) : y ∈ U w.val :=
  h.1.1 y (by simp [hy]) (by simp [InBlock, blk, hb])

theorem fits_best {w : Fin network.size} {x : RouterState} (h : Inv w x) {y : Route}
    (hy : y ∈ x.bgpBest) (hb : y.network = dst) : y ∈ U w.val :=
  h.1.1 y (by simp [hy]) (by simp [InBlock, blk, hb])

theorem states_index (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y network.routers[v].index = Y v := by
  rw [(router_ok v).1, states_val]

theorem uB_mem {i : Nat} (h : uB i = true) {y : Route} (hy : y ∈ U i) (hb : y.network = dst) :
    fromOriginB y = true ∧ (if i == origin then !kindB y || (y.bgp.map (·.receivedFrom)) == some .self
      else !y.nonRouting) = true := by
  unfold uB at h
  rw [Array.all_eq_true'] at h
  have := h y hy
  simp only [blk, hb, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  exact this

theorem kindB_of {y : Route} (h : Kind y) : kindB y = true := by
  unfold kindB
  rcases h with h | h | h <;> simp [h]

theorem bgp_facts (v : Fin network.size) :
    ∃ p, network.routers[v].bgp = some p ∧ network.routers[v].announcements = #[] ∧
      p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false ∧
      network.routers[v].config.exportBgpFromBgpRib = true ∧
      ∀ l ∈ network.routers[v].bgpLinks, l.session.reverse.additionalPaths = false ∧ l.sender < 20 := by
  have hb := (router_ok v).2.2.2.2.1
  unfold bgpB at hb
  split at hb
  · rename_i p hp
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true', Array.all_eq_true',
      decide_eq_true_eq] at hb
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb
    exact ⟨p, hp, h1, h2, h3, h4, h5⟩
  · cases hb

/-- `edge0_0` selects a route for the destination it originated, once its main RIB has its
connected routes. -/
theorem root_sel (o : Fin network.size) (ho : o.val = origin) (Y : Fin network.size → RouterState)
    (x : Input) (hx : Open network o x) (hY : ∀ w, Inv w (Y w)) (hconn : Q o .conn (Y o)) :
    Q o .sel (network.system.update o Y x) := by
  obtain ⟨st, hupd, hst, hinv⟩ := update_spec o Y x hx hY
  rw [hupd]
  obtain ⟨p, hp, _, _, _, hexp, _⟩ := bgp_facts o
  have hor := (router_ok o).2.2.2.2.2.2.2 ho
  unfold originB at hor
  rw [hp] at hor
  simp only [Bool.and_eq_true, Array.any_eq_true', Array.all_eq_true', beq_iff_eq] at hor
  obtain ⟨⟨c, hc, hcd, hcnr⟩, hred⟩ := hor
  obtain ⟨rs, hmain, hcov⟩ := hconn
  obtain ⟨y, hy, hyn, _⟩ := hcov c hc (by simpa using hcnr)
  have hyd : y.network = dst := hyn.trans hcd
  have hym : y ∈ (Y o).main := hmain ▸ hy
  have hyU := fits_main (hY o) hym hyd
  have hy2 := hred y (ho ▸ hyU)
  simp only [blk, hyd, beq_self_eq_true, Bool.not_true, Bool.false_or, nonRouting_of_mem_mainRib hy,
    List.any_eq_true] at hy2
  obtain ⟨⟨name, mech⟩, hpm, hz⟩ := hy2
  split at hz
  · rename_i pol hpol
    split at hz
    · rename_i z hzr
      obtain ⟨cands, hc, hbest⟩ := step_cands hst hp
      rw [states_index] at hc hbest
      obtain ⟨y', hy', hy'n⟩ := originated_mem hc hpm hpol hym hzr
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (Y o).main) (old := (Y o).bgp) hy'
      rw [← hbest] at hb
      have hbd : b.network = dst := by
        rw [hbn, hy'n]; simpa [blk] using hz
      refine ⟨b, hb, hbd, Or.inr ⟨hexp, ?_⟩⟩
      have := (uB_mem (router_ok o).2.2.2.2.2.1 (fits_best hinv hb hbd) hbd).2
      simp only [ho, beq_self_eq_true, if_true, kindB_of (hinv.2.2 b hb), Bool.not_true,
        Bool.false_or, beq_iff_eq] at this
      exact this
    · cases hz
  · cases hz

/-- Over a CB-edge from `u` to `v`: once `u` selects a route for the destination that it sends
on, and `v`'s main RIB has its connected routes, `v` selects one too. -/
theorem edge_sel (u v : Fin network.size) (hv : v.val ≠ origin) (l : BgpLink)
    (hl : l ∈ network.routers[v].bgpLinks) (hls : l.sender = u.val)
    (hlink : linkB network.routers[v] l = true) (Y : Fin network.size → RouterState)
    (x : Input) (hx : Open network v x) (hY : ∀ w, Inv w (Y w)) (hsrc : Q u .sel (Y u))
    (hconn : Q v .conn (Y v)) : Q v .sel (network.system.update v Y x) := by
  obtain ⟨st, hupd, hst, hinv⟩ := update_spec v Y x hx hY
  rw [hupd]
  obtain ⟨p, hp, _, _, hmulti, _, hlinks⟩ := bgp_facts v
  obtain ⟨pu, hpu, _, _, _, hexpu, _⟩ := bgp_facts u
  obtain ⟨cands, hc, hbest⟩ := step_cands hst hp
  rw [states_index] at hc hbest
  -- What `u` selects and sends.
  obtain ⟨r, hr, hrd, hkeep⟩ := hsrc
  have hrU := fits_best (hY u) hr hrd
  have hk : network.routers[l.sender]? = some network.routers[u] := by
    rw [hls]; exact Array.getElem?_eq_getElem u.isLt
  have hk! : network.routers[l.sender]! = network.routers[u] := by
    rw [getElem!_def, hk]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  rw [hls, states_val] at hxs
  unfold linkB at hlink
  simp only [hk!, Array.all_eq_true'] at hlink
  have hr' := hlink r (hls ▸ hrU)
  simp only [blk, hrd, beq_self_eq_true, Bool.not_true, Bool.false_or,
    kindB_of ((hY u).2.2 r hr)] at hr'
  split at hr'
  · rename_i e he
    split at hr'
    · rename_i z hz
      simp only [Bool.and_eq_true, beq_iff_eq] at hr'
      obtain ⟨hzd, hnh⟩ := hr'
      have hex := exports_mem' hxs hpu (hlinks l hl).1 hr (by
        rcases hkeep with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hexpu, h.2⟩) he
      -- The next hop resolves in `v`'s main RIB.
      have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
        split at hnh
        · rename_i nh hnhz
          unfold coversB at hnh
          rw [Array.any_eq_true'] at hnh
          obtain ⟨c, hc', hcc⟩ := hnh
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcc
          obtain ⟨rs, hmain, hcov⟩ := hconn
          obtain ⟨y, hy, hyn, hyf⟩ := hcov c hc' hcc.1
          have := resolvable_mainRib hy hyf c.network.len.isLt (ip := nh)
            (by rw [hyn]; exact hcc.2)
          unfold resolvedIn
          rw [hnhz, hmain]
          simp [this]
        · cases hnh
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs (by rw [hls, states_val]; exact hxs)
        e hex z hz hres
      have hyd : y.network = dst := by
        have : (sourceKey y).1 = (sourceKey z).1 := by rw [hyk]
        simp only [sourceKey] at this
        rw [this, hzd]
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
      rw [← hbest] at hb
      have hbd : b.network = dst := hbn.trans hyd
      -- The best path enters the main RIB.
      have hbnr : b.nonRouting = false := by
        have := (uB_mem (router_ok v).2.2.2.2.2.1 (fits_best hinv hb hbd) hbd).2
        simp only [hv, beq_iff_eq, if_false, Bool.not_eq_true'] at this
        exact this
      have hblock := (router_ok v).2.1
      obtain ⟨others, hout, hmain⟩ := step_main_block hst hblock
        ((router_ok v).2.2.2.2.2.2.1 hv) (by rw [states_index, (router_ok v).1]; exact (hY v).1)
        (fun l _ => (states_inv hY l.sender).1) (fun l _ => (states_inv hY l.sender).1)
      simp only [hp] at hmain
      have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
        unfold exposed; simp [hmulti]
      rw [hexp] at hmain
      have hbf : b ∈ st.bgpBest.filter (fun x : Route => !x.nonRouting) :=
        Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩
      obtain ⟨y', hy', hy'n⟩ := mainRib_least (Array.mem_append_right others hbf) hbnr
      have hy'd : y'.network = dst := hy'n.trans hbd
      refine ⟨y', ?_, hy'd, Or.inl ?_⟩
      · rcases Array.mem_append.mp (mem_of_mem_mainRib hy') with h | h
        · exact absurd (by simp [InBlock, blk, hy'd]) (hout y' h)
        · exact (Array.mem_filter.mp h).1
      · rw [hmain]; exact isActive_mainRib hy'
    · simp at hr'
  · simp at hr'

end FatTree.Open.K4.Proof
