import experiments.fattree.runs.trial.Facts

/-!
# The CB-graph and its verification conditions

For any network `N`, universe `U` and origin `o` that pass the checks (`allFacts`).
-/

namespace FatTree.Guarded.K12

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph Reasoning

section
variable {N : Network} {U : Nat → Array Route} {o : Nat}

theorem facts_parts (hF : allFacts N U o = true) : N.stepCheck = true ∧
    N.routers.all (routerFacts N U) = true ∧ originFacts N U o = true ∧ indexFacts N = true ∧
    connFacts N U o = true := by
  simp only [allFacts, Bool.and_eq_true] at hF
  exact ⟨hF.1.1.1.1, hF.1.1.1.2, hF.1.1.2, hF.1.2, hF.2⟩

theorem routerFacts_of (hF : allFacts N U o = true) (v : Fin N.size) :
    routerFacts N U N.routers[v] = true := by
  have h := (facts_parts hF).2.1
  simp only [Array.all_eq_true'] at h
  exact h _ (Array.getElem_mem _)

theorem index_eq (hF : allFacts N U o = true) (v : Fin N.size) : N.routers[v].index = v.val := by
  have h := (facts_parts hF).2.2.2.1
  simp only [indexFacts, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have := h v.val v.isLt
  simp only [Array.getElem?_eq_getElem v.isLt, Option.map_some, Option.some.injEq] at this
  exact this

theorem states_self (Y : Fin N.size → RouterState) (v : Fin N.size) :
    N.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

theorem dstBlock_iff {n : Prefix} : dstBlock n = true ↔ n = dst := by
  simp [dstBlock]

/-! ## The invariant and the converged predicates -/

variable (N U) in
def Inv (v : Fin N.size) (s : RouterState) : Prop :=
  KeepsBlock dstBlock (U v.val) s ∧ AllFwd s ∧ ∀ r ∈ s.bgpBest, bestLike r = true

variable (N) in
def Q (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, s => ∀ nh ∈ peerIps N.routers[v], Bgp.resolvable (Rib.ofRoutes s.main) nh = true
  | .dconn, s => ∃ y ∈ s.main, y.network = dst ∧ y.nonRouting = false
  | .reach, s => ∃ r ∈ s.bgpBest, r.network = dst ∧
      ((r.bgp.map (·.receivedFrom)) == some .self || (Rib.ofRoutes s.main).isActive r) = true

theorem states_inv {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U w (Y w)) (k : Nat) :
    KeepsBlock dstBlock (U k) (N.states Y k) ∧ AllFwd (N.states Y k) ∧
      ∀ r ∈ (N.states Y k).bgpBest, bestLike r = true := by
  unfold Network.states
  split
  · exact hY _
  · exact ⟨keepsBlock_empty, by simp [AllFwd, Every, RouterState.routes], by simp⟩

theorem update_spec (hF : allFacts N U o = true) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Quiet N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st ∧ N.system.update v Y x = st :=
  update_ok N (facts_parts hF).1 v Y x (by rw [show x = #[] from hx]; simp)

/-- The parts of `routerFacts`. -/
theorem routerFacts_parts (hF : allFacts N U o = true) (v : Fin N.size) :
    ∃ p, N.routers[v].bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
      p.aggregates = #[] ∧ N.routers[v].config.exportBgpFromBgpRib = true ∧
      N.routers[v].config.keepsAdmin = true ∧ N.routers[v].announcements = #[] ∧
      N.routers[v].externalPeers = #[] ∧
      (∀ l ∈ N.routers[v].bgpLinks,
        20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) ∧
      (∀ nh ∈ peerIps N.routers[v], coversB N.routers[v].base nh = true) ∧
      fwdRouterB N.routers[v] = true ∧
      N.blockRouterCheck dstBlock U menu0 N.routers[v] = true := by
  have h := routerFacts_of hF v
  unfold routerFacts at h
  simp only [Bool.and_eq_true, Array.all_eq_true', decide_eq_true_eq, Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, hexp⟩, hka⟩, hann⟩, hext⟩, hlinks⟩, hcov⟩, hfwd⟩, hblk⟩ := h
  split at hp
  · rename_i p hp'
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at hp
    exact ⟨p, hp', hp.1, hp.2, hexp, hka, hann, hext, hlinks, hcov, hfwd, hblk⟩
  · cases hp

/-- What an update produces satisfies the invariant. -/
theorem step_inv (hF : allFacts N U o = true) {v : Fin N.size} {Y : Fin N.size → RouterState}
    {x : Input} (hx : Quiet N v x) (hY : ∀ w, Inv N U w (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) x = .ok st) :
    Inv N U v st := by
  obtain ⟨p, hp, _, hagg, _, hka, hann, hext, hlinks, _, hfwd, hblk⟩ := routerFacts_parts hF v
  have hx' : x = #[] := hx
  subst hx'
  refine ⟨?_, ?_, ?_⟩
  · have := step_block hst hblk (by rw [index_eq hF, states_self]; exact (hY v).1)
      (by simp) (fun l _ => (states_inv hY l.sender).1) (fun l _ => (states_inv hY l.sender).1)
      (fun l _ => (states_inv hY l.sender).1)
    rw [index_eq hF] at this
    exact this
  · exact step_fwd hst hfwd (fun k => (states_inv hY k).2.1) (by simp)
  · intro r hr
    obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
    obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
    have hr' : r ∈ cands := mem_selectBgp (Or.inr (by rw [← heq]; exact hr))
    have := bgpCandidates_admin hc hka hann hagg (m := 20) (by simp only [Fin.getElem_fin] at hext; simp [hext]) hlinks r hr'
    simp only [bestLike, Bool.or_eq_true, decide_eq_true_eq]
    cases h : r.nonRouting
    · exact Or.inr (this h)
    · exact Or.inl rfl

/-! ## Helpers -/

theorem mainRib_nonRouting {rs : Array Route} {y : Route} (h : y ∈ mainRib rs) :
    y.nonRouting = false := by
  unfold mainRib at h
  have := (Array.mem_filter.mp (mem_bestBy h)).2
  simpa using this

theorem resolvable_of_mem {st : RouterState} {rs : Array Route} (hmain : st.main = mainRib rs)
    (hall : Every Fwd st.main) {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false) {nh : Ip}
    {len : Nat} (hl : len < 33) (hnet : c.network = Prefix.make nh ⟨len, hl⟩) :
    Bgp.resolvable (Rib.ofRoutes st.main) nh = true := by
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨c, hc, hnet, hnr⟩
  have hf : y.nonForwarding = false := hall y (hmain ▸ hy)
  rw [hmain]
  exact resolvable_mainRib hy hf hl hyn

theorem coversB_spec {rs : Array Route} {nh : Ip} (h : coversB rs nh = true) :
    ∃ c ∈ rs, c.nonRouting = false ∧ ∃ len, ∃ hl : len < 33, c.network = Prefix.make nh ⟨len, hl⟩ := by
  simp only [coversB, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    List.mem_range] at h
  obtain ⟨c, hc, ⟨hnr, _⟩, len, hlen, hif⟩ := h
  rw [dif_pos hlen] at hif
  exact ⟨c, hc, hnr, len, hlen, by simpa using hif⟩

theorem exposed_single {st : Bgp.RibSettings} (h : st.multipath = false) (kept best : Array Route) :
    exposed st kept best = best := by
  simp [exposed, h]

theorem fits_mem {U : Array Route} {s : RouterState} (h : KeepsBlock dstBlock U s) {r : Route}
    (hr : r ∈ s.main ∨ r ∈ s.bgp ∨ r ∈ s.bgpBest) (hn : r.network = dst) : r ∈ U :=
  h.1 r (by simp only [Array.mem_append]; rcases hr with hr | hr | hr <;> simp [hr])
    (dstBlock_iff.mpr hn)

/-! ## The roots -/

theorem conn_root (hF : allFacts N U o = true) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : Quiet N v x) (hY : ∀ w, Inv N U w (Y w)) :
    Q N v .conn (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_spec hF v Y x hx
  rw [heq]
  have hinv := step_inv hF hx hY hst
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨_, _, _, _, _, _, _, _, _, hcov, _, _⟩ := routerFacts_parts hF v
  intro nh hnh
  obtain ⟨c, hc, hnr, len, hl, hnet⟩ := coversB_spec (hcov nh hnh)
  exact resolvable_of_mem hmain (AllFwd.tables hinv.2.1).1
    (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hc))))) hnr hl hnet

theorem origin_router (hF : allFacts N U o = true) {v : Fin N.size} (hv : toFin N o = some v) :
    o = v.val := by
  unfold toFin at hv
  split at hv
  · cases hv; rfl
  · cases hv

theorem originFacts_parts (hF : allFacts N U o = true) {v : Fin N.size} (hv : toFin N o = some v) :
    ∃ p, N.routers[v].bgp = some p ∧
      (∃ c ∈ N.routers[v].base, c.network = dst ∧ c.nonRouting = false) ∧
      (∀ x ∈ U v.val, x.network = dst → x.nonRouting = false → redistOk N.routers[v] p x = true) ∧
      (∀ x ∈ U v.val, x.network = dst → bestLike x = true →
        (x.bgp.map (·.receivedFrom)) = some .self) := by
  have h := (facts_parts hF).2.2.1
  have ho := origin_router hF hv
  subst ho
  unfold originFacts at h
  rw [Array.getElem?_eq_getElem v.isLt] at h
  dsimp only at h
  split at h
  · rename_i p hp
    simp only [Bool.and_eq_true, Array.any_eq_true', Array.all_eq_true', Bool.or_eq_true,
      Bool.not_eq_true', dstBlock_iff, beq_iff_eq] at h
    obtain ⟨⟨⟨c, hc, hcn, hcr⟩, h2⟩, h3⟩ := h
    refine ⟨p, by simpa using hp, ⟨c, by simpa using hc, hcn, hcr⟩, ?_, ?_⟩
    · intro x hx hxn hxr
      rcases h2 x hx with (h | h) | h
      · simp [dstBlock, hxn] at h
      · rw [hxr] at h; cases h
      · simpa using h
    · intro x hx hxn hxb
      rcases h3 x hx with (h | h) | h
      · simp [dstBlock, hxn] at h
      · rw [hxb] at h; cases h
      · exact h
  · cases h

theorem dconn_root (hF : allFacts N U o = true) {v : Fin N.size} (hv : toFin N o = some v)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Quiet N v x) :
    Q N v .dconn (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_spec hF v Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨_, _, ⟨c, hc, hcn, hcr⟩, _, _⟩ := originFacts_parts hF hv
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨c, Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hc)))), hcn, hcr⟩
  exact ⟨y, hmain ▸ hy, hyn, mainRib_nonRouting hy⟩

theorem reach_root (hF : allFacts N U o = true) {v : Fin N.size} (hv : toFin N o = some v)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Quiet N v x) (hY : ∀ w, Inv N U w (Y w))
    (hown : Q N v .dconn (Y v)) :
    Q N v .reach (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_spec hF v Y x hx
  rw [heq]
  have hinv := step_inv hF hx hY hst
  obtain ⟨p, hp, _, hredist, hself⟩ := originFacts_parts hF hv
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨y, hy, hyn, hyr⟩ := hown
  have hyU : y ∈ U v.val := fits_mem (hY v).1 (Or.inl hy) hyn
  have hro := hredist y hyU hyn hyr
  simp only [redistOk, List.any_eq_true] at hro
  obtain ⟨⟨name, mech⟩, hm, hro⟩ := hro
  split at hro
  · rename_i pol hpol
    split at hro
    · rename_i L hL
      rw [index_eq hF, states_self] at hc
      obtain ⟨z, hz, hzn⟩ := bgpCandidates_orig hc (by simpa [bgpOrigination] using hm) hpol hy hL
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hz
      have hb' : b ∈ st.bgpBest := by
        have := congrArg Prod.snd hsel
        simp only [] at this
        rw [this, index_eq hF, states_self]; exact hb
      have hbdst : b.network = dst := by
        rw [hbn, hzn, redistribute_network hL, hyn]
      have hbU : b ∈ U v.val := fits_mem hinv.1 (Or.inr (Or.inr hb')) hbdst
      refine ⟨b, hb', hbdst, ?_⟩
      rw [hself b hbU hbdst (hinv.2.2 b hb')]
      simp
    · cases hro
  · cases hro

/-! ## The edges -/

theorem mem_cbEdges {e : Edge N.size Idx} (he : e ∈ cbEdges N U) :
    ∃ v : Fin N.size, ∃ l ∈ N.routers[v].bgpLinks, ∃ u : Fin N.size,
      receiverCheck U v.val N.routers[v] = true ∧ linkCheck N U N.routers[v] l = true ∧
      l.sender ≠ v.val ∧ toFin N l.sender = some u ∧
      e = { src := u, prem := .reach, dst := v, own := [.conn], concl := .reach } := by
  rw [cbEdges, List.mem_flatMap] at he
  obtain ⟨v, _, hv⟩ := he
  by_cases hrc : receiverCheck U v.val N.routers[v] = true
  · rw [if_pos hrc, List.mem_flatMap] at hv
    obtain ⟨l, hl, hv⟩ := hv
    by_cases hlc : (linkCheck N U N.routers[v] l && l.sender != v.val) = true
    · rw [if_pos hlc] at hv
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hlc
      cases hu : toFin N l.sender with
      | none => rw [hu] at hv; simp at hv
      | some u =>
        rw [hu] at hv
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton] at hv
        exact ⟨v, l, Array.mem_toList_iff.mp hl, u, hrc, hlc.1, hlc.2, hu, hv⟩
    · rw [if_neg hlc] at hv; cases hv
  · rw [if_neg hrc] at hv; cases hv

theorem toFin_val {i : Nat} {u : Fin N.size} (h : toFin N i = some u) : u.val = i := by
  unfold toFin at h
  split at h
  · cases h; rfl
  · cases h

theorem reach_edge (hF : allFacts N U o = true) {v u : Fin N.size} {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) (hrc : receiverCheck U v.val N.routers[v] = true)
    (hlc : linkCheck N U N.routers[v] l = true) (hu : toFin N l.sender = some u)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Quiet N v x) (hY : ∀ w, Inv N U w (Y w))
    (hQ : Q N u .reach (Y u)) (hconn : Q N v .conn (Y v)) :
    Q N v .reach (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_spec hF v Y x hx
  rw [heq]
  have hinv := step_inv hF hx hY hst
  have hlu : l.sender = u.val := (toFin_val hu).symm
  obtain ⟨p, hp, hmp, _, _, _, _, _, _, _, _, hblk⟩ := routerFacts_parts hF v
  obtain ⟨pk, hpk, _, _, hexpk, _, _, _, _, _, _, _⟩ := routerFacts_parts hF u
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  rw [index_eq hF, states_self] at hc hsel
  have hk : N.routers[l.sender]? = some N.routers[u] := by
    rw [hlu, Array.getElem?_eq_getElem u.isLt]; rfl
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hxs0 := hxs
  rw [hlu, states_self] at hxs
  obtain ⟨r, hr, hrn, hkeep⟩ := hQ
  have hrU : r ∈ U u.val := fits_mem (hY u).1 (Or.inr (Or.inr hr)) hrn
  have hbl : bestLike r = true := (hY u).2.2 r hr
  unfold linkCheck at hlc
  rw [hk] at hlc
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true] at hlc
  obtain ⟨hap, hall⟩ := hlc
  have hsend : sendOk N.routers[u] N.routers[v] l r = true := by
    rcases hall r (hlu ▸ hrU) with (h | h) | h
    · simp [dstBlock, hrn] at h
    · rw [hbl] at h; cases h
    · exact h
  unfold sendOk at hsend
  split at hsend
  · rename_i e he
    split at hsend
    · rename_i z hz
      have hkeep' : (l.session.reverse.advertiseInactive ||
          (N.routers[u].config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
          Bgp.isReflectable r pk.clientToClientReflection l.session.reverse ||
          (Rib.ofRoutes (Y u).main).isActive r) = true := by
        simp only [Bool.or_eq_true] at hkeep
        rcases hkeep with h | h
        · simp only [h, hexpk, Bool.and_self, Bool.or_true, Bool.true_or]
        · simp [h]
      have hex := exports_mem_keep hxs hpk hap hr hkeep' he
      have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
        unfold nhOk at hsend
        unfold resolvedIn
        split
        · rename_i nh hnh
          rw [hnh] at hsend
          simp only [Bool.or_eq_true] at hsend ⊢
          rcases hsend with h | h
          · exact Or.inl h
          · exact Or.inr (hconn nh (by simpa using h))
        · rfl
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs0 e hex z hz hres
      have hyn : y.network = dst := by
        have := congrArg Prod.fst hyk
        simp only [sourceKey] at this
        rw [this, (importRoute_network hz).1, (exportRoute_network he).1, hrn]
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
      have hb' : b ∈ st.bgpBest := by
        have := congrArg Prod.snd hsel
        simp only [] at this
        rw [this]; exact hb
      have hbdst : b.network = dst := hbn.trans hyn
      -- the main RIB
      unfold receiverCheck at hrc
      simp only [Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at hrc
      obtain ⟨hbase, hrnr⟩ := hrc
      have hbU : b ∈ U v.val := fits_mem hinv.1 (Or.inr (Or.inr hb')) hbdst
      have hbnr : b.nonRouting = false := by
        rcases hrnr b hbU with h | h
        · simp [dstBlock, hbdst] at h
        · exact h
      obtain ⟨others, hoth, hmain⟩ := step_main_block hst hblk (Array.all_eq_true'.mpr hbase)
        (by rw [index_eq hF, states_self]; exact (hY v).1)
        (fun l _ => (states_inv hY l.sender).1) (fun l _ => (states_inv hY l.sender).1)
      simp only [hp, exposed_single hmp] at hmain
      have hbin : b ∈ others ++ st.bgpBest.filter (!·.nonRouting) :=
        Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hbnr]⟩)
      obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty ⟨b, hbin, hbdst, hbnr⟩
      have hy'best : y' ∈ st.bgpBest := by
        rcases Array.mem_append.mp (mem_mainRib hy') with h | h
        · exact absurd (dstBlock_iff.mpr hy'n) (hoth y' h)
        · exact (Array.mem_filter.mp h).1
      refine ⟨y', hy'best, hy'n, ?_⟩
      rw [hmain, isActive_mainRib hy']
      simp
    · cases hsend
  · cases hsend

/-! ## The CB-graph -/

theorem inv_empty' (v : Fin N.size) : Inv N U v {} :=
  ⟨keepsBlock_empty, by simp [AllFwd, Every, RouterState.routes], by simp⟩

/-- The CB-graph of the network: `conn` at every router and `dconn` at the origin are roots;
the origin's `reach` is a root from its `dconn`; `reach` crosses each link that passes
`linkCheck` towards a router that passes `receiverCheck`. -/
def graph (hF : allFacts N U o = true) : SystemCBGraph N.system (Quiet N) Idx {} where
  Inv := Inv N U
  Q := Q N
  roots := cbRoots N o
  edges := cbEdges N U
  edge_ne e he := by
    obtain ⟨v, l, _, u, _, _, hne, hu, rfl⟩ := mem_cbEdges he
    intro h
    apply hne
    rw [← toFin_val hu]
    exact congrArg Fin.val h
  inv_empty := inv_empty'
  inv_update v Y x hx hY := by
    obtain ⟨st, hst, heq⟩ := update_spec hF v Y x hx
    rw [heq]
    exact step_inv hF hx hY hst
  root_update r hr Y x hx hY hown := by
    simp only [cbRoots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_flatMap] at hr
    rcases hr with ⟨v, rfl⟩ | ⟨v, hv, hr⟩
    · exact conn_root hF v Y x hx hY
    · cases hov : toFin N o with
      | none => rw [hov] at hv; cases hv
      | some w =>
        rw [hov] at hv
        simp only [Option.mem_toList, Option.some.injEq] at hv
        subst hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact dconn_root hF hov Y x hx
        · exact reach_root hF hov Y x hx hY (hown .dconn (by simp))
  edge_update e he Y x hx hY hQ hown := by
    obtain ⟨v, l, hl, u, hrc, hlc, _, hu, rfl⟩ := mem_cbEdges he
    exact reach_edge hF hl hrc hlc hu Y x hx hY hQ (hown .conn (by simp))

/-- The requirement follows from every router's `reach`. -/
theorem requirement_of (Y : Fin N.size → RouterState)
    (hQ : ∀ f ∈ (List.finRange N.size).map (·, Idx.reach), Q N f.1 f.2 (Y f.1)) :
    Reach.Requirement N Y := by
  intro i
  obtain ⟨r, hr, hrn, _⟩ := hQ (i, .reach) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  exact ⟨r, hr, hrn⟩

theorem reach_of_facts (hF : allFacts N U o = true) :
    N.system.EventuallyStable (Quiet N) N.init (Reach.Requirement N) := by
  refine (graph hF).eventuallyStable (X := N.init) (fun v => inv_empty' v)
    ((List.finRange N.size).map (·, Idx.reach)) ?_ _ fun Y _ hQ => requirement_of Y hQ
  intro f hf
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
  have h := (facts_parts hF).2.2.2.2
  simp only [connFacts, List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies] at h
  exact connected_of_mem_closure (h v)

end

end FatTree.Guarded.K12
