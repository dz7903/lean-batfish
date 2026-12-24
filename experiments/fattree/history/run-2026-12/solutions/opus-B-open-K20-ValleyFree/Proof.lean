import experiments.fattree.runs.trial.Data
import experiments.fattree.runs.trial.BlockRej

/-!
# The CB-graph, for any network that passes the checks of `Data`

`cbGraph` is a `SystemCBGraph` of `M.system` under `Open M`, from the checks `globalB`,
`edgesB` and `rootsB`:

* invariant: each router keeps the block `{dst}` in its menu `U v` (`KeepsBlock`);
* `Q v conn`: the router's main RIB is built from its base routes (every update does it);
* `Q v dst`: the router has a best path for the destination, active in its main RIB (for
  `edge0_0`, which originates it, just a best path).

`valley_free_of_checks` concludes the requirement with `SystemCBGraph.eventuallyStable`.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

variable {M : Network} {U : Nat → Array Route}

/-- The invariant. -/
def Inv (U : Nat → Array Route) (v : Fin M.size) (X : RouterState) : Prop :=
  KeepsBlock blk (U v.val) X

/-- The converged predicates. -/
def Qf (M : Network) : Fin M.size → Idx → RouterState → Prop
  | v, .conn, X => ∃ rs, X.main = mainRib rs ∧ ∀ b ∈ (M.routers[v]).base, b ∈ rs
  | v, .dst, X => ∃ r ∈ X.bgpBest, r.network = FatTree.dst ∧
      (v.val = e00 → (r.nonRouting = true ∨ 1 ≤ r.admin)) ∧
        (v.val ≠ e00 → (Rib.ofRoutes X.main).isActive r = true)

theorem blk_iff {n : Prefix} : blk n = true ↔ n = FatTree.dst := by
  simp [blk]

theorem states_keeps (hY : ∀ w, Inv (M := M) U w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (M.states Y k) := by
  unfold Network.states
  split
  · exact hY ⟨k, by assumption⟩
  · exact keepsBlock_empty

theorem states_self (Y : Fin M.size → RouterState) (v : Fin M.size) : M.states Y v.val = Y v := by
  unfold Network.states
  simp

theorem open_nh {v : Fin M.size} {x : Input} (hx : FatTree.Open M v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨network, asPath, communities, med, origin, h⟩ := hx a ha
  rw [h]; rfl

section checks
variable (hg : globalB M U = true)
include hg

theorem g_step : M.stepCheck = true := by
  simp only [globalB, Bool.and_eq_true] at hg; exact hg.1.1.1

theorem g_index (v : Fin M.size) : (M.routers[v]).index = v.val := by
  simp only [globalB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hg
  exact hg.1.1.2 v (List.mem_finRange v)

theorem g_block (v : Fin M.size) : M.blockRouterCheck blk U menu0 (M.routers[v]) = true := by
  simp only [globalB, Bool.and_eq_true, Array.all_eq_true'] at hg
  exact hg.1.2 _ (Array.getElem_mem _)

theorem g_rej (v : Fin M.size) : ∀ e ∈ (M.routers[v]).externalPeers, ∀ n, blk n = true →
    importRejects (M.routers[v]).config e.2 n = true := by
  simp only [globalB, Bool.and_eq_true, Array.all_eq_true'] at hg
  intro e he n hn
  rw [blk_iff.mp hn]
  exact hg.2 _ (Array.getElem_mem _) e he

theorem g_update (v : Fin M.size) (Y : Fin M.size → RouterState) {x : Input}
    (hx : FatTree.Open M v x) :
    ∃ st, (M.routers[v]).step M.routers (M.states Y) x = .ok st ∧ M.system.update v Y x = st :=
  update_ok M (g_step hg) v Y x (open_nh hx)

/-- Updates keep the invariant. -/
theorem g_inv (v : Fin M.size) (Y : Fin M.size → RouterState) {x : Input}
    (hx : FatTree.Open M v x) (hY : ∀ w, Inv U w (Y w)) : Inv U v (M.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := g_update hg v Y hx
  rw [heq]
  have h := step_block_rej hst (g_block hg v)
    (by rw [g_index hg v]; exact states_keeps hY _) (g_rej hg v)
    (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
  rw [g_index hg v] at h
  exact h

end checks

theorem mem_roots {r : Root M.size Idx} (hr : r ∈ roots M) :
    (r.own = [] ∧ r.concl = .conn) ∨ (r.own = [.conn] ∧ r.concl = .dst) := by
  simp only [roots, List.mem_append, List.mem_map, List.mem_filter] at hr
  rcases hr with ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

theorem keyMin_min {b : Route} (hb : keyMin b = true) (y : Route) :
    Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference b) = false := by
  simp only [keyMin, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
  simp [Rib.morePreferred, Rib.mainPreference, hb.1.1, hb.1.2]

theorem mem_main_of_conn {v : Fin M.size} {X : RouterState} (hc : Qf M v .conn X) {b : Route}
    (hb : b ∈ (M.routers[v]).base) (hk : keyMin b = true) : b ∈ X.main := by
  obtain ⟨rs, hrs, hsub⟩ := hc
  rw [hrs]
  refine mem_mainRib_of_min (hsub b hb) ?_ fun y _ _ _ => keyMin_min hk y
  simp only [keyMin, Bool.and_eq_true, Bool.not_eq_true'] at hk; exact hk.2

section checks
variable (hg : globalB M U = true)
include hg

/-- Every update builds the main RIB from the base routes. -/
theorem g_conn (v : Fin M.size) (Y : Fin M.size → RouterState) {x : Input}
    (hx : FatTree.Open M v x) : Qf M v .conn (M.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := g_update hg v Y hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  exact ⟨_, hmain, fun b hb => Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hb))))⟩

/-- A router that originates the destination has a best path for it. -/
theorem g_origin (v : Fin M.size) (hv : v.val = e00) (ho : originB M v = true)
    (Y : Fin M.size → RouterState) {x : Input} (hx : FatTree.Open M v x)
    (hc : Qf M v .conn (Y v)) : Qf M v .dst (M.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := g_update hg v Y hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  unfold originB at ho
  split at ho
  · rename_i p hp
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true', decide_eq_true_eq] at ho
    obtain ⟨⟨⟨⟨⟨hka, hann⟩, hagg⟩, hext⟩, hlinks⟩, ho⟩ := ho
    split at ho
    · rename_i pol hpol
      obtain ⟨b, hb, hbk⟩ := Array.any_eq_true'.mp ho
      simp only [Bool.and_eq_true] at hbk
      obtain ⟨hk, hy⟩ := hbk
      split at hy
      · rename_i y hred
        have hbm : b ∈ (M.states Y (M.routers[v]).index).main := by
          rw [g_index hg v, states_self]; exact mem_main_of_conn hc hb hk
        obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
        obtain ⟨c, hc, hcn⟩ := bgpCandidates_originated hcands hpol hbm hred
        obtain ⟨b', hb', hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
          (main := Rib.ofRoutes (M.states Y (M.routers[v]).index).main)
          (old := (M.states Y (M.routers[v]).index).bgp) hc
        have hadm := bgpCandidates_admin hcands hka hann hagg (m := 1) hext hlinks b'
          (mem_selectBgp (Or.inr hb'))
        have : st.bgpBest = (selectBgp (Bgp.ribSettings p)
            (Rib.ofRoutes (M.states Y (M.routers[v]).index).main)
            (M.states Y (M.routers[v]).index).bgp cands).2 := by rw [← hsel]
        refine ⟨b', this ▸ hb', ?_, fun _ => ?_, fun h => absurd hv h⟩
        · rw [hbn, hcn]; simpa [beq_iff_eq] using hy
        · cases hnr : b'.nonRouting
          · exact Or.inr (hadm hnr)
          · exact Or.inl rfl
      · cases hy
    · cases ho
  · cases ho

end checks

theorem passB_spec {rv : Router} {l : BgpLink} {e? : EvalM (Option Route)}
    (h : passB rv l e? = true) : ∃ e z, e? = .ok (some e) ∧
      Bgp.importRoute rv.config l.session e = .ok (some z) ∧ z.network = FatTree.dst ∧
      z.nextHop = .ip l.session.remoteIp := by
  unfold passB at h
  split at h
  · rename_i e
    split at h
    · rename_i z hz
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨e, z, rfl, hz, h.1, h.2⟩
    · cases h
  · cases h

theorem sameKey_spec {us : Array Route} (h : sameKeyB us = true) {y : Route} (hy : y ∈ us)
    (hyb : blk y.network = true) : y.nonRouting = false ∧
      ∀ z ∈ us, blk z.network = true → Rib.mainPreference y = Rib.mainPreference z := by
  unfold sameKeyB at h
  split at h
  · rename_i hn
    exact absurd (Array.find?_eq_none.mp hn y hy) (by simp [hyb])
  · rename_i y0 _
    simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
      beq_iff_eq] at h
    have hy' := (h y hy).resolve_left (by simp [hyb])
    refine ⟨hy'.1, fun z hz hzb => ?_⟩
    have hz' := (h z hz).resolve_left (by simp [hzb])
    rw [hy'.2, hz'.2]

theorem resolv_spec {r : Router} {ip : Ip} (h : resolvB r ip = true) {X : RouterState}
    {rs : Array Route} (hX : X.main = mainRib rs) (hsub : ∀ b ∈ r.base, b ∈ rs) :
    Bgp.resolvable (Rib.ofRoutes X.main) ip = true := by
  obtain ⟨b, hb, hk⟩ := Array.any_eq_true'.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hk
  obtain ⟨⟨hkm, hnf⟩, hnet⟩ := hk
  have hbm : b ∈ mainRib rs := by
    refine mem_mainRib_of_min (hsub b hb) ?_ fun y _ _ _ => keyMin_min hkm y
    simp only [keyMin, Bool.and_eq_true, Bool.not_eq_true'] at hkm; exact hkm.2
  rw [hX]
  exact resolvable_mainRib hbm hnf b.network.len.isLt hnet

section checks
variable (hg : globalB M U = true)
include hg

/-- **The CB-edge** from `u` to `v`. -/
theorem g_edge (u v : Fin M.size) (hb : edgeB M U u v = true)
    (Y : Fin M.size → RouterState) {x : Input} (hx : FatTree.Open M v x)
    (hY : ∀ w, Inv U w (Y w)) (hprem : Qf M u .dst (Y u)) (hc : Qf M v .conn (Y v)) :
    Qf M v .dst (M.system.update v Y x) := by
  have hinv' := g_inv hg v Y hx hY
  obtain ⟨st, hst, heq⟩ := g_update hg v Y hx
  rw [heq] at hinv' ⊢
  unfold edgeB at hb
  split at hb
  case h_2 => cases hb
  rename_i l p hl hp
  simp only [Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨hv0, hub⟩, hmp⟩, hap⟩, hres⟩, hbase⟩, hsame⟩, hall⟩ := hb
  have hv0 : v.val ≠ e00 := by simpa using hv0
  obtain ⟨pu, hpu⟩ := Option.isSome_iff_exists.mp hub
  have hap' : l.session.reverse.additionalPaths = false := by simpa using hap
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hlmem : l ∈ (M.routers[v]).bgpLinks := Array.mem_of_find?_eq_some hl
  have hls : l.sender = u.val := by simpa using Array.find?_some hl
  have hk : M.routers[l.sender]? = some (M.routers[u]) := by
    rw [hls]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hlmem hk
  have hxs0 := hxs
  have hXu : M.states Y l.sender = Y u := by rw [hls, states_self]
  rw [hXu] at hxs
  -- The route `v` receives from `u`.
  obtain ⟨e, z, he, hz, hzn, hznh⟩ : ∃ e z, e ∈ xs ∧
      Bgp.importRoute (M.routers[v]).config l.session e = .ok (some z) ∧ z.network = FatTree.dst ∧
      z.nextHop = .ip l.session.remoteIp := by
    obtain ⟨r, hr, hrn, hact⟩ := hprem
    have hrb : blk r.network = true := blk_iff.mpr hrn
    have hrU : r ∈ U u := (Every.ofKeeps (hY u)).2.2.1 r hr hrb
    have hr' := (Array.all_eq_true'.mp hall) r hrU
    simp only [hrb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hr'
    by_cases hu : u.val = e00
    · have hadm := hact.1 hu
      have hr' := hr'.resolve_left (fun h => h.1 hu)
      obtain ⟨_, hr'⟩ := hr'
      rcases hr' with ⟨hnr, hlt⟩ | ⟨⟨hself, hfr⟩, hpass⟩
      · rcases hadm with h | h
        · rw [hnr] at h; cases h
        · omega
      · obtain ⟨e, z, he', hz, hzn, hznh⟩ := passB_spec hpass
        have hself' : (r.bgp.map (·.receivedFrom)) = some .self := by
          simpa [selfB] using hself
        exact ⟨e, z, exports_mem_self hxs hpu hap' hfr hr hself' he', hz, hzn, hznh⟩
    · have hact := hact.2 hu
      have hr' := hr'.resolve_right (fun h => hu h.1)
      obtain ⟨e, z, he', hz, hzn, hznh⟩ := passB_spec hr'.2
      exact ⟨e, z, exports_mem hxs hpu hap' hr hact he', hz, hzn, hznh⟩
  -- It is a candidate: its next hop resolves.
  have hresolved : resolvedIn (Rib.ofRoutes (M.states Y (M.routers[v]).index).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp only [Bool.or_eq_true, beq_iff_eq]
    right
    rw [g_index hg v, states_self]
    obtain ⟨rs, hrs, hsub⟩ := hc
    exact resolv_spec hres hrs hsub
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hlmem _ hk xs hxs0 e he z hz
    hresolved
  have hyn : y.network = FatTree.dst := by
    rw [← hzn]; exact congrArg Prod.fst hyk
  obtain ⟨b', hb', hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (M.states Y (M.routers[v]).index).main)
    (old := (M.states Y (M.routers[v]).index).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (M.states Y (M.routers[v]).index).main)
      (M.states Y (M.routers[v]).index).bgp cands).2 := by rw [← hsel]
  rw [← hbest] at hb'
  rw [hyn] at hbn
  refine ⟨b', hb', hbn, fun h => absurd h hv0, fun _ => ?_⟩
  -- It is active in the main RIB.
  obtain ⟨others, hothers, hmain⟩ := step_main_block hst (g_block hg v)
    (by simpa [outsideB] using hbase)
    (states_keeps hY _) (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
  have hkeep := Every.ofKeeps hinv'
  have hbb : blk b'.network = true := blk_iff.mpr hbn
  have hbU : b' ∈ U v := hkeep.2.2.1 b' hb' hbb
  obtain ⟨hbnr, hbkey⟩ := sameKey_spec hsame hbU hbb
  have hmp' : (Bgp.ribSettings p).multipath = false := by simpa using hmp
  rw [hmain]
  apply isActive_mainRib
  simp only [hp] at *
  refine mem_mainRib_of_min ?_ hbnr ?_
  · refine Array.mem_append_right _ (Array.mem_filter.mpr ⟨?_, by simp [hbnr]⟩)
    simp [exposed, hmp', hb']
  · intro w hw hwn _
    rcases Array.mem_append.mp hw with hw | hw
    · exact absurd (show blk w.network = true by rw [hwn]; exact hbb) (hothers w hw)
    · have hw := (Array.mem_filter.mp hw).1
      have hwb : blk w.network = true := by rw [hwn]; exact hbb
      have hwU : w ∈ U v := by
        rcases mem_exposed hw with hw | hw
        · exact hkeep.2.1 w hw hwb
        · exact hkeep.2.2.1 w hw hwb
      rw [hbkey w hwU hwb]
      simp [Rib.morePreferred]

end checks

theorem mem_edges {e : Edge M.size Idx} (he : e ∈ edges M) :
    e.own = [.conn] ∧ e.concl = .dst := by
  simp only [edges, List.mem_filterMap, Option.map_eq_some_iff] at he
  obtain ⟨v, _, u, _, rfl⟩ := he
  exact ⟨rfl, rfl⟩

theorem upThenDownB_sound {l : List Nat} (h : upThenDownB l = true) : FatTree.UpThenDown l := by
  unfold upThenDownB at h
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, hk.1, hk.2⟩

theorem valleyFreeB_sound {i : Fin M.size} {r : Route} (h : valleyFreeB M i r = true) :
    FatTree.ValleyFree M i r := by
  unfold valleyFreeB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upThenDownB_sound h⟩
  · cases h

/-- **The CB-graph** of a network that passes the checks. -/
def cbGraph (hg : globalB M U = true) (he : edgesB M U = true) (hr : rootsB M = true) :
    SystemCBGraph M.system (FatTree.Open M) Idx ({} : RouterState) where
  Inv := Inv U
  Q := Qf M
  roots := roots M
  edges := edges M
  edge_ne e hmem := by
    have := List.all_eq_true.mp he e hmem
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    exact this.1.1
  inv_empty _ := keepsBlock_empty
  inv_update v Y x hx hY := g_inv hg v Y hx hY
  root_update r hmem Y x hx hY hown := by
    rcases mem_roots hmem with ⟨_, hc⟩ | ⟨ho, hc⟩
    · rw [hc]; exact g_conn hg r.router Y hx
    · rw [hc]
      have := List.all_eq_true.mp hr r hmem
      simp only [hc, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, reduceCtorEq,
        false_or] at this
      exact g_origin hg r.router this.1 this.2 Y hx (hown .conn (by simp [ho]))
  edge_update e hmem Y x hx hY hprem hown := by
    obtain ⟨ho, hc⟩ := mem_edges hmem
    rw [hc]
    have := List.all_eq_true.mp he e hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨⟨_, hp⟩, hb⟩ := this
    rw [hp] at hprem
    exact g_edge hg e.src e.dst hb Y hx hY hprem (hown .conn (by simp [ho]))

/-- **The requirement is eventually stable**, for a network that passes the checks. -/
theorem valley_free_of_checks (hg : globalB M U = true) (hv : vfAllB M U = true)
    (he : edgesB M U = true) (hr : rootsB M = true) (hc : connB M = true) :
    M.system.EventuallyStable (FatTree.Open M) M.init (FatTree.ValleyFree.Requirement M) := by
  refine (cbGraph hg he hr).eventuallyStable (fun _ => keepsBlock_empty) (targets M) ?_ _ ?_
  · intro f hf
    unfold connB at hc
    exact connected_of_mem_closure (of_decide_eq_true (List.all_eq_true.mp hc f hf))
  · intro Y hY hQ i
    have hQi := hQ (i, .dst) (by simp [targets])
    obtain ⟨r, hr, hrn, _⟩ := hQi
    refine ⟨⟨r, hr, hrn⟩, fun r' ⟨hr', hrn'⟩ => ?_⟩
    have hb : blk r'.network = true := blk_iff.mpr hrn'
    have hU : r' ∈ U i := (Every.ofKeeps (hY i)).2.2.1 r' hr' hb
    have := List.all_eq_true.mp hv i (List.mem_finRange i)
    simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at this
    exact valleyFreeB_sound ((this r' hU).resolve_left (by simp [hb]))

end FatTree.Trial
