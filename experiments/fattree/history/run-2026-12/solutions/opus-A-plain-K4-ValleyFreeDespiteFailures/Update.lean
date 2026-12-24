import experiments.fattree.runs.trial.Facts

/-! One router's update: the invariant, and what it selects for the destination. -/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

theorem size_eq : network.size = 20 := by native_decide

/-- The per-router invariant. -/
def Inv (i : Fin network.size) (x : RouterState) : Prop := KeepsBlock blk (U i) x ∧ AllFwd x

/-- The main RIB of a state some update computed. -/
def OldOk (i : Fin network.size) (x : RouterState) : Prop :=
  ∃ rest, x.main = mainRib ((R i).base ++ rest)

/-- A router at distance `d` selects for the destination only routes of length at most `d`, and
one it sends on. -/
def G (d : Nat) (x : RouterState) : Prop :=
  (∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ r.bgp.isSome = true ∧
     ((r.bgp.map (·.receivedFrom)) = some .self ∨ (Rib.ofRoutes x.main).isActive r = true)) ∧
  ∀ r ∈ x.bgpBest ++ x.main, r.network = FatTree.dst → plen r ≤ d

theorem blk_iff {p : Prefix} : blk p = true ↔ p = FatTree.dst := by
  simp [blk]

theorem states_keeps {Y : Fin network.size → RouterState} (h : ∀ k, Inv k (Y k)) (n : Nat) :
    KeepsBlock blk (U n) (network.states Y n) := by
  unfold Network.states
  split
  · exact (h _).1
  · exact keepsBlock_empty

theorem states_fwd {Y : Fin network.size → RouterState} (h : ∀ k, Inv k (Y k)) (n : Nat) :
    AllFwd (network.states Y n) := by
  unfold Network.states
  split
  · exact (h _).2
  · simp [AllFwd, RouterState.routes, Every]

theorem states_self (i : Fin network.size) (Y : Fin network.size → RouterState) :
    network.states Y (R i).index = Y i := by
  rw [(facts i).index]
  simp [Network.states, i.isLt]

theorem update_step (i : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, (R i).step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update i Y #[] = st :=
  update_ok network stepCheck_ok i Y #[] (by simp)

theorem inv_update (i : Fin network.size) (Y : Fin network.size → RouterState)
    (h : ∀ k, Inv k (Y k)) : Inv i (network.system.update i Y #[]) := by
  obtain ⟨st, hst, he⟩ := update_step i Y
  rw [he]
  refine ⟨?_, step_fwd hst (fwd_of i) (states_fwd h) (by simp)⟩
  have := step_block (block := blk) (U := U) (menu := fun _ _ => #[]) hst (block_of i)
    (by rw [states_self]; rw [(facts i).index]; exact (h i).1) (by simp)
    (fun l _ => states_keeps h _) (fun l _ => states_keeps h _) (fun l _ => states_keeps h _)
  rwa [(facts i).index] at this

theorem oldOk_step {i : Fin network.size} {X : Nat → RouterState} {st : RouterState}
    (h : (R i).step network.routers X #[] = .ok st) : OldOk i st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  rw [Array.append_assoc, Array.append_assoc, Array.append_assoc, Array.append_assoc] at hmain
  exact ⟨_, hmain⟩

theorem oldOk_update (i : Fin network.size) (Y : Fin network.size → RouterState) :
    OldOk i (network.system.update i Y #[]) := by
  obtain ⟨st, hst, he⟩ := update_step i Y
  rw [he]; exact oldOk_step hst

theorem nonRouting_of_mainRib {rs : Array Route} {x : Route} (h : x ∈ mainRib rs) :
    x.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_bestBy h)).2
  simpa using this

theorem resolves_of {i : Fin network.size} {x : RouterState} (hold : OldOk i x) (hfwd : AllFwd x)
    {z : Route} (h : resolvesB (R i) z = true) : resolvedIn (Rib.ofRoutes x.main) z = true := by
  unfold resolvesB at h
  unfold resolvedIn
  split
  · rename_i nh hnh
    rw [hnh] at h
    simp only [Array.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    obtain ⟨k, hk, hnet, hnr⟩ := h
    obtain ⟨rest, hrest⟩ := hold
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := (R i).base ++ rest)
      ⟨_, Array.mem_append_left _ (Array.getElem_mem hk), hnet, hnr⟩
    have hf : y.nonForwarding = false := hfwd.tables.1 y (by rw [hrest]; exact hy)
    rw [hrest, resolvable_mainRib hy hf (by decide) hyn]
    simp
  · rfl


theorem linkB_spec {i : Fin network.size} {l : BgpLink} (h : linkB i l = true) {x : Route}
    (hx : x ∈ U l.sender) (hxin : blk x.network = true) {z : Route}
    (hz : z ∈ sendOne network.routers[i] l x) :
    i.val ≠ 12 ∧ (z.bgp.map (·.receivedFrom)) = some (.ip l.session.remoteIp) ∧
      plen z ≤ plen x + 1 := by
  unfold linkB at h
  simp only [Array.all_eq_true_iff_forall_mem] at h
  have := h x hx
  simp only [hxin, Bool.not_true, Bool.false_or, Array.all_eq_true_iff_forall_mem] at this
  have := this z hz
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem exportB_spec {i : Fin network.size} {l : BgpLink} (h : exportB i l = true)
    (hd : dist l.sender + 1 = dist i) {x : Route} (hx : x ∈ U l.sender)
    (hxin : blk x.network = true) (hlen : plen x ≤ dist l.sender) (hb : x.bgp.isSome = true) :
    ∃ k e z, network.routers[l.sender]? = some k ∧
      Bgp.exportRoute k.config l.session.reverse x = .ok (some e) ∧
      Bgp.importRoute network.routers[i].config l.session e = .ok (some z) ∧
      resolvesB network.routers[i] z = true ∧ blk z.network = true := by
  unfold exportB at h
  simp only [hd, bne_self_eq_false, Bool.false_or, Array.all_eq_true_iff_forall_mem] at h
  have := h x hx
  simp only [hxin, hb, Bool.not_true, Bool.false_or] at this
  have hlt : decide (dist l.sender < plen x) = false := by simp; omega
  rw [hlt, Bool.false_or] at this
  split at this
  · rename_i k hk
    split at this
    · rename_i e he
      split at this
      · rename_i z hz
        simp only [Bool.false_or, Bool.and_eq_true] at this
        exact ⟨k, e, z, hk, he, hz, this.1, this.2⟩
      · cases this
    · cases this
  · cases this

theorem dom_spec {i : Fin network.size} (h : domB i = true) {c s : Route} (hc : c ∈ U i)
    (hs : s ∈ U i) (hcn : c.network = FatTree.dst) (hsn : s.network = FatTree.dst)
    (hcl : ¬ plen c ≤ dist i) (hsl : plen s ≤ dist i) :
    Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 ∧ (c.bgp.getD {}).isTrackableLocal = false ∧
      (s.bgp.getD {}).isTrackableLocal = false := by
  unfold domB at h
  simp only [Array.all_eq_true_iff_forall_mem] at h
  have := h c hc
  have hcin : blk c.network = true := blk_iff.mpr hcn
  have hcl' : decide (plen c ≤ dist i) = false := by simpa using hcl
  simp only [hcin, hcl', Bool.not_true, Bool.false_or, Array.all_eq_true_iff_forall_mem] at this
  have := this s (Array.mem_filter.mpr ⟨hs, by simp [shortB, blk_iff.mpr hsn, hsl]⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem learn_spec {i : Fin network.size} (hi : i.val ≠ 12) :
    (R i).base.all (outsideB blk ·.network) = true ∧
    (∀ x ∈ U i, blk x.network = true →
      x.bgp.isSome = true ∧ x.isBgpRoute = true ∧ x.nonRouting = false) ∧
    domB i = true ∧ ∀ l ∈ (R i).bgpLinks, exportB i l = true := by
  have h := (facts i).learn hi
  unfold learnB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, ?_, h3, Array.all_eq_true_iff_forall_mem.mp h4⟩
  intro x hx hxin
  have := Array.all_eq_true_iff_forall_mem.mp h2 x hx
  simp only [hxin, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem bgpBlock_of (i : Fin network.size) :
    bgpBlockB network blk U (fun _ _ => #[]) (R i) = true := by
  have := block_of i
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at this
  exact this.2

theorem links_of (i : Fin network.size) :
    (R i).bgpLinks.all (fun l =>
      match network.routers[l.sender]? with
      | some k =>
        !l.session.reverse.additionalPaths &&
          l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network) &&
          inU blk (U l.sender) (sendFitsB blk (U (R i).index) k l.session.reverse (R i).config
            l.session)
      | none => true) = true := by
  have := bgpBlock_of i
  simp only [bgpBlockB, Bool.and_eq_true] at this
  exact this.2

theorem exposed_best {p : BgpProcess} (h : (Bgp.ribSettings p).multipath = false)
    (kept best : Array Route) : exposed (Bgp.ribSettings p) kept best = best := by
  unfold exposed; simp [h]


/-- The routes of a neighbor's best paths and main RIB are among its `U`. -/
theorem bestOrMain_U {Y : Fin network.size → RouterState} (hinv : ∀ k, Inv k (Y k)) (n : Nat)
    {x : Route} (hx : x ∈ (network.states Y n).bgpBest ++ (network.states Y n).main)
    (hxin : blk x.network = true) : x ∈ U n := by
  have hk := Every.ofKeeps (states_keeps hinv n)
  rcases Array.mem_append.mp hx with hx | hx
  · exact hk.2.2.1 x hx hxin
  · exact hk.1 x hx hxin

set_option maxHeartbeats 1000000 in
/-- **A learning router.** When router `i` reads a neighbor `l.sender` one hop closer to the
origin that satisfies `G`, its update satisfies `G` at its own distance. -/
theorem upd_learn (i : Fin network.size) (hi : i.val ≠ 12) (l : BgpLink) (hl : l ∈ (R i).bgpLinks)
    (hd : dist l.sender + 1 = dist i) (Y : Fin network.size → RouterState)
    (hinv : ∀ k, Inv k (Y k)) (hold : OldOk i (Y i))
    (hj : G (dist l.sender) (network.states Y l.sender)) :
    G (dist i) (network.system.update i Y #[]) := by
  obtain ⟨st, hst, he⟩ := update_step i Y
  rw [he]
  have hinvst : Inv i st := by rw [← he]; exact inv_update i Y hinv
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  rw [states_self] at hbgp
  obtain ⟨p, hp, hagg, hmp⟩ := (facts i).bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).2 := by
    rw [← hsel]
  have hkeepI : KeepsBlock blk (U (R i).index) (Y i) := by rw [(facts i).index]; exact (hinv i).1
  have hfits : Every (Fits blk (U i)) cands := by
    have := bgpCandidates_block (menu := fun _ _ => #[]) hp hc (bgpBlock_of i) hkeepI
      (by simp) (fun l _ => states_keeps hinv _)
    rwa [(facts i).index] at this
  obtain ⟨hbase, hUi, hdom, hexp⟩ := learn_spec hi
  -- the neighbor's route, sent and imported
  obtain ⟨⟨r, hr, hrn, hrb, hkeep⟩, hjlen⟩ := hj
  have hrin : blk r.network = true := blk_iff.mpr hrn
  have hrU : r ∈ U l.sender := bestOrMain_U hinv _ (Array.mem_append_left _ hr) hrin
  obtain ⟨k, e, z, hk, hre, hz, hzres, hzin⟩ := exportB_spec (hexp l hl) hd hrU hrin
    (hjlen r (Array.mem_append_left _ hr) hrn) hrb
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hsnd := (facts i).sender l hl
  have hkR : k = R ⟨l.sender, hsnd⟩ := by
    simp only [R, Fin.getElem_fin]
    rw [Array.getElem?_eq_getElem hsnd] at hk
    exact (Option.some.inj hk).symm
  have hlinks := links_of i
  have hlk := Array.all_eq_true_iff_forall_mem.mp hlinks l hl
  rw [hk] at hlk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlk
  obtain ⟨⟨hadd, _⟩, _⟩ := hlk
  have hem : e ∈ xs := by
    obtain ⟨pk, hpk, _, _⟩ := (facts ⟨l.sender, hsnd⟩).bgp
    refine exports_mem' hxs (p := pk) (by rw [hkR]; exact hpk) hadd hr ?_ hre
    rcases hkeep with h1 | h2
    · exact Or.inl ⟨by rw [hkR]; exact (facts _).exportRib, h1⟩
    · exact Or.inr h2
  have hres : resolvedIn (Rib.ofRoutes (Y i).main) z = true :=
    resolves_of hold (hinv i).2 hzres
  obtain ⟨y, hy, hyz⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs e hem z hz hres
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyz
    simp only [sourceKey] at this
    rw [this]; exact blk_iff.mp hzin
  have hyin : blk y.network = true := blk_iff.mpr hyn
  -- the candidate is short
  have hzl := linkB_spec ((facts i).link l hl) hrU hrin (mem_sendOne hk (Or.inl hre) hz)
  have hylen : plen y ≤ dist i := by
    rcases cand_trace hc (facts i).ann hagg hlinks hy hyin with
        ⟨pol, mech, x, hx, hred⟩ | ⟨l', hl', x, hx, hxin, hyx⟩
    · exfalso
      have hxin : blk x.network = true := by rw [← redistribute_network hred]; exact hyin
      have hxU : x ∈ U i := by
        have := (Every.ofKeeps hkeepI).1 x hx hxin
        rwa [(facts i).index] at this
      rw [redistribute_bgpRoute (hUi x hxU hxin).2.1] at hred
      cases hred
    · have hxU := bestOrMain_U hinv _ hx hxin
      have hyl := linkB_spec ((facts i).link l' hl') hxU hxin hyx
      have hsrc : l'.sender = l.sender := by
        apply (facts i).remote l' hl' l hl
        have := congrArg (fun q => q.2.1) hyz
        simp only [sourceKey] at this
        rw [hyl.2.1, hzl.2.1] at this
        simpa using this
      rw [hsrc] at hx
      have := hjlen x hx (blk_iff.mp hxin)
      omega
  -- every best path is short
  have hshort : ∀ x ∈ st.bgpBest, x.network = FatTree.dst → plen x ≤ dist i := by
    rw [hbest]
    refine selectBgp_dominant (S := fun x => plen x ≤ dist i) ⟨y, hy, hyn, hylen⟩ ?_
    intro c hc' hcn hcS s hs hsn hsS igp arr
    have hcU := hfits c hc' (blk_iff.mpr hcn)
    have hsU := hfits s hs (blk_iff.mpr hsn)
    obtain ⟨h1, h2, h3, h4⟩ := dom_spec hdom hcU hsU hcn hsn hcS hsS
    exact Bgp.beats_of_prefCmp _ h4 h3 h1 h2 igp arr
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy
  rw [← hbest] at hb
  rw [hyn] at hbn
  -- the main RIB
  obtain ⟨others, hothers, hmain⟩ := step_main_block (menu := fun _ _ => #[]) hst (block_of i)
    hbase (by rw [states_self]; exact hkeepI) (fun l _ => states_keeps hinv _) (fun l _ => states_keeps hinv _)
  rw [hp] at hmain
  dsimp only at hmain
  rw [exposed_best hmp] at hmain
  have hmainBest : ∀ x ∈ st.main, x.network = FatTree.dst → x ∈ st.bgpBest := by
    intro x hx hxn
    rw [hmain] at hx
    rcases Array.mem_append.mp (mem_mainRib hx) with h | h
    · exact absurd (blk_iff.mpr hxn) (hothers x h)
    · exact (Array.mem_filter.mp h).1
  have hbU : b ∈ U i := by
    have hbc : b ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hb))
    exact hfits b hbc (blk_iff.mpr hbn)
  have hbnr := (hUi b hbU (blk_iff.mpr hbn)).2.2
  obtain ⟨w, hw, hwn⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn, hbnr⟩
  have hwm : w ∈ st.main := by rw [hmain]; exact hw
  have hwb := hmainBest w hwm hwn
  have hwU : w ∈ U i := (Every.ofKeeps hinvst.1).2.2.1 w hwb (blk_iff.mpr hwn)
  refine ⟨⟨w, hwb, hwn, (hUi w hwU (blk_iff.mpr hwn)).1, Or.inr ?_⟩, ?_⟩
  · rw [hmain]; exact isActive_mainRib hw
  · intro x hx hxn
    rcases Array.mem_append.mp hx with hx | hx
    · exact hshort x hx hxn
    · exact hshort x (hmainBest x hx hxn) hxn


/-- `edge0_0`, the origin. -/
def e00 : Fin network.size := ⟨12, by rw [size_eq]; decide⟩

theorem getD_e00 : network.routers.getD 12 default = R e00 := by
  simp [Array.getD, R, e00, size_eq]

theorem origin_spec :
    (∀ x ∈ U 12, blk x.network = true → plen x = 0 ∧ (x.nonRouting = true ∨ x = c0) ∧
      (x.nonRouting = true → x.bgp.isSome = true ∧ (x.bgp.map (·.receivedFrom)) = some .self)) ∧
    c0 ∈ (R e00).base ∧ blk c0.network = true ∧ c0.nonRouting = false ∧
    ∃ p, (R e00).bgp = some p ∧ ∃ name mech, (name, mech) ∈ bgpOrigination (R e00).config p ∧
      ∃ pol, name.bind (R e00).config.routingPolicies.find? = some pol ∧
        ∃ w, Bgp.redistribute (R e00).config p pol mech c0 = .ok (some w) := by
  have h := origin_ok
  unfold originB at h
  rw [getD_e00] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hU, hc0⟩, hc0b⟩, hc0r⟩, hred⟩ := h
  refine ⟨?_, by simpa using hc0, hc0b, by simpa using hc0r, ?_⟩
  · intro x hx hxin
    have := Array.all_eq_true_iff_forall_mem.mp hU x hx
    simp only [hxin, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
      Bool.or_eq_true, Bool.not_eq_true'] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    refine ⟨h1, h2, fun hn => ?_⟩
    rcases h3 with h3 | h3
    · rw [hn] at h3; cases h3
    · exact ⟨h3.1, by simpa using h3.2⟩
  · split at hred
    · rename_i p hp
      refine ⟨p, hp, ?_⟩
      obtain ⟨⟨name, mech⟩, hm, hpol⟩ := List.any_eq_true.mp hred
      refine ⟨name, mech, hm, ?_⟩
      split at hpol
      · rename_i pol hpol'
        refine ⟨pol, hpol', ?_⟩
        split at hpol
        · rename_i w hw; exact ⟨w, hw⟩
        · cases hpol
      · cases hpol
    · cases hred


set_option maxHeartbeats 1000000 in
/-- **The origin.** Once its main RIB has been computed, `edge0_0` selects and sends its own
route for the destination. -/
theorem upd_origin (Y : Fin network.size → RouterState) (hinv : ∀ k, Inv k (Y k))
    (hold : OldOk e00 (Y e00)) : G 0 (network.system.update e00 Y #[]) := by
  obtain ⟨st, hst, he⟩ := update_step e00 Y
  rw [he]
  have hinvst : Inv e00 st := by rw [← he]; exact inv_update e00 Y hinv
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  rw [states_self] at hbgp
  obtain ⟨p, hp, hagg, hmp⟩ := (facts e00).bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y e00).main) (Y e00).bgp cands).2 := by
    rw [← hsel]
  have hkeepI : KeepsBlock blk (U (R e00).index) (Y e00) := by
    rw [(facts e00).index]; exact (hinv e00).1
  have hfits : Every (Fits blk (U e00)) cands := by
    have := bgpCandidates_block (menu := fun _ _ => #[]) hp hc (bgpBlock_of e00) hkeepI
      (by simp) (fun l _ => states_keeps hinv _)
    rwa [(facts e00).index] at this
  obtain ⟨hU, hc0, hc0b, hc0r, p', hp', name, mech, hm, pol, hpol, w, hw⟩ := origin_spec
  rw [hp] at hp'
  cases hp'
  -- the connected route is in the old main RIB
  obtain ⟨rest, hrest⟩ := hold
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := (R e00).base ++ rest)
    ⟨c0, Array.mem_append_left _ hc0, blk_iff.mp hc0b, hc0r⟩
  have hyc : y = c0 := by
    have hyU : y ∈ U e00 := by
      have := (Every.ofKeeps hkeepI).1 y (by rw [hrest]; exact hy) (blk_iff.mpr hyn)
      rwa [(facts e00).index] at this
    rcases (hU y hyU (blk_iff.mpr hyn)).2.1 with h | h
    · rw [nonRouting_of_mainRib hy] at h; cases h
    · exact h
  subst hyc
  have hc0m : c0 ∈ (Y e00).main := by rw [hrest]; exact hy
  obtain ⟨y', hy', hy'n⟩ := bgpCandidates_orig hc hm hpol hc0m hw
  rw [redistribute_network hw] at hy'n
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y e00).main) (old := (Y e00).bgp) hy'
  rw [← hbest] at hb
  rw [hy'n, hyn] at hbn
  have hbc : b ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hb))
  have hbin : blk b.network = true := blk_iff.mpr hbn
  have hbU : b ∈ U e00 := hfits b hbc hbin
  have hbnr : b.nonRouting = true := by
    rcases cand_trace hc (facts e00).ann hagg (links_of e00) hbc hbin with
        ⟨pol, mech, x, hx, hred⟩ | ⟨l', hl', x, hx, hxin, hyx⟩
    · exact redistribute_nonRouting hred
    · exfalso
      have hxU := bestOrMain_U hinv _ hx hxin
      exact (linkB_spec ((facts e00).link l' hl') hxU hxin hyx).1 rfl
  obtain ⟨hbs, hbr⟩ := (hU b hbU hbin).2.2 hbnr
  refine ⟨⟨b, hb, hbn, hbs, Or.inl hbr⟩, ?_⟩
  intro x hx hxn
  have hk := Every.ofKeeps hinvst.1
  have hxU : x ∈ U e00 := by
    rcases Array.mem_append.mp hx with hx | hx
    · exact hk.2.2.1 x hx (blk_iff.mpr hxn)
    · exact hk.1 x hx (blk_iff.mpr hxn)
  exact Nat.le_of_eq (hU x hxU (blk_iff.mpr hxn)).1

end FatTree.Plain.K4.Sol
