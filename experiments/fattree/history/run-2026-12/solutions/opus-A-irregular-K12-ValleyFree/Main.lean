import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Lemmas
import experiments.fattree.runs.trial.Eventually

namespace FatTree.Irregular.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning FatTree Theory

abbrev N := network

set_option maxRecDepth 100000

theorem stepCheck_ok : N.stepCheck = true := by
  have h := allChecks_ok; simp only [allChecks, Bool.and_eq_true] at h; exact h.1

theorem check (i : Fin N.size) : routerCheck i = true := by
  have h := allChecks_ok
  simp only [allChecks, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 i (List.mem_finRange i)

theorem R_eq (i : Fin N.size) : R i.val = N.routers[i.val]'i.isLt := by
  simp [R, Array.getD, i.isLt]

theorem check_parts (i : Fin N.size) :
    (R i.val).index = i.val ∧ N.blockRouterCheck blk U menu (R i.val) = true ∧
    fwdRouterB (R i.val) = true ∧ (∀ l ∈ (R i.val).bgpLinks, l.sender < N.size) ∧
    (∀ x ∈ U i.val, blk x.network = true → vfB i x = true) ∧
    (R i.val).config.exportBgpFromBgpRib = true ∧ depth i.val ≠ 0 := by
  have h := check i
  unfold routerCheck at h
  simp only [Bool.and_eq_true] at h
  have h1 := h.1.1.1.1.1.1.1.1
  have h3 := h.1.1.1.1.1.1.2
  have h4 := h.1.1.1.1.1.2
  have h5 := h.1.1.1.1.2
  have h6 := h.1.1.1.2
  have h8 := h.1.1.2
  have h9 := h.1.2
  refine ⟨by simpa using h1, h3, h4, ?_, ?_, h8, by simpa using h9⟩
  · intro l hl; simp only [Array.all_eq_true', decide_eq_true_eq] at h5; exact h5 l hl
  · intro x hx hb
    simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at h6
    rcases h6 x hx with h | h
    · rw [hb] at h; cases h
    · exact h

theorem check_bgp (i : Fin N.size) : ∃ p, (R i.val).bgp = some p ∧
    (Bgp.ribSettings p).multipath = false ∧
    (i.val = e00 →
      (∃ c ∈ (R i.val).base, c.nonRouting = false ∧ c.network = dst) ∧
      (∀ x ∈ U i.val, blk x.network = true → x.nonRouting = false →
        ∃ nm ∈ bgpOrigination (R i.val).config p, ∃ z, redistOf (R i.val) p nm x = .ok (some z) ∧
          z.network = dst ∧ selfB z = true) ∧
      (∀ x ∈ U i.val, blk x.network = true → ∀ nm ∈ bgpOrigination (R i.val).config p, ∀ w,
        redistOf (R i.val) p nm x = .ok (some w) → selfB w = true) ∧
      (∀ c ∈ U i.val, blk c.network = true → selfB c = false → ∀ s ∈ U i.val,
        blk s.network = true → selfB s = true →
        hlocB (Bgp.ribSettings p) c s = true ∧ hlocB (Bgp.ribSettings p) s c = true ∧
        Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0)) ∧
    (i.val ≠ e00 →
      (R i.val).base.all (outsideB blk ·.network) = true ∧
      (∀ x ∈ U i.val, blk x.network = true → x.nonRouting = false) ∧
      ∃ l, par i.val = some l) := by
  have h := (check i)
  unfold routerCheck at h
  simp only [Bool.and_eq_true] at h
  have h := h.2
  split at h
  · rename_i p hp
    refine ⟨p, hp, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨h.1, ?_, ?_⟩
    · intro he
      have h := h.2
      have he' : (i.val == e00) = true := by simp [he]
      simp only [he', ↓reduceIte, Bool.and_eq_true] at h
      obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ := h
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ha
        obtain ⟨c, hc, h1, h2⟩ := ha
        exact ⟨c, hc, h1, h2⟩
      · intro x hx hblk hnr
        simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at hb
        rcases hb x hx with (h | h) | h
        · rw [hblk] at h; cases h
        · rw [hnr] at h; cases h
        · simp only [List.any_eq_true] at h
          obtain ⟨nm, hnm, h⟩ := h
          split at h
          · rename_i z hz
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            exact ⟨nm, hnm, z, hz, h.1, h.2⟩
          · cases h
      · intro x hx hblk nm hnm w hw
        simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at hc
        rcases hc x hx with h | h
        · rw [hblk] at h; cases h
        · simp only [List.all_eq_true] at h
          have h := h nm hnm
          rw [hw] at h
          exact h
      · intro c hcm hcb hcs s hsm hsb hss
        simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at hd
        rcases hd c hcm with (h | h) | h
        · rw [hcb] at h; cases h
        · rw [hcs] at h; cases h
        · rcases h s hsm with (h | h) | h
          · rw [hsb] at h; cases h
          · rw [hss] at h; cases h
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    · intro he
      have h := h.2
      have he' : (i.val == e00) = false := by simpa using he
      simp only [he', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
      obtain ⟨⟨ha, hb⟩, hc⟩ := h
      refine ⟨ha, ?_, Option.isSome_iff_exists.mp hc⟩
      intro x hx hblk
      simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at hb
      rcases hb x hx with h | h
      · rw [hblk] at h; cases h
      · exact h
  · cases h

theorem par_spec {i : Nat} {l : BgpLink} (h : par i = some l) :
    l ∈ (R i).bgpLinks ∧ depth l.sender + 1 = depth i ∧ depth l.sender ≠ 0 ∧ linkGood i l = true := by
  unfold par at h
  have hm := Array.mem_of_find?_eq_some h
  have hp := Array.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hp
  exact ⟨hm, hp.1.1, hp.1.2, hp.2⟩

/-! ## The invariant -/

def Inv (i : Fin N.size) (x : RouterState) : Prop := KeepsBlock blk (U i.val) x ∧ AllFwd x

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, Every, RouterState.routes]

theorem states_inv {Y : Fin N.size → RouterState} (hY : ∀ k, Inv k (Y k)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) ∧ AllFwd (N.states Y k) := by
  unfold Network.states
  split
  · rename_i hk
    exact hY ⟨k, hk⟩
  · exact ⟨keepsBlock_empty, allFwd_empty⟩

theorem states_lt {Y : Fin N.size → RouterState} {k : Nat} (hk : k < N.size) :
    N.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

theorem update_step (i : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st, (R i.val).step N.routers (N.states Y) #[] = .ok st ∧ N.system.update i Y #[] = st := by
  rw [R_eq]
  exact update_ok N stepCheck_ok i Y #[] (by simp)

theorem inv_step {i : Fin N.size} {Y : Fin N.size → RouterState} (hY : ∀ k, Inv k (Y k))
    {st : RouterState} (hst : (R i.val).step N.routers (N.states Y) #[] = .ok st) : Inv i st := by
  obtain ⟨hidx, hblock, hfwd, -⟩ := check_parts i
  have hk := states_inv hY
  constructor
  · have := step_block (menu := menu) hst hblock (hk _).1 (by simp) (fun l _ => (hk _).1)
      (fun l _ => (hk _).1) (fun l _ => (hk _).1)
    rwa [hidx] at this
  · exact step_fwd hst hfwd (fun k => (hk k).2) (by simp)

theorem inv_update (i : Fin N.size) (Y : Fin N.size → RouterState) (hY : ∀ k, Inv k (Y k)) :
    Inv i (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_step i Y
  rw [heq]
  exact inv_step hY hst

/-! ## Rank 0: next hops resolve, and `edge0_0` has its connected route -/

def F0 (i : Nat) (x : RouterState) : Prop :=
  (∀ nh, resolvesB (R i) nh = true → Bgp.resolvable (Rib.ofRoutes x.main) nh = true) ∧
  (i = e00 → ∃ y ∈ x.main, y.network = dst ∧ y.nonRouting = false)

theorem resolvable_of_base {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    {nh : Ip} (hnet : c.network = Prefix.make nh c.network.len)
    (hfwd : ∀ y ∈ mainRib rs, y.nonForwarding = false) :
    Bgp.resolvable (Rib.ofRoutes (mainRib rs)) nh = true := by
  have hcin : c ∈ rs.filter (!·.nonRouting) := Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩
  obtain ⟨y, hy, hyn, _⟩ := bestBy_least (key := Rib.mainPreference) hcin
  exact resolvable_mainRib hy (hfwd y hy) c.network.len.isLt (by rw [hyn, hnet]; rfl)

theorem main_of_base {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    {n : Prefix} (hn : c.network = n) :
    ∃ y ∈ mainRib rs, y.network = n ∧ y.nonRouting = false := by
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨c, hc, rfl, hnr⟩
  refine ⟨y, hy, hyn.trans hn, ?_⟩
  have := (Array.mem_filter.mp (mem_bestBy hy)).2
  simpa using this

theorem F0_step {i : Fin N.size} {Y : Fin N.size → RouterState} (hY : ∀ k, Inv k (Y k))
    {st : RouterState} (hst : (R i.val).step N.routers (N.states Y) #[] = .ok st) : F0 i.val st := by
  have hinv := inv_step hY hst
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hfwd : ∀ y ∈ st.main, y.nonForwarding = false := by
    intro y hy
    apply hinv.2 y
    simp only [RouterState.routes, Array.mem_append]
    left; left; left; left; left; left; left; left
    exact hy
  unfold F0
  rw [hmain] at hfwd ⊢
  constructor
  · intro nh hres
    unfold resolvesB at hres
    simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hres
    obtain ⟨c, hc, ⟨hnr, _⟩, hnet⟩ := hres
    exact resolvable_of_base (by simp [hc]) hnr hnet hfwd
  · intro he
    obtain ⟨p, _, _, hE, _⟩ := check_bgp i
    obtain ⟨⟨c, hc, hnr, hnet⟩, _⟩ := hE he
    exact main_of_base (by simp [hc]) hnr hnet

/-! ## Higher ranks: routers select a route for the destination that they export -/

def F (i : Nat) (x : RouterState) : Prop :=
  ∃ b ∈ x.bgpBest, b.network = dst ∧ goodB i b = true ∧
    ((Rib.ofRoutes x.main).isActive b = true ∨ (b.bgp.map (·.receivedFrom)) = some .self)

theorem blk_iff {r : Route} : InBlock blk r ↔ r.network = dst := by
  simp [InBlock, blk]

theorem inU_of_keeps {u : Array Route} {x : RouterState} (h : KeepsBlock blk u x) :
    (∀ y ∈ x.main, y.network = dst → y ∈ u) ∧ (∀ y ∈ x.bgpBest, y.network = dst → y ∈ u) := by
  have h := Every.ofKeeps h
  exact ⟨fun y hy hn => h.1 y hy (blk_iff.mpr hn), fun y hy hn => h.2.2.1 y hy (blk_iff.mpr hn)⟩

theorem blk_of {r : Route} (h : r.network = dst) : blk r.network = true := blk_iff.mpr h

theorem bgpBlock_of {r : Router} (h : N.blockRouterCheck blk U menu r = true) :
    bgpBlockB N blk U menu r = true := by
  simp only [Network.blockRouterCheck, Bool.and_eq_true] at h
  exact h.2

theorem F_e00_step {i : Fin N.size} (he : i.val = e00) {Y : Fin N.size → RouterState}
    (hY : ∀ k, Inv k (Y k)) (hF0 : F0 i.val (Y i))
    {st : RouterState} (hst : (R i.val).step N.routers (N.states Y) #[] = .ok st) : F i.val st := by
  obtain ⟨p, hp, _, hE, _⟩ := check_bgp i
  obtain ⟨_, horig, hself, hdom⟩ := hE he
  obtain ⟨hidx, hblock, -⟩ := check_parts i
  have hold_eq : N.states Y (R i.val).index = Y i := by rw [hidx, states_lt i.isLt]
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y (R i.val).index).main) (N.states Y (R i.val).index).bgp cands).2 :=
    congrArg Prod.snd hres
  have hk := states_inv hY
  have hfit := bgpCandidates_block hp hc (bgpBlock_of hblock) (hk _).1 (by simp)
    (fun l _ => (hk _).1)
  have hfitU : ∀ y ∈ cands, y.network = dst → y ∈ U i.val := by
    intro y hy hn
    have := hfit y hy (blk_iff.mpr hn)
    rwa [hidx] at this
  -- The connected route in the old main RIB gives an originated route.
  obtain ⟨y, hy, hyn, hynr⟩ := hF0.2 he
  have hold := (inU_of_keeps (hY i).1)
  have hyU := hold.1 y hy hyn
  obtain ⟨nm, hnm, z, hz, hzn, hzs⟩ := horig y hyU (blk_of hyn) hynr
  unfold redistOf at hz
  split at hz
  case h_2 => cases hz
  rename_i pol hpol
  rw [← hold_eq] at hy
  obtain ⟨y', hy'c, w, hkey, hwn, nm', hnm', pol', hpol', x', hx', hw⟩ :=
    originated_cands hc hnm hpol hy hz
  have hx'n : x'.network = dst := by
    rw [← (redistribute_network hw), hwn, hzn]
  have hws : selfB w = true := by
    rw [hold_eq] at hx'
    refine hself x' (hold.1 x' hx' hx'n) (blk_of hx'n) nm' hnm' w ?_
    unfold redistOf; rw [hpol']; exact hw
  simp only [sourceKey, Prod.mk.injEq] at hkey
  have hy'n : y'.network = dst := by rw [hkey.1, hwn, hzn]
  have hy's : selfB y' = true := by unfold selfB at hws ⊢; rw [hkey.2.1]; exact hws
  -- Routes it originated beat the others.
  have hsel := selectBgp_dominant (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y (R i.val).index).main) (old := (N.states Y (R i.val).index).bgp)
    (S := fun y => selfB y = true) ⟨y', hy'c, hy'n, hy's⟩ (by
      intro c hcm hcn hcs s hsm hsn hss igp arr
      have hcs' : selfB c = false := by simpa using hcs
      obtain ⟨h1, h2, h3, h4⟩ := hdom c (hfitU c hcm hcn) (blk_of hcn) hcs' s (hfitU s hsm hsn)
        (blk_of hsn) hss
      have hl1 : ¬ ((Bgp.ribSettings p).localOriginationTieBreaker != .noPreference &&
          (c.bgp.getD {}).originMechanism != (s.bgp.getD {}).originMechanism &&
          (c.bgp.getD {}).isTrackableLocal && (s.bgp.getD {}).isTrackableLocal) = true := by
        intro hcon; unfold hlocB at h1; rw [hcon] at h1; cases h1
      have hl2 : ¬ ((Bgp.ribSettings p).localOriginationTieBreaker != .noPreference &&
          (s.bgp.getD {}).originMechanism != (c.bgp.getD {}).originMechanism &&
          (s.bgp.getD {}).isTrackableLocal && (c.bgp.getD {}).isTrackableLocal) = true := by
        intro hcon; unfold hlocB at h2; rw [hcon] at h2; cases h2
      rw [Bgp.comparePreference_eq_prefCmp _ igp arr c s hl1 (by omega),
        Bgp.comparePreference_eq_prefCmp _ igp arr s c hl2 (by omega)]
      exact ⟨h3, h4⟩)
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y (R i.val).index).main) (old := (N.states Y (R i.val).index).bgp)
    hy'c
  have hbs := hsel b hb (hbn.trans hy'n)
  rw [← hbest] at hb
  refine ⟨b, hb, hbn.trans hy'n, by simp [goodB, hbs], Or.inr ?_⟩
  simpa [selfB] using hbs

theorem resolvedIn_of {i : Nat} {x : RouterState} (hF0 : F0 i x) {z : Route}
    (h : nhOk (R i) z = true) : resolvedIn (Rib.ofRoutes x.main) z = true := by
  unfold nhOk at h
  unfold resolvedIn
  split
  · rename_i nh hnh
    simp only [hnh] at h
    rw [Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (hF0.1 nh h)
  · rfl

theorem F_other_step {i : Fin N.size} (he : i.val ≠ e00) {Y : Fin N.size → RouterState}
    (hY : ∀ k, Inv k (Y k)) (hF0 : F0 i.val (Y i)) {l : BgpLink} (hpar : par i.val = some l)
    (hFk : ∀ hk : l.sender < N.size, F l.sender (Y ⟨l.sender, hk⟩))
    {st : RouterState} (hst : (R i.val).step N.routers (N.states Y) #[] = .ok st) : F i.val st := by
  obtain ⟨p, hp, hmp, _, hNE⟩ := check_bgp i
  obtain ⟨hbase, hnr, _⟩ := hNE he
  obtain ⟨hidx, hblock, -, hsenders, -⟩ := check_parts i
  obtain ⟨hl, -, -, hgood⟩ := par_spec hpar
  have hks : l.sender < N.size := hsenders l hl
  let k : Fin N.size := ⟨l.sender, hks⟩
  have hold_eq : N.states Y (R i.val).index = Y i := by rw [hidx, states_lt i.isLt]
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y (R i.val).index).main) (N.states Y (R i.val).index).bgp cands).2 :=
    congrArg Prod.snd hres
  have hkinv := states_inv hY
  -- What the parent selects and sends.
  obtain ⟨b, hb, hbn, hbg, hbact⟩ := hFk hks
  have hbU : b ∈ U l.sender := (inU_of_keeps (hY k).1).2 b hb hbn
  have hkR : N.routers[l.sender]? = some (R l.sender) := by
    rw [Array.getElem?_eq_getElem hks]
    exact congrArg some (R_eq k).symm
  unfold linkGood at hgood
  rw [hkR] at hgood
  simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at hgood
  obtain ⟨e, z, he', hz, hnh⟩ : ∃ e z, Bgp.exportRoute (R l.sender).config l.session.reverse b =
      .ok (some e) ∧ Bgp.importRoute (R i.val).config l.session e = .ok (some z) ∧
      nhOk (R i.val) z = true := by
    rcases hgood b hbU with (h | h) | h
    · rw [blk_of hbn] at h; cases h
    · rw [hbg] at h; cases h
    · split at h
      · rename_i e he'
        split at h
        · rename_i z hz
          exact ⟨e, z, he', hz, h⟩
        · cases h
      · cases h
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hkR
  rw [states_lt hks] at hxs
  obtain ⟨pk, hpk, -⟩ := check_bgp k
  have hap : l.session.reverse.additionalPaths = false := by
    have h := bgpBlock_of hblock
    simp only [bgpBlockB, Bool.and_eq_true, Array.all_eq_true'] at h
    have h := h.2 l hl
    rw [hkR] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1
  have hexp := (check_parts k).2.2.2.2.2.1
  have heIn := exports_mem' hxs hpk hap hb (by
    rcases hbact with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hexp, h⟩) he'
  have hres' : resolvedIn (Rib.ofRoutes (N.states Y (R i.val).index).main) z = true := by
    rw [hold_eq]; exact resolvedIn_of hF0 hnh
  obtain ⟨y, hy, hkey⟩ := (bgpCandidates_mem hc).2 l hl _ hkR xs
    (by rw [states_lt hks]; exact hxs) e heIn z hz hres'
  have hzn : z.network = dst := by
    rw [(importRoute_network hz).1, (exportRoute_network he').1, hbn]
  have hyn : y.network = dst := by
    simp only [sourceKey, Prod.mk.injEq] at hkey; rw [hkey.1, hzn]
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y (R i.val).index).main) (old := (N.states Y (R i.val).index).bgp)
    hy
  rw [← hbest] at hb'
  have hb'n : b'.network = dst := hb'n.trans hyn
  refine ⟨b', hb', hb'n, by simp [goodB, he], Or.inl ?_⟩
  -- It is the only route for the destination its main RIB is offered.
  have hstinv := inv_step hY hst
  have hb'U := (inU_of_keeps hstinv.1).2 b' hb' hb'n
  have hb'nr := hnr b' hb'U (blk_of hb'n)
  obtain ⟨others, hout, hmain⟩ := step_main_block (menu := menu) hst hblock hbase (hkinv _).1
    (fun l _ => (hkinv _).1) (fun l _ => (hkinv _).1)
  simp only [hp] at hmain
  have hexpd : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  rw [hexpd] at hmain
  rw [hmain]
  apply isActive_mainRib
  apply mem_mainRib_of_only (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hb'nr]⟩))
    hb'nr
  intro y hy hyn _
  rcases Array.mem_append.mp hy with hy | hy
  · exact absurd (blk_iff.mpr (hyn.trans hb'n)) (hout y hy)
  · have hy := (Array.mem_filter.mp hy).1
    rw [hbest] at hy hb'
    exact selectBgp_unique hy hb' hyn

/-! ## Assembly -/

theorem valleyFree_of {i : Fin N.size} {x : Route} (h : vfB i x = true) : ValleyFree N i x := by
  unfold vfB at h
  split at h
  · rename_i l hl
    unfold upDownB at h
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨k, _, h1, h2⟩ := h
    exact ⟨l, hl, l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩
  · cases h

def Q (r : Nat) (i : Fin N.size) (x : RouterState) : Prop :=
  if r = 0 then F0 i.val x else (depth i.val = r → F i.val x)

theorem Q_update (r : Nat) (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Quiet N i x) (hY : ∀ k, Inv k (Y k)) (hlow : ∀ r' < r, ∀ k, Q r' k (Y k)) :
    Q r i (N.system.update i Y x) := by
  unfold Quiet at hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_step i Y
  rw [heq]
  unfold Q
  split
  · exact F0_step hY hst
  · rename_i hr
    intro hd
    have hF0 : F0 i.val (Y i) := by
      have := hlow 0 (by omega) i
      simpa [Q] using this
    by_cases he : i.val = e00
    · exact F_e00_step he hY hF0 hst
    · obtain ⟨_, _, _, _, hNE⟩ := check_bgp i
      obtain ⟨_, _, l, hpar⟩ := hNE he
      obtain ⟨_, hdl, hd0, _⟩ := par_spec hpar
      refine F_other_step he hY hF0 hpar (fun hk => ?_) hst
      have := hlow (depth l.sender) (by omega) ⟨l.sender, hk⟩
      simp only [Q, hd0, ↓reduceIte] at this
      exact this trivial

theorem inv_run (ψ : Schedule N.size) (env : N.system.Env) (henv : ∀ t i, Quiet N i (env t i)) :
    ∀ t i, Inv i (N.system.run ψ env N.init t i) := by
  apply System.run_invariant_adm N.system (Quiet N) Inv
  · intro i; exact ⟨keepsBlock_empty, allFwd_empty⟩
  · intro i Y x hx hY
    unfold Quiet at hx; subst hx
    exact inv_update i Y hY
  · exact henv

theorem ranks (ψ : Schedule N.size) (hψ : ψ.Fair) (env : N.system.Env)
    (henv : ∀ t i, Quiet N i (env t i)) :
    ∀ r, ∃ T, ∀ t, T ≤ t → ∀ r' < r, ∀ i, Q r' i (N.system.run ψ env N.init t i) := by
  intro r
  induction r with
  | zero => exact ⟨0, fun _ _ r' h => absurd h (Nat.not_lt_zero _)⟩
  | succ r ih =>
    obtain ⟨T, hT⟩ := ih
    obtain ⟨T', hT'⟩ := System.eventually_step N.system (Quiet N) Inv N.init ψ hψ env
      (inv_run ψ env henv) henv (fun Y => ∀ r' < r, ∀ k, Q r' k (Y k)) (Q r)
      (fun i Y x hx hY hlow => Q_update r i Y x hx hY hlow) T (by
        intro Y hY r' hr' k
        obtain ⟨t, ht, hYk⟩ := hY k
        rw [hYk]
        exact hT t ht r' hr' k)
    refine ⟨max T T', fun t ht r' hr' i => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with h | h
    · exact hT t (by omega) r' h i
    · subst h; exact hT' t (by omega) i

theorem main :
    N.system.EventuallyStable (Quiet N) N.init (ValleyFree.Requirement N) := by
  intro ψ hψ env henv
  obtain ⟨M, hM⟩ := System.fin_bound (fun i : Fin N.size => depth i.val)
  obtain ⟨T, hT⟩ := ranks ψ hψ env henv (M + 1)
  refine ⟨T, fun t ht i => ⟨?_, ?_⟩⟩
  · have hd := (check_parts i).2.2.2.2.2.2
    have := hT t ht (depth i.val) (by have := hM i; omega) i
    simp only [Q, hd, ↓reduceIte] at this
    obtain ⟨b, hb, hbn, _⟩ := this trivial
    exact ⟨b, hb, hbn⟩
  · intro x ⟨hx, hxn⟩
    have hinv := inv_run ψ env henv t i
    have hxU := (inU_of_keeps hinv.1).2 x hx hxn
    exact valleyFree_of ((check_parts i).2.2.2.2.1 x hxU (blk_of hxn))

end FatTree.Irregular.K12.Trial
