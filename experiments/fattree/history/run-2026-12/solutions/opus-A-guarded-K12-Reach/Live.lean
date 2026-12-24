import experiments.fattree.runs.trial.Steps
import experiments.fattree.runs.trial.Lemmas

set_option linter.deprecated false

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model FatTree Reasoning Policy

variable {N : Network} {U : Nat → Array Route} {root : Nat} {par lvl : Nat → Nat}

theorem blk_iff {p : Prefix} : blk p = true ↔ p = dst := by simp [blk]

theorem mainRib_nonRouting {rs : Array Route} {x : Route} (hx : x ∈ mainRib rs) :
    x.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_dedup hx)).1
  simpa using (Array.mem_filter.mp this).2

theorem root_facts (h : rootB N U root = true) : ∃ hr : root < N.size, ∃ p,
    N.routers[root].bgp = some p ∧
    (∀ c ∈ U root, blk c.network = true → selfB c = false → ∀ s ∈ U root,
      blk s.network = true → selfB s = true →
      hlocB (Bgp.ribSettings p) c s = true ∧ hlocB (Bgp.ribSettings p) s c = true ∧
        Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0) ∧
    (∀ x ∈ U root, blk x.network = true → x.nonRouting = false →
      ∃ pm ∈ polsOf N.routers[root] p, ∃ y,
        Bgp.redistribute N.routers[root].config p pm.1 pm.2 x = .ok (some y) ∧ selfB y = true) ∧
    (∀ x ∈ U root, ∀ pm ∈ polsOf N.routers[root] p, ∀ y,
      Bgp.redistribute N.routers[root].config p pm.1 pm.2 x = .ok (some y) →
        blk y.network = true → selfB y = true) ∧
    (∃ c ∈ N.routers[root].base, blk c.network = true ∧ c.nonRouting = false) := by
  unfold rootB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hr, h⟩ := h
  refine ⟨hr, ?_⟩
  rw [Array.getElem?_eq_getElem hr] at h
  simp only [] at h
  revert h
  cases hb : N.routers[root].bgp with
  | none => simp
  | some p =>
    intro h
    refine ⟨p, rfl, ?_⟩
    simp only [Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true, List.all_eq_true,
      List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨hdom, horig⟩, horig2⟩, hbase⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc hcb hcs s hs hsb hss
      rcases hdom c hc with (h | h) | h
      · rw [hcb] at h; cases h
      · rw [hcs] at h; cases h
      · rcases h s hs with (h | h) | h
        · rw [hsb] at h; cases h
        · rw [hss] at h; cases h
        · exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    · intro x hx hxb hxn
      rcases horig x hx with (h | h) | h
      · rw [hxb] at h; cases h
      · rw [hxn] at h; cases h
      · obtain ⟨pm, hpm, h⟩ := h
        refine ⟨pm, hpm, ?_⟩
        revert h
        split
        · rename_i y hy; intro h; exact ⟨y, hy, h⟩
        · simp
    · intro x hx pm hpm y hy hyb
      have := horig2 x hx pm hpm
      rw [hy] at this
      simpa [hyb] using this
    · obtain ⟨j, hj, h⟩ := hbase
      exact ⟨_, Array.getElem_mem hj, h.1, by simpa using h.2⟩


/-! ## Connected routes -/

def Conn (N : Network) (root : Nat) (i : Fin N.size) (y : RouterState) : Prop :=
  (∀ a, connB N.routers[i] a = true → Bgp.resolvable (Rib.ofRoutes y.main) a = true) ∧
  (i.val = root → ∃ x ∈ y.main, x.network = dst ∧ x.nonRouting = false)

theorem conn_of_step (hG : Good N U root par lvl) {i : Fin N.size} {Y : N.system.States}
    {st : RouterState} (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st)
    (hY : ∀ k : Fin N.size, Inv U k (Y k)) : Conn N root i st := by
  have hinv := inv_of_step hG hst hY
  obtain ⟨ospfRes, isisRes, stat, gens, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  have hbase : ∀ c ∈ N.routers[i].base, c.nonRouting = false →
      ∃ y ∈ st.main, y.network = c.network := by
    intro c hc hnr
    rw [hmain]
    exact mainRib_nonempty ⟨c, Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hc)))), rfl, hnr⟩
  constructor
  · intro a ha
    unfold connB at ha
    simp only [Array.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ha
    obtain ⟨j, hj, hnr, hnet⟩ := ha
    obtain ⟨y, hy, hyn⟩ := hbase _ (Array.getElem_mem hj) hnr
    have hf : y.nonForwarding = false := (AllFwd.tables hinv.2).1 y hy
    rw [hmain] at hy ⊢
    exact resolvable_mainRib hy hf (N.routers[i].base[j].network.len.isLt) (by rw [hyn]; exact hnet)
  · intro hroot
    subst hroot
    obtain ⟨hr, p, -, -, -, -, c, hc, hcb, hcn⟩ := root_facts hG.rootc
    obtain ⟨x, hx, hxn⟩ := hbase c hc hcn
    refine ⟨x, hx, hxn.trans (blk_iff.mp hcb), ?_⟩
    rw [hmain] at hx
    exact mainRib_nonRouting hx

theorem conn_step (hG : Good N U root par lvl) (i : Fin N.size) (Y : N.system.States)
    (hY : ∀ k : Fin N.size, Inv U k (Y k)) : Conn N root i (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq hG.step i Y
  rw [heq]
  exact conn_of_step hG hst hY


/-! ## Facts from the tree and key checks -/

theorem tree_facts (h : treeB N U root par lvl = true) (i : Fin N.size) (hi : i.val ≠ root) :
    lvl (par i) < lvl i ∧ par i < N.size ∧ childB N U root i (par i) = true := by
  have h := all_range h i.isLt
  simp only [Bool.or_eq_true, beq_iff_eq, hi, false_or, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem key_facts (h : keyB N U root = true) (i : Fin N.size) (hi : i.val ≠ root) :
    (∀ x ∈ U i, blk x.network = true → x.nonRouting = false ∧ Rib.mainPreference x = (20, 0)) ∧
    N.routers[i].base.all (outsideB blk ·.network) = true := by
  have h := all_range h i.isLt
  simp only [Bool.or_eq_true, beq_iff_eq, hi, false_or, Bool.and_eq_true, getElem?_fin] at h
  refine ⟨fun x hx hxb => ?_, h.2⟩
  have := (Array.all_eq_true'.mp h.1) x hx
  simp only [hxb, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq] at this
  exact this

theorem child_facts {i k : Nat} (h : childB N U root i k = true) {x : Route} (hx : x ∈ U k)
    (hxb : blk x.network = true) (hself : k = root → selfB x = true) :
    ∃ z, passes N i k x = some z ∧ blk z.network = true ∧
      ∃ r, N.routers[i]? = some r ∧ ∃ a, z.nextHop = .ip a ∧ connB r a = true := by
  have h := (Array.all_eq_true'.mp h) x hx
  simp only [hxb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at h
  rcases h with h | h
  · rw [hself h.1] at h; cases h.2
  · revert h
    split
    · rename_i z r hz hr
      intro h
      simp only [Bool.and_eq_true] at h
      refine ⟨z, hz, h.1, r, hr, ?_⟩
      revert h
      split
      · rename_i a ha; intro h; exact ⟨a, ha, h.2⟩
      · simp
    · simp

theorem passes_spec {i k : Fin N.size} {x z : Route} (h : passes N i k x = some z) :
    ∃ l ∈ N.routers[i].bgpLinks, l.sender = k.val ∧ ∃ e,
      Bgp.exportRoute N.routers[k].config l.session.reverse x = .ok (some e) ∧
      Bgp.importRoute N.routers[i].config l.session e = .ok (some z) := by
  unfold passes at h
  simp only [getElem?_fin] at h
  revert h
  split
  · rename_i l kr hl hkr
    have hkr' : kr = N.routers[k] := by
      exact (Option.some.inj hkr).symm
    subst hkr'
    have hlm : l ∈ N.routers[i].bgpLinks := Array.mem_of_find?_eq_some hl
    have hls : l.sender = k.val := by simpa using Array.find?_some hl
    split
    · rename_i e he
      split
      · rename_i z' hz
        intro h; cases h
        exact ⟨l, hlm, hls, e, he, hz⟩
      · simp
    · simp
  · simp


/-! ## Selecting a route for the destination -/

/-- Router `i` selects a route for the destination that it sends on: the root one it
originated, any other router an active one. -/
def Has (root : Nat) (i : Nat) (y : RouterState) : Prop :=
  ∃ r ∈ y.bgpBest, r.network = dst ∧
    (if i = root then selfB r = true else (Rib.ofRoutes y.main).isActive r = true)

theorem fits_best {i : Nat} {y : RouterState} (h : Inv U i y) {r : Route} (hr : r ∈ y.bgpBest)
    (hb : blk r.network = true) : r ∈ U i :=
  h.1.1 r (Array.mem_append_right _ hr) hb

theorem has_of_step_child (hG : Good N U root par lvl) {i : Fin N.size} (hi : i.val ≠ root)
    (hlt : par i < N.size) {Y : N.system.States} {st : RouterState}
    (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st)
    (hY : ∀ k : Fin N.size, Inv U k (Y k)) (hpar : Has root (par i) (Y ⟨par i, hlt⟩))
    (hconn : Conn N root i (Y i)) : Has root i st := by
  obtain ⟨-, -, hch⟩ := tree_facts hG.tree i hi
  let kk : Fin N.size := ⟨par i, hlt⟩
  obtain ⟨r, hr, hrn, hract⟩ := hpar
  have hrb : blk r.network = true := blk_iff.mpr hrn
  have hrU : r ∈ U (par i) := fits_best (hY kk) hr hrb
  have hself : par i = root → selfB r = true := by
    intro h; simpa [h] using hract
  obtain ⟨z, hz, hzb, ri, hri, a, hza, hca⟩ := child_facts hch hrU hrb hself
  rw [getElem?_fin] at hri
  cases hri
  obtain ⟨l, hl, hls, e, he, hzi⟩ := passes_spec (i := i) (k := kk) hz
  have hfk := facts hG.struct kk
  obtain ⟨pk, hpk, -⟩ := hfk.bgp
  have hfi := facts hG.struct i
  obtain ⟨p, hp, hmp⟩ := hfi.bgp
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hk : N.routers[l.sender]? = some N.routers[kk] := by rw [hls]; exact getElem?_fin kk
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hX : N.states Y l.sender = Y kk := by rw [hls]; exact states_fin Y kk
  rw [hX] at hxs
  have hkeep : (l.session.reverse.advertiseInactive ||
      (N.routers[kk].config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r pk.clientToClientReflection l.session.reverse ||
      (Rib.ofRoutes (Y kk).main).isActive r) = true := by
    by_cases h : par i = root
    · have := hself h
      unfold selfB at this
      simp only [this, Bool.or_eq_true, Bool.and_true, beq_self_eq_true]
      exact Or.inl (Or.inl (Or.inr hfk.fromRib))
    · have : (Rib.ofRoutes (Y kk).main).isActive r = true := by simpa [h] using hract
      simp [this]
  have hemem : e ∈ xs := exports_mem' hxs hpk (hfi.noAddPath l hl) hr hkeep he
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) z = true := by
    rw [hfi.index, states_fin]
    unfold resolvedIn
    rw [hza]
    simp [hconn.1 a hca]
  obtain ⟨y, hy, hys⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs (by rw [hX]; exact hxs) e hemem z hzi hres
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[i].index).main) (N.states Y N.routers[i].index).bgp cands).2 :=
    congrArg Prod.snd hsel
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
    (old := (N.states Y N.routers[i].index).bgp) hy
  rw [← hbest] at hb
  have hbdst : b.network = dst := by
    rw [hbn, show y.network = z.network from congrArg Prod.fst hys]; exact blk_iff.mp hzb
  refine ⟨b, hb, hbdst, ?_⟩
  rw [if_neg hi]
  -- `b` is active in the new main RIB.
  have hinv := inv_of_step hG hst hY
  obtain ⟨hkey, hbase⟩ := key_facts hG.key i hi
  have hold : KeepsBlock blk (U N.routers[i].index) (N.states Y N.routers[i].index) := by
    rw [hfi.index, states_fin]; exact (hY i).1
  obtain ⟨others, hoth, hmain⟩ := step_main_block hst (blockCheck_at hG.block i) hbase hold
    (by intro l hl; rw [hfi.ospf] at hl; simp at hl)
    (by intro l hl; rw [hfi.isis] at hl; simp at hl)
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  simp only [hp, hexp] at hmain
  have hbU := fits_best hinv hb (blk_iff.mpr hbdst)
  have hbk := hkey b hbU (blk_iff.mpr hbdst)
  rw [hmain]
  apply isActive_mainRib
  refine mem_mainRib_sameKey (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbk.1]⟩))
    hbk.1 fun w hw hwn _ => ?_
  rcases Array.mem_append.mp hw with hw | hw
  · exact absurd (show blk w.network = true by rw [hwn, hbdst]; exact blk_iff.mpr rfl) (hoth w hw)
  · have hw := (Array.mem_filter.mp hw).1
    have hwb : blk w.network = true := by rw [hwn, hbdst]; exact blk_iff.mpr rfl
    rw [(hkey w (fits_best hinv hw hwb) hwb).2, hbk.2]


theorem has_of_step_root (hG : Good N U root par lvl) {i : Fin N.size} (hi : i.val = root)
    {Y : N.system.States} {st : RouterState}
    (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st)
    (hY : ∀ k : Fin N.size, Inv U k (Y k)) (hconn : Conn N root i (Y i)) : Has root i st := by
  subst hi
  obtain ⟨hr, p', hp', hdom, horig, horig2, -⟩ := root_facts hG.rootc
  have hfi := facts hG.struct i
  obtain ⟨p, hp, -⟩ := hfi.bgp
  have hpp : p = p' := Option.some.inj (hp.symm.trans hp')
  subst hpp
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hold : N.states Y N.routers[i].index = Y i := by rw [hfi.index, states_fin]
  obtain ⟨x, hx, hxd, hxn⟩ := hconn.2 rfl
  have hxU : x ∈ U i := (hY i).1.1 x (Array.mem_append_left _ (Array.mem_append_left _ hx))
    (blk_iff.mpr hxd)
  obtain ⟨pm, hpm, y, hred, -⟩ := horig x hxU (blk_iff.mpr hxd) hxn
  obtain ⟨originated, horigd, hloc⟩ := cands_local hc
  obtain ⟨⟨name, mech⟩, hnm, hpol⟩ := List.mem_filterMap.mp hpm
  obtain ⟨pol, hpol', hpmeq⟩ := Option.map_eq_some_iff.mp hpol
  subst hpmeq
  have hyo : y ∈ originated := mem_originated horigd hnm hpol' (by rw [hold]; exact hx) hred
  obtain ⟨y', hy', hy'n⟩ := localBest_network p hyo
  obtain ⟨name', mech', pol', x', hnm', hpol'', hx', hred'⟩ := originated_from horigd (mem_localBest hy')
  rw [hold] at hx'
  have hy'd : y'.network = dst := by
    rw [hy'n, redistribute_network hred, hxd]
  have hx'd : x'.network = dst := by rw [← redistribute_network hred', hy'd]
  have hx'U : x' ∈ U i := (hY i).1.1 x' (Array.mem_append_left _ (Array.mem_append_left _ hx'))
    (blk_iff.mpr hx'd)
  have hy's : selfB y' = true :=
    horig2 x' hx'U (pol', mech') (List.mem_filterMap.mpr ⟨(name', mech'), hnm', by
      show Option.map (·, mech') (name'.bind N.routers[i.val].config.routingPolicies.find?) = _
      rw [show name'.bind N.routers[i.val].config.routingPolicies.find? = some pol' from hpol'']
      rfl⟩)
      y' hred' (blk_iff.mpr hy'd)
  obtain ⟨c, hcc, hcs⟩ := hloc y' hy'
  have hcd : c.network = dst := (congrArg Prod.fst hcs).trans hy'd
  have hcself : selfB c = true := by
    have := congrArg (fun q => q.2.1) hcs
    simp only [sourceKey] at this
    unfold selfB at hy's ⊢
    rw [this]; exact hy's
  -- Candidates for the destination are among `U`.
  have hfits : Every (Fits blk (U N.routers[i].index)) cands := by
    have hb := blockCheck_at hG.block i
    simp only [Network.blockRouterCheck, Bool.and_eq_true] at hb
    refine bgpCandidates_block hp hc hb.2 ?_ (by simp) ?_
    · rw [hold, hfi.index]; exact (hY i).1
    · intro l hl
      rw [states_lt Y (hfi.senders l hl)]
      exact (hY _).1
  rw [hfi.index] at hfits
  have hdom' := selectBgp_dominant (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
    (old := (N.states Y N.routers[i].index).bgp) (p := dst) (S := fun c => selfB c = true)
    ⟨c, hcc, hcd, hcself⟩ (by
      intro c' hc' hc'd hc's s hs hsd hss igp arr
      have hc'b : blk c'.network = true := blk_iff.mpr hc'd
      have hsb : blk s.network = true := blk_iff.mpr hsd
      obtain ⟨hl1, hl2, h1, h2⟩ := hdom c' (hfits c' hc' hc'b) hc'b (by simpa using hc's) s
        (hfits s hs hsb) hsb hss
      refine ⟨?_, ?_⟩
      · rw [Bgp.comparePreference_eq_prefCmp _ igp arr c' s (by unfold hlocB at hl1; intro h; rw [h] at hl1; cases hl1)
          (by omega)]
        exact h1
      · rw [Bgp.comparePreference_eq_prefCmp _ igp arr s c' (by unfold hlocB at hl2; intro h; rw [h] at hl2; cases hl2)
          (by omega)]
        exact h2)
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
    (old := (N.states Y N.routers[i].index).bgp) hcc
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[i].index).main) (N.states Y N.routers[i].index).bgp cands).2 :=
    congrArg Prod.snd hsel
  refine ⟨b, hbest ▸ hb, hbn.trans hcd, ?_⟩
  rw [if_pos rfl]
  exact hdom' b hb (hbn.trans hcd)

end FatTree.Guarded.K12.Proof
