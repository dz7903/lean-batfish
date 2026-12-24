import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Eventually

/-! The proof, router by router. -/

namespace FatTree.Plain.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Reasoning Policy

/-! ## Unpacking the checks -/

theorem size_eq : network.size = 20 := by
  have := hGlobal
  simp only [chkGlobal, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1

theorem stepCheck_ok : network.stepCheck = true := by
  have := hGlobal
  simp only [chkGlobal, Bool.and_eq_true] at this
  exact this.1.2

theorem blockA {r : Router} (hr : r ∈ network.routers) :
    network.blockRouterCheck blk U menu r = true := by
  have := hGlobal
  simp only [chkGlobal, Bool.and_eq_true, Array.all_eq_true'] at this
  exact this.2 r hr

theorem lt20 (i : Fin network.size) : i.val < 20 := by
  have := i.isLt; have h2 := size_eq; omega

theorem rt_eq {i : Nat} (h : i < network.size) : rt i = network.routers[i] := by
  simp [rt, getElem!_pos, h]

theorem rt_mem {i : Nat} (h : i < 20) : rt i ∈ network.routers := by
  rw [rt_eq (by rw [size_eq]; exact h)]; exact Array.getElem_mem _

theorem basic {i : Nat} (hi : i < 20) :
    (rt i).index = i ∧ bgpOk (rt i) = true ∧ (rt i).ospfLinks = #[] ∧ (rt i).isisLinks = #[] ∧
    (rt i).announcements = #[] ∧ (∀ l ∈ (rt i).bgpLinks, l.sender < network.size) ∧
    (∀ x ∈ G i, x ∈ S i) ∧ (∀ x ∈ S i, blk x.network = true) ∧
    (rt i).conditionalStatics = #[] ∧ (rt i).vrf.generatedRoutes = #[] ∧ (rt i).ospf = none ∧
    (rt i).isis = none ∧ (rt i).config.keepsAdmin = true ∧ (rt i).externalPeers = #[] ∧
    (∀ l ∈ (rt i).bgpLinks, 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) := by
  have hc := chk hi
  unfold chkRouter cBasic at hc
  simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Array.all_eq_true', decide_eq_true_eq,
    Array.contains_iff_mem] at hc
  have hc := hc.1.1
  simp only [Option.isNone_iff_eq_none] at hc
  rw [size_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

/-- What a link of router `i` gives. -/
theorem link_info {i : Nat} (hi : i < 20) {l : BgpLink} (hl : l ∈ (rt i).bgpLinks) :
    ∃ h : l.sender < network.size, network.routers[l.sender]? = some network.routers[l.sender] ∧
      l.session.reverse.additionalPaths = false ∧
      (∀ g ∈ l.session.reverse.localEnd.peer.generatedRoutes, outsideB blk g.network = true) := by
  have hs := (basic hi).2.2.2.2.2.1 l hl
  refine ⟨hs, Array.getElem?_eq_getElem hs, ?_⟩
  have hbc := blockA (rt_mem hi)
  simp only [Network.blockRouterCheck, bgpBlockB, Bool.and_eq_true, Array.all_eq_true'] at hbc
  have := hbc.2.2 l hl
  rw [Array.getElem?_eq_getElem hs] at this
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at this
  exact ⟨this.1.1, this.1.2⟩

/-! ## Facts about `ie` -/

theorem mem_ie {r : Router} {l : BgpLink} {k : Router} (hk : network.routers[l.sender]? = some k)
    {x e z : Route}
    (he : Bgp.exportRoute k.config l.session.reverse x = .ok (some e) ∨
      (x.isBgpRoute = false ∧ Bgp.exportMainRibRoute k.config l.session.reverse x (fun g =>
        (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
          gr.attributePolicy.bind k.config.routingPolicies.find?) = .ok (some e)))
    (hz : Bgp.importRoute r.config l.session e = .ok (some z)) : z ∈ ie r l x := by
  unfold ie
  simp only [hk]
  rcases he with he | ⟨hb, he⟩
  · apply Array.mem_append_left
    rw [he]; simp [imp, hz]
  · apply Array.mem_append_right
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [he]; simp [imp, hz]

theorem ieOpt_spec {r : Router} {l : BgpLink} {x : Route} (h : (ieOpt r l x).isSome = true) :
    ∃ k e z, network.routers[l.sender]? = some k ∧
      Bgp.exportRoute k.config l.session.reverse x = .ok (some e) ∧
      Bgp.importRoute r.config l.session e = .ok (some z) := by
  unfold ieOpt at h
  split at h
  · cases h
  · rename_i k hk
    split at h
    · rename_i e he
      split at h
      · rename_i z hz; exact ⟨k, e, z, hk, he, hz⟩
      · cases h
    · cases h

/-! ## Per-router predicates -/

/-- Always: the routes for the destination and the link prefixes are known. -/
def Inv (i : Nat) (x : RouterState) : Prop := KeepsBlock blk (U i) x ∧ True

/-- After a router's first update. -/
def Upd (i : Nat) (x : RouterState) : Prop :=
  (i = 12 → conn ∈ x.main) ∧
  ∀ l ∈ (rt i).bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true

/-- Converged for the destination. -/
def Good (i : Nat) (x : RouterState) : Prop :=
  (∃ r ∈ x.bgpBest, r ∈ G i ∧ ((Rib.ofRoutes x.main).isActive r = true ∨
      r.bgp.map (·.receivedFrom) = some .self)) ∧
  Every (Fits blk (S i)) x.bgpBest ∧ Every (Fits blk (S i)) x.main

theorem states_inv {Y : (Fin network.size → RouterState)} (hY : ∀ k : Fin network.size, Inv k.val (Y k))
    (n : Nat) : Inv n (network.states Y n) := by
  unfold Network.states
  by_cases h : n < network.size
  · rw [dif_pos h]; exact hY _
  · rw [dif_neg h]; exact ⟨keepsBlock_empty, trivial⟩

theorem states_at (Y : (Fin network.size → RouterState)) (k : Fin network.size) :
    network.states Y k.val = Y k := by
  simp [Network.states]

theorem upd_step (i : Fin network.size) (Y : (Fin network.size → RouterState)) :
    ∃ st, (rt i.val).step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update i Y #[] = st := by
  rw [rt_eq i.isLt]
  exact update_ok network stepCheck_ok i Y #[] (by simp)

theorem mainRib_nonRouting {rs : Array Route} {y : Route} (h : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_bestBy h)).2
  simpa using this

theorem inv_update (i : Fin network.size) (Y : (Fin network.size → RouterState))
    (hY : ∀ k : Fin network.size, Inv k.val (Y k)) : Inv i.val (network.system.update i Y #[]) := by
  obtain ⟨st, hst, he⟩ := upd_step i Y
  rw [he]
  obtain ⟨hidx, _, hospf, hisis, _, _, _, _⟩ := basic (lt20 i)
  have hold : ∀ n, Inv n (network.states Y n) := states_inv hY
  constructor
  · have := step_block (U := U) hst (blockA (rt_mem (lt20 i))) (hold _).1 (by simp)
      (by rw [hospf]; simp) (by rw [hisis]; simp) (fun l _ => (hold _).1)
    rwa [hidx] at this
  · trivial

theorem main_has {st : RouterState} {rs : Array Route} (hmain : st.main = mainRib rs) {c : Route}
    (hc : c ∈ rs) (hnr : c.nonRouting = false) : ∃ y ∈ mainRib rs, y.network = c.network := by
  have := hmain
  exact mainRib_nonempty ⟨c, hc, rfl, hnr⟩

theorem sourceKey_rf {y z : Route} (h : sourceKey y = sourceKey z) :
    y.network = z.network ∧ y.bgp.map (·.receivedFrom) = z.bgp.map (·.receivedFrom) := by
  simp only [sourceKey, Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1⟩

/-- The candidates for the destination of a router other than `edge0_0` come from its
neighbors: each is received over a link `l`, as the export of a route its sender holds. -/
theorem cand_from {i : Nat} (hi : i < 20) (hi12 : i ≠ 12) {p : BgpProcess} (hp : (rt i).bgp = some p)
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {cands : Array Route}
    (hcands : (rt i).bgpCandidates network.routers p X old oldMain #[] = .ok cands)
    (hold : KeepsBlock blk (U i) old) {y : Route} (hy : y ∈ cands) (hyd : y.network = dst) :
    ∃ l ∈ (rt i).bgpLinks, ∃ xs, (network.routers[l.sender]!).exports (X l.sender) l.session.reverse = .ok xs ∧
      ∃ x ∈ xs, Bgp.importRoute (rt i).config l.session x = .ok (some y) := by
  obtain ⟨_, hbgpok, _, _, hann, _, _, _⟩ := basic hi
  have hc := chk hi
  unfold chkRouter at hc
  rw [if_neg hi12] at hc
  unfold cOther cRoutes at hc
  simp only [Bool.and_eq_true, Array.all_eq_true'] at hc
  have hroutes := hc.2.1.1.1.2
  rcases bgpCandidates_from hcands hy with ⟨pol, mech, x, hx, hred⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hyy⟩
  · exfalso
    have hxn : x.network = dst := by rw [← redistribute_network hred]; exact hyd
    have hxU : x ∈ U i := (Every.ofKeeps hold).1 x hx (by show blk x.network = true; simp [blk, hxn])
    have hxb := hroutes x (Array.mem_filter.mpr ⟨hxU, by simp [blk, hxn]⟩)
    try simp only [Bool.and_eq_true] at hxb
    rw [redistribute_bgpRoute hxb.1.1.1] at hred
    cases hred
  · rw [hann] at ha; simp at ha
  · refine ⟨l, hl, xs, ?_, x, hx, himp⟩
    have hs := (basic hi).2.2.2.2.2.1 l hl
    rw [Array.getElem?_eq_getElem hs] at hk
    cases hk
    rw [getElem!_pos network.routers l.sender hs]
    exact hxs
  · simp at ha
  · exfalso
    unfold bgpOk at hbgpok
    rw [hp] at hbgpok
    simp only [Bool.and_eq_true, Array.isEmpty_iff] at hbgpok
    obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hyy
    rw [hbgpok.2] at ha
    simp at ha

theorem bgp_of {j : Nat} (hj : j < 20) : ∃ p, (rt j).bgp = some p ∧
    (rt j).config.exportBgpFromBgpRib = true ∧ (Bgp.ribSettings p).multipath = false ∧
    p.aggregates = #[] := by
  have h := (basic hj).2.1
  unfold bgpOk at h
  cases hp : (rt j).bgp with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at h
    exact ⟨p, rfl, h.1.1, h.1.2, h.2⟩

theorem other_of {i : Nat} (hi : i < 20) (hi12 : i ≠ 12) :
    cRoutes i = true ∧ cDom i = true ∧ cFrom i = true ∧ cGood i = true := by
  have hc := chk hi
  unfold chkRouter at hc
  rw [if_neg hi12] at hc
  unfold cOther at hc
  simp only [Bool.and_eq_true] at hc
  exact ⟨hc.2.1.1.1, hc.2.1.1.2, hc.2.1.2, hc.2.2⟩

theorem S_of {i : Nat} (hi12 : i ≠ 12) {x : Route} (hx : x ∈ dstU i) (hl : plen x = d i) :
    x ∈ S i := by
  unfold S; rw [if_neg hi12]; exact Array.mem_filter.mpr ⟨hx, by simp [hl]⟩

theorem S_dst {i : Nat} {x : Route} (hx : x ∈ S i) : x ∈ dstU i := by
  unfold S at hx
  split at hx
  · subst_vars; exact hx
  · exact (Array.mem_filter.mp hx).1

theorem dstU_of {i : Nat} {x : Route} (hx : x ∈ U i) (hn : x.network = dst) : x ∈ dstU i :=
  Array.mem_filter.mpr ⟨hx, by simp [blk, hn]⟩

theorem blk_iff {x : Route} : blk x.network = true ↔ x.network = dst := by simp [blk]

theorem good_update (i : Fin network.size) (hi12 : i.val ≠ 12) (Y : Fin network.size → RouterState)
    (hY : ∀ k : Fin network.size, Inv k.val (Y k)) (hU : Upd i.val (Y i))
    (hG : ∀ k : Fin network.size, isGood i.val k.val = true → Good k.val (Y k)) :
    Good i.val (network.system.update i Y #[]) := by
  have hi := lt20 i
  obtain ⟨st, hst, he⟩ := upd_step i Y
  rw [he]
  obtain ⟨hidx, _, hospf, hisis, _, _, _, _⟩ := basic hi
  obtain ⟨hroutes, hdom, hfrom, hgood⟩ := other_of hi hi12
  unfold cRoutes at hroutes
  unfold cDom at hdom
  unfold cFrom at hfrom
  unfold cGood at hgood
  simp only [Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true', Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq, decide_eq_false_iff_not,
    Nat.not_lt] at hroutes hdom hfrom hgood
  obtain ⟨hbase, hroutes⟩ := hroutes
  obtain ⟨hfrom1, hfrom2⟩ := hfrom
  obtain ⟨⟨l0, hl0, hl0g⟩, hgall⟩ := hgood
  have hXi : network.states Y i.val = Y i := states_at Y i
  have hXinv : ∀ n, Inv n (network.states Y n) := states_inv hY
  obtain ⟨p, hp, _, hmp, _⟩ := bgp_of hi
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  rw [hidx] at hbgpStep
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (network.states Y i.val).main)
      (network.states Y i.val).bgp cands).2 := by rw [← hsel]
  have hbgpB : bgpBlockB network blk U menu (rt i.val) = true := by
    have hbc := blockA (rt_mem hi)
    unfold Network.blockRouterCheck at hbc; simp only [Bool.and_eq_true] at hbc; exact hbc.2
  have hfit0 := bgpCandidates_block hp hcands hbgpB (by rw [hidx]; exact (hXinv _).1) (by simp)
    (fun l _ => (hXinv _).1)
  rw [hidx] at hfit0
  -- A shortest candidate, from a neighbor one hop closer.
  obtain ⟨hs0, hk0, hadd0, _⟩ := link_info hi hl0
  obtain ⟨⟨b0, hb0, hb0G, hb0keep⟩, _, _⟩ := hG ⟨l0.sender, hs0⟩ hl0g
  have hcl0 := (hgall l0 hl0).resolve_left (by simp [hl0g])
  obtain ⟨k, e, z, hk, hexp0, himp0⟩ := ieOpt_spec (hcl0.2 b0 hb0G)
  rw [hk0] at hk; cases hk
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl0 hk0
  have hXl0 : network.states Y l0.sender = Y ⟨l0.sender, hs0⟩ := states_at Y ⟨_, hs0⟩
  have hs0' : l0.sender < 20 := by have := size_eq; omega
  obtain ⟨pk, hpk, hexpk, _, _⟩ := bgp_of hs0'
  rw [rt_eq hs0] at hpk hexpk
  have he0 : e ∈ xs := by
    rw [hXl0] at hxs
    refine exports_mem' hxs hpk hadd0 hb0 ?_ hexp0
    rcases hb0keep with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hexpk, h⟩
  have hz0 : z ∈ ie (rt i.val) l0 b0 := mem_ie hk0 (Or.inl hexp0) himp0
  have hb0S : b0 ∈ S l0.sender := (basic hs0').2.2.2.2.2.2.1 b0 hb0G
  obtain ⟨⟨hzlen, hznh⟩, hzblk⟩ := hcl0.1 b0 hb0S z hz0
  have hzn : z.network = dst := blk_iff.mp hzblk
  have hres : resolvedIn (Rib.ofRoutes (network.states Y i.val).main) z = true := by
    unfold resolvedIn; rw [hznh]; simp [hXi, hU.2 l0 hl0]
  obtain ⟨y, hy, hsk⟩ := (bgpCandidates_mem hcands).2 l0 hl0 _ hk0 xs hxs e he0 z himp0 hres
  obtain ⟨hyn, hyrf⟩ := sourceKey_rf hsk
  have hyd : y.network = dst := hyn.trans hzn
  obtain ⟨l, hl, xs', hxs', x', hx', himp'⟩ :=
    cand_from hi hi12 hp hcands ((hXinv _).1) hy hyd
  obtain ⟨hs, hk, hadd, hgen⟩ := link_info hi hl
  rw [getElem!_pos network.routers l.sender hs] at hxs'
  have hx'n : x'.network = dst := by rw [← (importRoute_network himp').1]; exact hyd
  have hKl := (hXinv l.sender).1
  obtain ⟨x'', hx''U, _, hx''e⟩ := exports_inBlock hxs' (Every.ofKeeps hKl).2.2.1
    (Every.ofKeeps hKl).1 hadd hgen hx' (blk_iff.mpr hx'n)
  have hy_ie : y ∈ ie (rt i.val) l x'' := mem_ie hk hx''e himp'
  have hx''n : x''.network = dst := by
    rcases hx''e with h | ⟨_, h⟩
    · rw [← (exportRoute_network h).1]; exact hx'n
    · rw [← (exportMainRibRoute_network h).1]; exact hx'n
  have hrf := hfrom1 l hl x'' (dstU_of hx''U hx''n) y hy_ie
  have hrf0 := hfrom1 l0 hl0 b0 (S_dst hb0S) z hz0
  have hsame : l.sender = l0.sender := by
    rcases hfrom2 l hl l0 hl0 with h | h
    · exfalso; apply h
      rw [hyrf, hrf0] at hrf
      simpa using hrf.symm
    · exact h
  have hlg : isGood i.val l.sender = true := by rw [hsame]; exact hl0g
  obtain ⟨_, hGb, hGm⟩ := hG ⟨l.sender, hs⟩ hlg
  have hXl : network.states Y l.sender = Y ⟨l.sender, hs⟩ := states_at Y ⟨_, hs⟩
  rw [hXl] at hxs'
  obtain ⟨x3, hx3S, _, hx3e⟩ := exports_inBlock hxs' hGb hGm hadd hgen hx' (blk_iff.mpr hx'n)
  have hy3 := mem_ie hk hx3e himp'
  have hcl := (hgall l hl).resolve_left (by simp [hlg])
  have hylen : plen y = d i.val := (hcl.1 x3 hx3S y hy3).1.1
  -- Shortest candidates win.
  have hdomin := selectBgp_dominant (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y i.val).main) (old := (network.states Y i.val).bgp)
    (p := dst) (S := fun x => plen x = d i.val) ⟨y, hy, hyd, hylen⟩ (by
      intro c hc hcd hcS s hs hsd hsS igp arr
      have hcU : c ∈ dstU i.val := dstU_of (hfit0 c hc (blk_iff.mpr hcd)) hcd
      have hsU : s ∈ dstU i.val := dstU_of (hfit0 s hs (blk_iff.mpr hsd)) hsd
      have hsS' : s ∈ S i.val := S_of hi12 hsU hsS
      have hcr := hroutes c hcU
      have hsr := hroutes s hsU
      have hlt : d i.val < plen c := by omega
      rcases hdom c hcU with h | h
      · omega
      · obtain ⟨h1, h2⟩ := h s hsS'
        exact Bgp.beats_of_prefCmp _ hsr.2 hcr.2 h1 h2 igp arr)
  rw [← hbest] at hdomin
  have hbestS : Every (Fits blk (S i.val)) st.bgpBest := by
    intro x hx hxb
    have hxd := blk_iff.mp hxb
    have hxc : x ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hx))
    exact S_of hi12 (dstU_of (hfit0 x hxc hxb) hxd) (hdomin x hx hxd)
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y i.val).main) (old := (network.states Y i.val).bgp) hy
  rw [← hbest] at hb
  have hbd : b.network = dst := hbn.trans hyd
  have hbS : b ∈ S i.val := hbestS b hb (blk_iff.mpr hbd)
  -- The main RIB.
  obtain ⟨others, hothers, hmain2⟩ := step_main_block hst (blockA (rt_mem hi))
    (Array.all_eq_true'.mpr (fun x hx => by simp [outsideB, hbase x hx]))
    ((hXinv _).1) (by rw [hospf]; simp) (by rw [hisis]; simp)
  simp only [hp] at hmain2
  have hexpo : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  rw [hexpo] at hmain2
  have hbm : b ∈ st.main := by
    rw [hmain2]
    apply mem_mainRib_of_only (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, ?_⟩))
    · exact (hroutes b (S_dst hbS)).1.1.2
    · intro y' hy' hy'n _
      rcases Array.mem_append.mp hy' with h | h
      · exact absurd (blk_iff.mpr (hy'n.trans hbd)) (hothers y' h)
      · have h' := (Array.mem_filter.mp h).1
        rw [hbest] at h' hb
        exact selectBgp_unique h' hb hy'n
    · simp [(hroutes b (S_dst hbS)).1.1.2]
  refine ⟨⟨b, hb, ?_, Or.inl ?_⟩, hbestS, ?_⟩
  · unfold G; rw [if_neg hi12]; exact hbS
  · rw [hmain2] at hbm ⊢; exact isActive_mainRib hbm
  · intro x hx hxb
    rw [hmain2] at hx
    rcases Array.mem_append.mp (mem_mainRib hx) with h | h
    · exact absurd hxb (hothers x h)
    · exact hbestS x (Array.mem_filter.mp h).1 hxb

/-- A route a router originates from its main RIB is among its candidates, up to the route
that wins for its network and origin. -/
theorem orig_cand {r : Router} {p : BgpProcess} {X : Nat → RouterState} {old : RouterState}
    {oldMain : Rib} {cands : Array Route}
    (hcands : r.bgpCandidates network.routers p X old oldMain #[] = .ok cands) {x : Route}
    (hx : x ∈ old.main) {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    {o : Route} (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol)
    (hred : Bgp.redistribute r.config p pol mech x = .ok (some o)) :
    ∃ y ∈ cands, y.network = o.network := by
  unfold Router.bgpCandidates at hcands
  obtain ⟨originated, horig, h⟩ := bind_ok hcands
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hmem : (name, mech) ∈ (if r.config.exportBgpFromBgpRib = true then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simpa [bgpOrigination] using hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have ho : o ∈ originated := by
    refine collect_mem horig hmem hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (Array.mem_toList_iff.mpr hx) (zs := #[o])
      (by simp [hred, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y1, hy1, hy1n⟩ := localBest_nonempty (p := p) ho
  obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy1) :
      y1 ∈ localBest p originated ++ (announced ++ received ++ external).filter (fun x =>
        match x.nextHop with
        | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
        | _ => true) ++ aggs)
  exact ⟨y2, hy2, (sourceKey_rf hy2k).1.trans hy1n⟩

theorem good12_update (i : Fin network.size) (hi12 : i.val = 12) (Y : Fin network.size → RouterState)
    (hY : ∀ k : Fin network.size, Inv k.val (Y k)) (hU : Upd i.val (Y i)) :
    Good i.val (network.system.update i Y #[]) := by
  have hi := lt20 i
  have hinv := inv_update i Y hY
  obtain ⟨st, hst, he⟩ := upd_step i Y
  rw [he] at hinv ⊢
  obtain ⟨hidx, _, _, _, hann, _, _, _⟩ := basic hi
  have hc := chk hi
  unfold chkRouter at hc
  rw [if_pos hi12] at hc
  simp only [Bool.and_eq_true] at hc
  have h12 := hc.2
  unfold c12 at h12
  simp only [Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true',
    Array.contains_iff_mem, Array.isEmpty_iff] at h12
  obtain ⟨⟨⟨⟨⟨⟨⟨hnone, hdst⟩, hcn⟩, hon⟩, horf⟩, hbase⟩, hcd⟩, horig⟩ := h12
  rw [← hi12] at hnone hdst hbase horig
  have hXi : network.states Y i.val = Y i := states_at Y i
  have hXinv : ∀ n, Inv n (network.states Y n) := states_inv hY
  obtain ⟨p, hp, _, _, hagg⟩ := bgp_of hi
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  rw [hidx] at hbgpStep
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (network.states Y i.val).main)
      (network.states Y i.val).bgp cands).2 := by rw [← hsel]
  have hbgpB : bgpBlockB network blk U menu (rt i.val) = true := by
    have hbc := blockA (rt_mem hi)
    unfold Network.blockRouterCheck at hbc; simp only [Bool.and_eq_true] at hbc; exact hbc.2
  have hfit0 := bgpCandidates_block hp hcands hbgpB (by rw [hidx]; exact (hXinv _).1) (by simp)
    (fun l _ => (hXinv _).1)
  rw [hidx] at hfit0
  -- Every candidate for the destination is the route `edge0_0` originates.
  have hall : ∀ y ∈ cands, y.network = dst → y = orig := by
    intro y hy hyd
    have hyD : y ∈ dstU i.val := dstU_of (hfit0 y hy (blk_iff.mpr hyd)) hyd
    rcases bgpCandidates_from hcands hy with ⟨pol, mech, x, hx, hred⟩ | ⟨a, ha, _⟩ |
        ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hyy⟩
    · have := redistribute_nonRouting hred
      rcases hdst y hyD with rfl | rfl
      · rw [hcn] at this; cases this
      · rfl
    · rw [hann] at ha; simp at ha
    · exfalso
      obtain ⟨hs, hk', hadd, hgen⟩ := link_info hi hl
      rw [hk'] at hk; cases hk
      have hxn : x.network = dst := by rw [← (importRoute_network himp).1]; exact hyd
      have hKl := (hXinv l.sender).1
      obtain ⟨x'', hx''U, _, hx''e⟩ := exports_inBlock hxs (Every.ofKeeps hKl).2.2.1
        (Every.ofKeeps hKl).1 hadd hgen hx (blk_iff.mpr hxn)
      have hx''n : x''.network = dst := by
        rcases hx''e with h | ⟨_, h⟩
        · rw [← (exportRoute_network h).1]; exact hxn
        · rw [← (exportMainRibRoute_network h).1]; exact hxn
      have hy_ie : y ∈ ie (rt i.val) l x'' := mem_ie hk' hx''e himp
      rw [hnone l hl x'' (dstU_of hx''U hx''n)] at hy_ie
      simp at hy_ie
    · simp at ha
    · exfalso
      obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hyy
      rw [hagg] at ha
      simp at ha
  -- It is a candidate.
  rw [hp] at horig
  simp only [List.any_eq_true] at horig
  obtain ⟨⟨name, mech⟩, hnm, hm⟩ := horig
  split at hm
  · rename_i pol hpol
    split at hm
    · rename_i o hred
      have hconn : conn ∈ (network.states Y (rt i.val).index).main := by
        rw [hidx, hXi]; exact hU.1 hi12
      rw [hidx] at hconn
      obtain ⟨y, hy, hyn⟩ := orig_cand hcands hconn hnm hpol hred
      have hyd : y.network = dst := by rw [hyn]; simpa using hm
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (network.states Y i.val).main) (old := (network.states Y i.val).bgp) hy
      have hbo : b = orig := hall b (mem_selectBgp (Or.inr hb)) (hbn.trans hyd)
      rw [← hbest] at hb
      have hS : S i.val = dstU i.val := by unfold S; rw [if_pos hi12, hi12]
      refine ⟨⟨b, hb, ?_, Or.inr ?_⟩, ?_, ?_⟩
      · unfold G; rw [if_pos hi12, hbo]; simp
      · rw [hbo]; exact horf
      · intro x hx hxb
        rw [hS]
        exact dstU_of ((Every.ofKeeps hinv.1).2.2.1 x hx hxb) (blk_iff.mp hxb)
      · intro x hx hxb
        rw [hS]
        exact dstU_of ((Every.ofKeeps hinv.1).1 x hx hxb) (blk_iff.mp hxb)
    · cases hm
  · cases hm

theorem main_least {st : RouterState} {rs : Array Route} (hmain : st.main = mainRib rs) {c : Route}
    (hc : c ∈ rs) (hnr : c.nonRouting = false) :
    ∃ y ∈ st.main, y ∈ rs ∧ y.nonRouting = false ∧ y.network = c.network ∧
      Rib.morePreferred (Rib.mainPreference c) (Rib.mainPreference y) = false := by
  rw [hmain]
  obtain ⟨y, hy, hyn, hyp⟩ := bestBy_least (key := Rib.mainPreference)
    (Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩ : c ∈ rs.filter (!·.nonRouting))
  have hy' : y ∈ mainRib rs := hy
  exact ⟨y, hy', mem_mainRib hy', mainRib_nonRouting hy', hyn, hyp⟩

theorem upd_update (i : Fin network.size) (Y : (Fin network.size → RouterState))
    (hY : ∀ k : Fin network.size, Inv k.val (Y k)) : Upd i.val (network.system.update i Y #[]) := by
  have hi := lt20 i
  have hinv := inv_update i Y hY
  obtain ⟨st, hst, he⟩ := upd_step i Y
  rw [he] at hinv ⊢
  obtain ⟨ospfRes, isisRes, stat, gens, hospfStep, hisisStep, hbgpStep, hstat, hgens, _, _, hmain⟩ :=
    step_parts hst
  have hc := chk hi
  unfold chkRouter at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨_, hres⟩, hrest⟩ := hc
  have hmainU := (Every.ofKeeps hinv.1).1
  refine ⟨fun h12 => ?_, fun l hl => ?_⟩
  · rw [h12] at hrest hmainU hmain
    simp only [↓reduceIte] at hrest
    unfold c12 at hrest
    simp only [Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true, beq_iff_eq,
      Bool.not_eq_true', Array.contains_iff_mem] at hrest
    obtain ⟨⟨⟨⟨⟨⟨⟨_, hdst⟩, hcn⟩, hon⟩, _⟩, hbase⟩, hcd⟩, _⟩ := hrest
    have hcd : conn.network = dst := by simpa using hcd
    obtain ⟨y, hy, hyn⟩ := main_has hmain (c := conn) (by simp [hbase]) hcn
    rw [hmain] at hmainU ⊢
    have hyU : y ∈ U 12 := hmainU y hy (by show blk y.network = true; rw [hyn, hcd]; simp [blk])
    have hyD : y ∈ dstU 12 := Array.mem_filter.mpr ⟨hyU, by rw [hyn, hcd]; simp [blk]⟩
    rcases hdst y hyD with rfl | rfl
    · exact hy
    · have := mainRib_nonRouting hy; rw [hon] at this; cases this
  · obtain ⟨hidx, _, _, _, hann, _, _, _, hcs, hgr, hospf, hisis, hkeep, hext, hadm⟩ := basic hi
    obtain ⟨p, hp, _, hmp, hagg⟩ := bgp_of hi
    -- The other parts of the main RIB are empty.
    have hstat' : stat = #[] := by
      unfold Router.activeStatics at hstat
      rw [hcs] at hstat
      simp [Router.collect, pure, Except.pure] at hstat
      exact hstat
    have hgens' : gens = #[] := by
      unfold Router.generated at hgens
      simp [hgr, pure, Except.pure] at hgens
      exact hgens
    have hospf' : ospfRes.2.2.2.2 = #[] := by
      unfold Router.ospfStep at hospfStep
      rw [hospf] at hospfStep
      simp [pure, Except.pure] at hospfStep
      rw [← hospfStep]
    have hisis' : isisRes.2.2 = #[] := by
      unfold Router.isisStep at hisisStep
      rw [hisis] at hisisStep
      simp [pure, Except.pure] at hisisStep
      rw [← hisisStep]
    rw [hstat', hgens', hospf', hisis', hp] at hmain
    have hexpo : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
      unfold exposed; simp [hmp]
    dsimp only at hmain
    rw [hexpo] at hmain
    rw [hidx] at hbgpStep
    obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgpStep
    have hadmin := bgpCandidates_admin hcands hkeep hann hagg (m := 1)
      (by intro e he; rw [hext] at he; simp at he) hadm
    unfold cResolve at hres
    simp only [Array.all_eq_true', Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hres
    obtain ⟨c, hc, ⟨⟨hcnr, hcnet⟩, hcadm⟩, hub⟩ := hres l hl
    obtain ⟨y, hy, hyrs, hynr, hyn, hyp⟩ := main_least hmain (c := c) (by simp [hc]) hcnr
    have hyb : y ∈ (rt i.val).base := by
      simp only [Array.mem_append, Array.mem_filter] at hyrs
      rcases hyrs with ((((h | h) | h) | h) | h) | ⟨h, _⟩
      · exact h
      · simp at h
      · simp at h
      · simp at h
      · simp at h
      · exfalso
        have hyc : y ∈ cands := by
          have : (st.bgp, st.bgpBest) = _ := hsel
          exact mem_selectBgp (Or.inr (by rw [← this]; exact h))
        have := hadmin y hyc hynr
        simp [Rib.morePreferred, Rib.mainPreference, hcadm] at hyp
        omega
    have hyf : y.nonForwarding = false := by
      rcases hub y hyb with h | h
      · exact absurd hyn h
      · exact h
    rw [hmain] at hy ⊢
    exact resolvable_mainRib hy hyf c.network.len.isLt (by rw [hyn]; exact hcnet)

end FatTree.Plain.K4.Sol
