import experiments.fattree.runs.trial.Data
import experiments.fattree.runs.trial.Liveness
import experiments.fattree.runs.trial.RouterFacts

namespace FatTree.Guarded.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

theorem allChecks_ok : allChecks = true := by native_decide

theorem checks :
    network.stepCheck = true ∧ network.routers.all (network.blockRouterCheck blk U menu) = true ∧
    network.routers.all fwdRouterB = true ∧ indexOk = true ∧ noSelf = true ∧ vfCheck = true ∧
    rootOnly = true ∧ rootOrig = true ∧ rootNoImp = true ∧
    (List.range network.size).all nhCovered = true ∧ coverAll = true := by
  have h := allChecks_ok
  simp only [allChecks, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem index_eq (i : Fin network.size) : network.routers[i].index = i.val := by
  have h := checks.2.2.2.1
  simp only [indexOk, List.all_eq_true, beq_iff_eq] at h
  exact h i (List.mem_finRange i)

theorem getD_eq (i : Fin network.size) : network.routers.getD i.val default = network.routers[i] := by
  simp [Array.getD, i.isLt]

/-! ## The invariant -/

def Inv (k : Nat) (x : RouterState) : Prop := KeepsBlock blk (U k) x ∧ AllFwd x

theorem inv_empty (k : Nat) : Inv k {} :=
  ⟨keepsBlock_empty, by simp [AllFwd, RouterState.routes, Every]⟩

theorem inv_states (Y : Fin network.size → RouterState) (hY : ∀ k : Fin network.size, Inv k.val (Y k))
    (k : Nat) : Inv k (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact inv_empty k

theorem update_eq (i : Fin network.size) (Y : network.system.States) :
    ∃ st, network.routers[i].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update i Y #[] = st :=
  update_ok network checks.1 i Y #[] (by simp)

theorem inv_step (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ k : Fin network.size, Inv k.val (Y k)) {st : RouterState}
    (hst : network.routers[i].step network.routers (network.states Y) #[] = .ok st) :
    Inv i.val st := by
  have hidx := index_eq i
  have hr : network.routers[i] ∈ network.routers := Array.getElem_mem _
  refine ⟨?_, ?_⟩
  · have hc : network.blockRouterCheck blk U menu network.routers[i] = true := by
      have := checks.2.1
      simp only [Array.all_eq_true'] at this
      exact this _ hr
    have := step_block (menu := menu) hst hc
      (by rw [hidx]; exact (inv_states Y hY _).1) (by simp)
      (fun l _ => (inv_states Y hY _).1) (fun l _ => (inv_states Y hY _).1)
      (fun l _ => (inv_states Y hY _).1)
    rwa [hidx] at this
  · have hc : fwdRouterB network.routers[i] = true := by
      have := checks.2.2.1
      simp only [Array.all_eq_true'] at this
      exact this _ hr
    exact step_fwd hst hc (fun k => (inv_states Y hY k).2) (by simp)

theorem inv_update (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ k : Fin network.size, Inv k.val (Y k)) : Inv i.val (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq]
  exact inv_step i Y hY hst

theorem inv_run (ψ : Schedule network.size) (env : network.system.Env)
    (henv : ∀ t i, Quiet network i (env t i)) :
    ∀ t (i : Fin network.size), Inv i.val (network.system.run ψ env network.init t i) :=
  System.run_invariant_adm network.system (Quiet network) (fun i x => Inv i.val x) network.init
    (fun i => inv_empty i.val)
    (fun i Y x hx hY => by
      have hx : x = #[] := hx
      subst hx
      exact inv_update i Y hY) ψ env henv

/-! ## Valley-free routes -/

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : UpThenDown l := by
  simp only [upThenDownB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem vf_of (i : Fin network.size) (r : Route) (h : vfB i r = true) : ValleyFree network i r := by
  unfold vfB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upThenDown_of h⟩
  · cases h

theorem vf_of_inv (i : Fin network.size) (x : RouterState) (h : Inv i.val x) (r : Route)
    (hs : Selects x r) : ValleyFree network i r := by
  have hin : InBlock blk r := by simp [InBlock, blk, hs.2]
  have hrU : r ∈ U i.val := (Every.ofKeeps h.1).2.2.1 r hs.1 hin
  have hv := checks.2.2.2.2.2.1
  simp only [vfCheck, List.all_eq_true, Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    ne_eq] at hv
  rcases hv i (List.mem_finRange i) r hrU with h' | h'
  · exact absurd hs.2 h'
  · exact vf_of i r h'

/-! ## Next hops resolve, and the root holds its connected route -/

def Base (i : Nat) (x : RouterState) : Prop :=
  (∀ nh ∈ NH i, Bgp.resolvable (Rib.ofRoutes x.main) nh = true) ∧ (i = root → dstConn ∈ x.main)

theorem rootOnly_facts : dstConn ∈ (network.routers.getD root default).base ∧
    dstConn.nonRouting = false ∧ dstConn.network = FatTree.dst ∧ dstConn.isBgpRoute = false ∧
    ∀ y ∈ U root, y.network = FatTree.dst → y.nonRouting = false → y = dstConn := by
  have h := checks.2.2.2.2.2.2.1
  simp only [rootOnly, Bool.and_eq_true, Array.contains_iff_mem, Bool.not_eq_true',
    beq_iff_eq, Array.all_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, fun y hy hd hn => ?_⟩
  rcases h5 y hy with (h | h) | h
  · simp [hd] at h
  · rw [hn] at h; cases h
  · simpa using h

theorem main_has {st : RouterState} {b s g o i f : Array Route}
    (_ : st.main = mainRib (b ++ s ++ g ++ o ++ i ++ f)) {c : Route} (hc : c ∈ b)
    (hnr : c.nonRouting = false) :
    ∃ y ∈ mainRib (b ++ s ++ g ++ o ++ i ++ f), y.network = c.network :=
  mainRib_nonempty ⟨c, by simp [hc], rfl, hnr⟩

theorem base_step (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ k : Fin network.size, Inv k.val (Y k)) {st : RouterState}
    (hst : network.routers[i].step network.routers (network.states Y) #[] = .ok st) :
    Base i.val st := by
  have hinv := inv_step i Y hY hst
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨fun nh hnh => ?_, fun hroot => ?_⟩
  · have hcov := checks.2.2.2.2.2.2.2.2.2.1
    simp only [List.all_eq_true, List.mem_range] at hcov
    have hcov := hcov i.val i.isLt
    simp only [nhCovered, List.all_eq_true, Array.any_eq_true', Bool.and_eq_true,
      Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at hcov
    obtain ⟨c, hc, hnr, len, _, hlen⟩ := hcov nh hnh
    rw [getD_eq] at hc
    obtain ⟨y, hy, hyn⟩ := main_has hmain hc hnr
    have hfwd : y.nonForwarding = false := (AllFwd.tables hinv.2).1 y (hmain ▸ hy)
    rw [hmain]
    exact resolvable_mainRib hy hfwd len.isLt (hyn.trans hlen)
  · obtain ⟨hb, hnr, hnet, _, honly⟩ := rootOnly_facts
    rw [← hroot, getD_eq] at hb
    rw [← hroot] at honly
    obtain ⟨y, hy, hyn⟩ := main_has hmain hb hnr
    have hyU : y ∈ U i.val := (Every.ofKeeps hinv.1).1 y (hmain ▸ hy)
      (by simp [InBlock, blk, hyn, hnet])
    have := honly y hyU (hyn.trans hnet) (mainRib_routing hy)
    rw [hmain, ← this]
    exact hy

theorem base_update (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ k : Fin network.size, Inv k.val (Y k)) : Base i.val (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq]
  exact base_step i Y hY hst

/-! ## Selecting a route for the destination -/

def Sel (i : Nat) (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ (i = root → r ≠ dstConn)

theorem states_fin (Y : Fin network.size → RouterState) (i : Fin network.size) :
    network.states Y i.val = Y i := by
  simp [Network.states, i.isLt]

theorem rootOrig_sound : ∃ p, (network.routers.getD root default).bgp = some p ∧
    ∃ name mech pol y, (name, mech) ∈ bgpOrigination (network.routers.getD root default).config p ∧
      name.bind (network.routers.getD root default).config.routingPolicies.find? = some pol ∧
      Bgp.redistribute (network.routers.getD root default).config p pol mech dstConn = .ok (some y) ∧
      y.network = FatTree.dst := by
  have h := checks.2.2.2.2.2.2.2.1
  unfold rootOrig at h
  split at h
  · rename_i p hp
    refine ⟨p, hp, ?_⟩
    simp only [List.any_eq_true] at h
    obtain ⟨⟨name, mech⟩, hmem, h⟩ := h
    split at h
    · rename_i pol hpol
      split at h
      · rename_i y hy
        exact ⟨name, mech, pol, y, hmem, hpol, hy, by simpa using h⟩
      · cases h
    · cases h
  · cases h

theorem rootNoImp_sound :
    (network.routers.getD root default).announcements = #[] ∧
    (∃ p, (network.routers.getD root default).bgp = some p ∧ p.aggregates = #[]) ∧
    ∀ l ∈ (network.routers.getD root default).bgpLinks, ∃ k, network.routers[l.sender]? = some k ∧
      l.session.reverse.additionalPaths = false ∧
      (∀ g ∈ l.session.reverse.localEnd.peer.generatedRoutes, outsideB blk g.network = true) ∧
      ∀ x ∈ U l.sender, x.network = FatTree.dst →
        noImp (network.routers.getD root default) l (Bgp.exportRoute k.config l.session.reverse x) = true ∧
        (x.isBgpRoute = false → noImp (network.routers.getD root default) l
          (Bgp.exportMainRibRoute k.config l.session.reverse x (attrOf k)) = true) := by
  have h := checks.2.2.2.2.2.2.2.2.1
  unfold rootNoImp at h
  simp only [Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true'] at h
  obtain ⟨⟨ha, hagg⟩, hl⟩ := h
  refine ⟨ha, ?_, fun l hlm => ?_⟩
  · split at hagg
    · rename_i p hp
      exact ⟨p, hp, by simpa using hagg⟩
    · cases hagg
  · have h := hl l hlm
    split at h
    · rename_i k hk
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true,
        beq_eq_false_iff_ne, ne_eq] at h
      obtain ⟨⟨hap, hgen⟩, hx⟩ := h
      refine ⟨k, hk, hap, hgen, fun x hx' hxd => ?_⟩
      rcases hx x hx' with h | ⟨h1, h2⟩
      · exact absurd hxd h
      · exact ⟨h1, fun hb => by rcases h2 with h2 | h2 <;> simp_all⟩
    · cases h

theorem sel_root_step (i : Fin network.size) (hi : i.val = root) (Y : Fin network.size → RouterState)
    (hY : ∀ k : Fin network.size, Inv k.val (Y k)) (hb : Base i.val (Y i)) :
    Sel i.val (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [index_eq i, states_fin] at hbgp
  obtain ⟨p, hp, name, mech, pol, y, hmem, hfind, hred, hyn⟩ := rootOrig_sound
  obtain ⟨hann, ⟨p', hp', hagg⟩, hlinks⟩ := rootNoImp_sound
  rw [← hi, getD_eq] at hp hmem hfind hred hp' hann hlinks
  rw [hp] at hp'
  cases hp'
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hx : dstConn ∈ (Y i).main := hb.2 hi
  obtain ⟨z, hz, hzn⟩ := bgpCandidates_originated hc hmem hfind hx hred
  obtain ⟨b, hb', hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hz
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).2 :=
    congrArg Prod.snd hsel
  refine ⟨b, hbest ▸ hb', hbn.trans (hzn.trans hyn), fun _ hbd => ?_⟩
  subst hbd
  obtain ⟨_, hnr, _, _, _⟩ := rootOnly_facts
  have hbc : dstConn ∈ cands := mem_selectBgp (Or.inr hb')
  rcases bgpCandidates_from hc hbc with ⟨_, _, _, _, hr'⟩ | ⟨a, ha, _⟩ |
      ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hbys⟩
  · rw [redistribute_nonRouting hr'] at hnr; cases hnr
  · rw [hann] at ha; simp at ha
  · obtain ⟨k', hk', hap, hgen, hU⟩ := hlinks l hl
    rw [hk] at hk'
    cases hk'
    have hxn : x.network = FatTree.dst := by
      rw [← (importRoute_network himp).1]; exact rootOnly_facts.2.2.1
    have hkeep := (inv_states Y hY l.sender).1
    obtain ⟨x', hx'U, hx'in, hor⟩ := exports_inBlock hxs (Every.ofKeeps hkeep).2.2.1
      (Every.ofKeeps hkeep).1 hap hgen hx (by simp [InBlock, blk, hxn])
    have hx'd : x'.network = FatTree.dst := by simpa [InBlock, blk] using hx'in
    obtain ⟨h1, h2⟩ := hU x' hx'U hx'd
    rcases hor with he | ⟨hnb, he⟩
    · rw [he] at h1
      exact noRoute_ok h1 himp
    · have h2 := h2 hnb
      unfold attrOf at h2
      rw [he] at h2
      exact noRoute_ok h2 himp
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys _ hbys
    rw [hagg] at ha; simp at ha

theorem impChk_sound {r : Router} {i : Nat} {l : BgpLink} {e : EvalM (Option Route)}
    (h : impChk r i l e = true) : ∃ e' z nh, e = .ok (some e') ∧
      Bgp.importRoute r.config l.session e' = .ok (some z) ∧ z.network = FatTree.dst ∧
      z.nextHop = .ip nh ∧ nh ∈ NH i := by
  unfold impChk at h
  split at h
  · rename_i e'
    split at h
    · rename_i z hz
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hzn, h⟩ := h
      split at h
      · rename_i nh hnh
        exact ⟨e', z, nh, rfl, hz, hzn, hnh, by simpa using h⟩
      · cases h
    · cases h
  · cases h

theorem sendChk_sound {i : Nat} {l : BgpLink} (h : sendChk i l = true) :
    ∃ k r, network.routers[l.sender]? = some k ∧ network.routers[i]? = some r ∧
      l.session.reverse.additionalPaths = false ∧ l.session.reverse.advertiseInactive = true ∧
      (∃ pk, k.bgp = some pk) ∧ (∃ pr, r.bgp = some pr) ∧ l.sender ≠ i ∧ i ≠ root ∧
      ∀ x ∈ U l.sender, x.network = FatTree.dst → ¬ (l.sender = root ∧ x = dstConn) →
        impChk r i l (Bgp.exportRoute k.config l.session.reverse x) = true := by
  unfold sendChk at h
  split at h
  · rename_i k r hk hr
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true,
      beq_eq_false_iff_ne, ne_eq, Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨⟨⟨⟨hap, hadv⟩, hk'⟩, hr'⟩, hne⟩, hroot⟩, hU⟩ := h
    refine ⟨k, r, hk, hr, hap, hadv, hk', hr', hne, hroot, fun x hx hxd hnot => ?_⟩
    rcases hU x hx with (h | h) | h
    · exact absurd hxd h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact absurd h hnot
    · exact h
  · cases h

theorem sel_child_step (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    (hs : sendChk i.val l = true) (p : Fin network.size) (hp : p.val = l.sender)
    (Y : Fin network.size → RouterState) (hY : ∀ k : Fin network.size, Inv k.val (Y k))
    (hb : Base i.val (Y i)) (hsel : Sel p.val (Y p)) :
    Sel i.val (network.system.update i Y #[]) := by
  obtain ⟨k, r, hk, hr, hap, hadv, ⟨pk, hpk⟩, ⟨pr, hpr⟩, _, hroot, hU⟩ := sendChk_sound hs
  have hr' : r = network.routers[i] := by
    have : network.routers[i.val]? = some network.routers[i] := by simp [i.isLt]
    rw [this] at hr
    exact (Option.some.inj hr).symm
  subst hr'
  obtain ⟨st, hst, heq⟩ := update_eq i Y
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [index_eq i, states_fin] at hbgp
  obtain ⟨cands, hc, hsel'⟩ := Router.bgpStep_cands hpr hbgp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hxs' := hxs
  rw [← hp, states_fin] at hxs'
  obtain ⟨r0, hr0, hr0n, hr0root⟩ := hsel
  have hr0U : r0 ∈ U p.val :=
    (Every.ofKeeps (hY p).1).2.2.1 r0 hr0 (by simp [InBlock, blk, hr0n])
  rw [hp] at hr0U hr0root
  have himp := hU r0 hr0U hr0n (fun ⟨h1, h2⟩ => hr0root h1 h2)
  obtain ⟨e, z, nh, he, hz, hzn, hznh, hnh⟩ := impChk_sound himp
  have he' : e ∈ xs := exports_mem_adv hxs' hpk hap hadv hr0 he
  have hres : resolvedIn (Rib.ofRoutes (Y i).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp [hb.1 nh hnh]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs e he' z hz hres
  have hyn : y.network = FatTree.dst := (congrArg Prod.fst hyk).trans hzn
  obtain ⟨b, hb', hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings pr)
    (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy
  have hbest : st.bgpBest =
      (selectBgp (Bgp.ribSettings pr) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).2 :=
    congrArg Prod.snd hsel'
  exact ⟨b, hbest ▸ hb', hbn.trans hyn, fun h => absurd h hroot⟩

/-! ## Along the links that work -/

theorem flOf_of_mem {F : List (Fin network.size × Fin network.size)} {a b : Fin network.size}
    (h : (a, b) ∈ FatTree.bothWays network F) : flOf F a.val b.val = true := by
  unfold flOf
  rw [List.any_eq_true]
  exact ⟨(a, b), h, by simp⟩

section
variable (F : List (Fin network.size × Fin network.size)) (ψ : Schedule network.size)
  (hfair : ψ.FairExcept (FatTree.bothWays network F))
  (hself : ∀ i, (i, i) ∉ FatTree.bothWays network F)
  (env : network.system.Env) (henv : ∀ t i, Quiet network i (env t i))
include hfair henv

theorem base_ev (i : Fin network.size) :
    ∃ T, ∀ t, T ≤ t → Base i.val (network.system.run ψ env network.init t i) := by
  refine FatTreeTrial.eventually_of_step network.system ψ env network.init i (hfair.1 i) []
    (by simp) (fun _ _ => True) (by simp) (Base i.val) (fun t _ => ?_)
  have : env (t + 1) i = #[] := henv (t + 1) i
  rw [this]
  exact base_update i _ (fun k => inv_run ψ env henv _ k)

include hself

theorem sel_root_ev (i : Fin network.size) (hi : i.val = root) :
    ∃ T, ∀ t, T ≤ t → Sel i.val (network.system.run ψ env network.init t i) := by
  refine FatTreeTrial.eventually_of_step network.system ψ env network.init i (hfair.1 i) [i]
    (by simpa using hfair.2 i i (hself i)) (fun k x => Base k.val x)
    (by simpa using base_ev F ψ hfair env henv i) (Sel i.val) (fun t hq => ?_)
  have : env (t + 1) i = #[] := henv (t + 1) i
  rw [this]
  exact sel_root_step i hi _ (fun k => inv_run ψ env henv _ k) (hq i (by simp))

theorem reach_ev : ∀ n (i : Fin network.size), i.val ∈ reachN (flOf F) n →
    ∃ T, ∀ t, T ≤ t → Sel i.val (network.system.run ψ env network.init t i) := by
  intro n
  induction n with
  | zero =>
    intro i hi
    simp only [reachN, List.mem_singleton] at hi
    exact sel_root_ev F ψ hfair hself env henv i hi
  | succ n ih =>
    intro i hi
    simp only [reachN, reachStep, List.mem_append, List.mem_map, List.mem_filter,
      Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hi
    rcases hi with hi | ⟨⟨a, j⟩, ⟨⟨he, hsr, hfl⟩, hai⟩⟩
    · exact ih i hi
    · simp only at hai
      subst hai
      have hec : edgeChk (i.val, j) = true := (List.mem_filter.mp he).2
      unfold edgeChk at hec
      split at hec
      · rename_i l hlink
        have hl : l ∈ network.routers[i].bgpLinks := by
          simp only [linkAt] at hlink
          have : network.routers[i.val]? = some network.routers[i] := by simp [i.isLt]
          rw [this] at hlink
          exact Array.mem_of_getElem? hlink
        have hsend : senderOf (i.val, j) = l.sender := by
          simp only [senderOf] at hlink ⊢
          rw [hlink]; rfl
        rw [hsend] at hsr hfl
        obtain ⟨k, _, hk, _, _, _, _, _, hne, _, _⟩ := sendChk_sound hec
        have hlt : l.sender < network.size := by
          rcases Nat.lt_or_ge l.sender network.size with h | h
          · exact h
          · rw [Array.getElem?_eq_none h] at hk; cases hk
        let p : Fin network.size := ⟨l.sender, hlt⟩
        have hpi : p ≠ i := fun h => hne (congrArg Fin.val h)
        have hfresh : ψ.Fresh i p := by
          refine hfair.2 p i (fun hm => ?_)
          have := flOf_of_mem hm
          rw [hfl] at this; cases this
        have hpev := ih p hsr
        refine FatTreeTrial.eventually_of_step network.system ψ env network.init i (hfair.1 i)
          [i, p] (by
            intro k hk
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl
            · exact hfair.2 k k (hself k)
            · exact hfresh)
          (fun k x => if k = i then Base i.val x else Sel p.val x)
          (by
            intro k hk
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl
            · simpa using base_ev F ψ hfair env henv k
            · simpa [hpi] using hpev)
          (Sel i.val) (fun t hq => ?_)
        have : env (t + 1) i = #[] := henv (t + 1) i
        rw [this]
        have hb := hq i (by simp)
        have hs := hq p (by simp)
        simp only [↓reduceIte] at hb
        simp only [hpi, ↓reduceIte] at hs
        exact sel_child_step i hl hec p rfl _ (fun k => inv_run ψ env henv _ k) hb hs
      · cases hec

end

end FatTree.Guarded.K4.Trial
