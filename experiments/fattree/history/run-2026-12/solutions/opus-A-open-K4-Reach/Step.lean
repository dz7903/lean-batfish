import experiments.fattree.runs.trial.LiveDefs
import experiments.fattree.runs.trial.RouterLemmas

/-!
# One update, for liveness

`ready_update`: after an update, a router's main RIB is built from its base routes.
`good_update`: a router that updates when its parent (in `parentTab`) has a route for the
destination it would send, gets one too.
-/

namespace FatTree.Open.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree Reasoning

theorem fact_live : (List.range N.size).all (liveCheckB N) = true := by native_decide

theorem live_of (i : Nat) (hi : i < N.size) : liveCheckB N i = true :=
  List.all_eq_true.mp fact_live i (List.mem_range.mpr hi)

/-- The router's main RIB is built from its base routes and its BGP best paths. -/
theorem main_shape {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) (hs : shapeOkB r = true) :
    ∃ rs, st.main = mainRib rs ∧ (∀ c ∈ r.base, c ∈ rs) ∧
      (∀ y ∈ st.bgpBest, y.nonRouting = false → y ∈ rs) ∧ (∀ y ∈ rs, y ∈ r.base ∨ y ∈ st.bgpBest) := by
  simp only [shapeOkB, Bool.and_eq_true, Option.isNone_iff_eq_none, Array.isEmpty_iff] at hs
  obtain ⟨⟨⟨⟨hospf, hisis⟩, hstat⟩, hgen⟩, hbgp⟩ := hs
  obtain ⟨ospfRes, isisRes, stat, gens, hospfS, hisisS, _, hstatS, hgensS, _, _, hmain⟩ :=
    step_parts h
  have ho : ospfRes.2.2.2.2 = #[] := by
    simp [Router.ospfStep, hospf, pure, Except.pure] at hospfS; rw [← hospfS]
  have hi : isisRes.2.2 = #[] := by
    simp [Router.isisStep, hisis, pure, Except.pure] at hisisS; rw [← hisisS]
  have hst : stat = #[] := by
    simp [Router.activeStatics, hstat, Router.collect, pure, Except.pure] at hstatS; rw [← hstatS]
  have hg : gens = #[] := by
    simp [Router.generated, hgen, pure, Except.pure] at hgensS; rw [← hgensS]
  obtain ⟨p, hp, hmp⟩ : ∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false := by
    cases hb : r.bgp with
    | none => rw [hb] at hbgp; cases hbgp
    | some p => rw [hb] at hbgp; exact ⟨p, rfl, by simpa using hbgp⟩
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmp]
  refine ⟨_, hmain, ?_, ?_, ?_⟩
  · intro c hc; simp [hc]
  · intro y hy hnr
    simp only [hp, hexp, Array.mem_append, Array.mem_filter]
    exact Or.inr ⟨hy, by simp [hnr]⟩
  · intro y hy
    simp only [hp, hexp, ho, hi, hst, hg, Array.mem_append, Array.mem_filter] at hy
    simp at hy
    rcases hy with hy | hy
    · exact Or.inl hy
    · exact Or.inr hy.1

/-- The router's main RIB is built from all its base routes. -/
def Ready (r : Router) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ c ∈ r.base, c ∈ rs

/-- The router selects a route for the destination that it sends to its neighbors. -/
def Good (r : Router) (x : RouterState) : Prop :=
  ∃ b ∈ x.bgpBest, b.network = dst ∧ (b.nonRouting = false → 20 ≤ b.admin) ∧
    ((r.config.exportBgpFromBgpRib = true ∧ (b.bgp.map (·.receivedFrom)) = some .self) ∨
      (Rib.ofRoutes x.main).isActive b = true)

theorem shape_of_live {i : Nat} {r : Router} (h : liveCheckB N i = true) (hr : N.routers[i]? = some r) :
    keyOkB r (U i) = true ∧ selfOkB r (U i) = true ∧ shapeOkB r = true ∧ adminOkB r = true ∧
    (if i == origin then originOkB r (U i)
     else linkOkB N r (parentTab.getD i 0) &&
       decide (depthTab.getD (parentTab.getD i 0) 0 < depthTab.getD i 0)) = true := by
  unfold liveCheckB at h
  rw [hr] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem getElem?_fin (i : Fin N.size) : N.routers[i.val]? = some N.routers[i] := by
  simp

theorem ready_update (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : Open N i x)
    (hY : ∀ k : Fin N.size, Inv k (Y k)) : Ready N.routers[i] (N.system.update i Y x) := by
  obtain ⟨st, hst, hupd, _⟩ := update_inv i Y x hx hY
  rw [hupd]
  obtain ⟨_, _, hs, _⟩ := shape_of_live (live_of i i.isLt) (getElem?_fin i)
  obtain ⟨rs, hm, hb, _⟩ := main_shape hst hs
  exact ⟨rs, hm, hb⟩

/-- A resolvable next hop, from a base route that covers it. -/
theorem resolvable_of_ready {r : Router} {x : RouterState} (hr : Ready r x) (hf : AllFwd x)
    {nh : Ip} (hc : (r.base.any fun c => !c.nonRouting && c.network == Prefix.make nh c.network.len) = true) :
    Bgp.resolvable (Rib.ofRoutes x.main) nh = true := by
  obtain ⟨rs, hm, hb⟩ := hr
  obtain ⟨c, hc, hcc⟩ := Array.any_eq_true'.mp hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcc
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := rs) ⟨c, hb c hc, rfl, hcc.1⟩
  have hyf : y.nonForwarding = false := (AllFwd.tables hf).1 y (by rw [hm]; exact hy)
  rw [hm]
  exact resolvable_mainRib hy hyf c.network.len.isLt (by rw [hyn]; exact hcc.2)

theorem states_eq (Y : Fin N.size → RouterState) {k : Nat} (hk : k < N.size) :
    N.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

theorem bgp_of_shape {r : Router} (h : shapeOkB r = true) : ∃ p, r.bgp = some p := by
  simp only [shapeOkB, Bool.and_eq_true] at h
  cases hb : r.bgp with
  | none => rw [hb] at h; simp at h
  | some p => exact ⟨p, rfl⟩

/-- A route a router may select for the destination is kept for export. -/
theorem keep_of {i : Fin N.size} {st : RouterState} {b : Route} (hinv : Inv i st)
    (hb : b ∈ st.bgpBest) (hbn : b.network = dst)
    (hst : ∃ rs, st.main = mainRib rs ∧ (∀ y ∈ st.bgpBest, y.nonRouting = false → y ∈ rs) ∧
      (∀ y ∈ rs, y ∈ N.routers[i].base ∨ y ∈ st.bgpBest))
    (hkey : keyOkB N.routers[i] (U i) = true) (hself : selfOkB N.routers[i] (U i) = true) :
    (N.routers[i].config.exportBgpFromBgpRib = true ∧ (b.bgp.map (·.receivedFrom)) = some .self) ∨
      (Rib.ofRoutes st.main).isActive b = true := by
  have hblk : blk b.network = true := blk_iff.mpr hbn
  have hbU : b ∈ U i := (Every.ofKeeps hinv.1).2.2.1 b hb hblk
  have hs := Array.all_eq_true'.mp hself b hbU
  simp only [hblk, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, beq_iff_eq] at hs
  rcases hs with hnr | hs
  · right
    obtain ⟨rs, hm, hbest, hsub⟩ := hst
    have hbrs := hbest b hb hnr
    have hmem : b ∈ mainRib rs := by
      refine mem_mainRib_of_sameKey hbrs hnr fun y hy hyn hynr => ?_
      have hyL : y ∈ (N.routers[i].base ++ U i).filter
          (fun y => blk y.network && !y.nonRouting) := by
        refine Array.mem_filter.mpr ⟨?_, by simp [hyn, hblk, hynr]⟩
        rcases hsub y hy with hy | hy
        · exact Array.mem_append_left _ hy
        · exact Array.mem_append_right _
            ((Every.ofKeeps hinv.1).2.2.1 y hy (show blk y.network = true by rw [hyn]; exact hblk))
      have hbL : b ∈ (N.routers[i].base ++ U i).filter
          (fun y => blk y.network && !y.nonRouting) :=
        Array.mem_filter.mpr ⟨Array.mem_append_right _ hbU, by simp [hblk, hnr]⟩
      unfold keyOkB at hkey
      have := Array.all_eq_true'.mp (Array.all_eq_true'.mp hkey y hyL) b hbL
      simpa using this
    rw [hm]
    exact isActive_mainRib hmem
  · exact Or.inl hs

set_option maxHeartbeats 1000000 in
theorem good_update (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : Open N i x)
    (hY : ∀ k : Fin N.size, Inv k (Y k)) (hready : Ready N.routers[i] (Y i))
    (hpar : i.val ≠ origin → ∀ hk : parentTab.getD i 0 < N.size,
      Good N.routers[parentTab.getD i 0] (Y ⟨_, hk⟩)) :
    Good N.routers[i] (N.system.update i Y x) := by
  obtain ⟨st, hst, hupd, hinv⟩ := update_inv i Y x hx hY
  rw [hupd]
  obtain ⟨hkey, hself, hshape, hadm, hrest⟩ := shape_of_live (live_of i i.isLt) (getElem?_fin i)
  obtain ⟨p, hp⟩ := bgp_of_shape hshape
  obtain ⟨_, _, _, _, _, _, hbgpS, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgpS
  have hold : N.states Y N.routers[i].index = Y i := by
    rw [index_eq]; exact states_eq Y i.isLt
  rw [hold] at hc hsel
  -- Routing candidates have distance at least 20.
  have hadmin : ∀ y ∈ cands, y.nonRouting = false → 20 ≤ y.admin := by
    simp only [adminOkB, Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true',
      decide_eq_true_eq] at hadm
    obtain ⟨⟨⟨⟨hka, hann⟩, hagg⟩, hext⟩, hlink⟩ := hadm
    have hagg' : p.aggregates = #[] := by rw [hp] at hagg; simpa using hagg
    exact bgpCandidates_admin hc hka hann hagg' hext hlink
  -- A candidate for the destination.
  have hex : ∃ w ∈ cands, w.network = dst := by
    by_cases ho : i.val = origin
    · rw [ite_eq_left_of_eq_true _ _ (by simp [ho])] at hrest
      unfold originOkB at hrest
      simp only [hp, Bool.and_eq_true, Array.any_eq_true', Array.all_eq_true'] at hrest
      obtain ⟨⟨c, hcb, hcc⟩, hall⟩ := hrest
      simp only [Bool.not_eq_true'] at hcc
      obtain ⟨rs, hm, hb⟩ := hready
      obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := rs) ⟨c, hb c hcb, rfl, hcc.2⟩
      have hym : y ∈ (Y i).main := by rw [hm]; exact hy
      have hyblk : blk y.network = true := by rw [hyn]; exact hcc.1
      have hyU : y ∈ U i := (Every.ofKeeps (hY i).1).1 y hym hyblk
      have hyc := hall y hyU
      simp only [hyblk, nonRouting_of_mainRib hy, Bool.not_true, Bool.false_or, List.any_eq_true]
        at hyc
      obtain ⟨⟨name, mech⟩, hnm, hpol⟩ := hyc
      simp only [] at hpol
      split at hpol
      · rename_i pol hpol'
        split at hpol
        · rename_i z hz
          obtain ⟨w, hw, hwn⟩ := bgpCandidates_originated hc hnm hpol' hym hz
          refine ⟨w, hw, ?_⟩
          rw [hwn, redistribute_network hz]
          exact blk_iff.mp hyblk
        · cases hpol
      · cases hpol
    · have hne : (i.val == origin) = false := by simpa using ho
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hrest
      obtain ⟨hlink, _⟩ := hrest
      unfold linkOkB at hlink
      split at hlink
      · rename_i l kr hfind hkr
        have hk : parentTab.getD i 0 < N.size := (Array.getElem?_eq_some_iff.mp hkr).1
        have hkr' : N.routers[parentTab.getD i 0] = kr := (Array.getElem?_eq_some_iff.mp hkr).2
        have hl : l ∈ N.routers[i].bgpLinks := Array.mem_of_find?_eq_some hfind
        have hls : l.sender = parentTab.getD i 0 := by
          have := Array.find?_some hfind
          simpa using this
        have hkr2 : N.routers[l.sender]? = some kr := by rw [hls]; exact hkr
        obtain ⟨rr, hrr, hrrn, hrra, hkeep⟩ := hpar ho hk
        rw [hkr'] at hkeep
        have hrrblk : blk rr.network = true := blk_iff.mpr hrrn
        have hrrU : rr ∈ U (parentTab.getD i 0) :=
          (Every.ofKeeps (hY ⟨_, hk⟩).1).2.2.1 rr hrr hrrblk
        simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at hlink
        obtain ⟨hadd, hall⟩ := hlink
        have hrc := hall rr hrrU
        have hnotlow : (!rr.nonRouting && decide (rr.admin < 20)) = false := by
          cases hnr : rr.nonRouting
          · have := hrra hnr; simp; omega
          · simp
        simp only [hrrblk, Bool.not_true, Bool.false_or, hnotlow] at hrc
        split at hrc
        · rename_i e he
          split at hrc
          · rename_i z hz
            obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hkr2
            have hxs' := hxs
            rw [states_eq Y (hls ▸ hk : l.sender < N.size)] at hxs'
            have hYk : Y ⟨l.sender, hls ▸ hk⟩ = Y ⟨parentTab.getD i 0, hk⟩ := by
              congr 1; exact Fin.ext hls
            rw [hYk] at hxs'
            obtain ⟨pk, hpk⟩ := bgp_of_shape
              (shape_of_live (live_of _ hk) hkr).2.2.1
            have hexp := exports_mem' hxs' hpk hadd hrr hkeep he
            have hres : resolvedIn (Rib.ofRoutes (Y i).main) z = true := by
              unfold resolvedIn
              split
              · rename_i nh hnh
                rw [hnh] at hrc
                simp only [Bool.or_eq_true]
                exact Or.inr (resolvable_of_ready hready (hY i).2 hrc)
              · rfl
            obtain ⟨w, hw, hwk⟩ := (bgpCandidates_mem hc).2 l hl kr hkr2 xs hxs e hexp z hz hres
            refine ⟨w, hw, ?_⟩
            have : w.network = z.network := congrArg Prod.fst hwk
            rw [this, (importRoute_network hz).1, (exportRoute_network he).1, hrrn]
          · cases hrc
        · cases hrc
      · cases hlink
  obtain ⟨w, hw, hwn⟩ := hex
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hw
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp
      cands).2 := by
    rw [← hsel]
  have hb' : b ∈ st.bgpBest := by rw [hbest]; exact hb
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  obtain ⟨rs, hm, _, hbr, hsub⟩ := main_shape hst hshape
  exact ⟨b, hb', hbn.trans hwn, hadmin b hbc,
    keep_of hinv hb' (hbn.trans hwn) ⟨rs, hm, hbr, hsub⟩ hkey hself⟩

end FatTree.Open.K4.Proof
