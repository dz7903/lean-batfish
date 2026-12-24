import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Live
import experiments.fattree.runs.trial.Lemmas

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning FatTree FatTree.Irregular.K4


theorem index_eq (i : Fin network.size) : network.routers[i].index = i.val := by
  have := checkIndex_ok
  simp only [checkIndex, List.all_eq_true, beq_iff_eq] at this
  exact this i (List.mem_finRange i)

theorem get!_eq (i : Fin network.size) : network.routers[i.val]! = network.routers[i] := by
  simp

theorem states_val (Y : Fin network.size → RouterState) (i : Fin network.size) :
    network.states Y i.val = Y i := by
  simp [Network.states, i.isLt]

/-! ## The invariant -/

def Inv (k : Nat) (x : RouterState) : Prop := KeepsBlock blk (U k) x ∧ AllFwd x

theorem inv_empty (k : Nat) : Inv k {} :=
  ⟨keepsBlock_empty, by simp [AllFwd, RouterState.routes, Every]⟩

theorem inv_states (Y : Fin network.size → RouterState) (hY : ∀ i : Fin network.size, Inv i.val (Y i))
    (k : Nat) : Inv k (network.states Y k) := by
  unfold Network.states
  split
  · rename_i h; exact hY ⟨k, h⟩
  · exact inv_empty k

theorem step_of_update (Y : Fin network.size → RouterState) (i : Fin network.size) :
    ∃ st, network.routers[i].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update i Y #[] = st :=
  update_ok network stepCheck_ok i Y #[] (by simp)

theorem blockCheck (i : Fin network.size) :
    network.blockRouterCheck blk U menu0 network.routers[i] = true := by
  have := checkBlock_ok
  simp only [checkBlock, Array.all_eq_true'] at this
  exact this _ (Array.getElem_mem _)

theorem inv_step (Y : Fin network.size → RouterState) (hY : ∀ i : Fin network.size, Inv i.val (Y i))
    (i : Fin network.size) {st : RouterState}
    (hst : network.routers[i].step network.routers (network.states Y) #[] = .ok st) :
    Inv i.val st := by
  refine ⟨?_, ?_⟩
  · have := step_block (menu := menu0) hst (blockCheck i) (inv_states Y hY _).1 (by simp)
      (fun l _ => (inv_states Y hY _).1) (fun l _ => (inv_states Y hY _).1)
      (fun l _ => (inv_states Y hY _).1)
    rwa [index_eq] at this
  · have hc : fwdRouterB network.routers[i] = true := by
      have := checkFwd_ok
      simp only [checkFwd, Array.all_eq_true'] at this
      exact this _ (Array.getElem_mem _)
    exact step_fwd hst hc (fun k => (inv_states Y hY k).2) (by simp)

theorem inv_update (Y : Fin network.size → RouterState) (hY : ∀ i : Fin network.size, Inv i.val (Y i))
    (i : Fin network.size) : Inv i.val (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := step_of_update Y i
  rw [heq]; exact inv_step Y hY i hst

theorem inv_run (ψ : Schedule network.size) (env : network.system.Env)
    (henv : ∀ t i, Quiet network i (env t i)) :
    ∀ t i, Inv i.val (network.system.run ψ env network.init t i) :=
  System.run_invariant_adm _ (Quiet network) (fun i x => Inv i.val x) _
    (fun i => inv_empty i.val)
    (fun i Y x hx hY => by
      have hx : x = #[] := hx
      subst hx
      exact inv_update Y hY i) ψ env henv


/-! ## What an update gives -/

/-- The main RIB is built from routes that include the router's routing base routes. -/
def Hd (i : Fin network.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ b ∈ network.routers[i].base, b.nonRouting = false → b ∈ rs

/-- The router selects a route for the destination that it sends to its neighbors. -/
def Gd (i : Fin network.size) (x : RouterState) : Prop :=
  ∃ b ∈ x.bgpBest, b.network = dst ∧ b.bgp.isSome ∧
    ((Rib.ofRoutes x.main).isActive b = true ∨
      (network.routers[i].config.exportBgpFromBgpRib = true ∧
        b.bgp.map (·.receivedFrom) = some .self))

theorem hd_update (Y : Fin network.size → RouterState) (i : Fin network.size) :
    Hd i (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := step_of_update Y i
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun b hb _ => ?_⟩
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))

theorem nonRouting_of_mainRib {rs : Array Route} {r : Route} (hr : r ∈ mainRib rs) :
    r.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_dedup hr)).1
  simpa using (Array.mem_filter.mp this).2

theorem resolved_of (i : Fin network.size) (x : RouterState) (hH : Hd i x) (hF : AllFwd x)
    (z : Route) (hz : resolvesB network.routers[i] z = true) :
    resolvedIn (Rib.ofRoutes x.main) z = true := by
  obtain ⟨rs, hmain, hbase⟩ := hH
  unfold resolvedIn
  unfold resolvesB at hz
  split
  · rename_i nh hnh
    rw [hnh] at hz
    simp only [Array.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hz
    obtain ⟨j, hj, hnr, hnet⟩ := hz
    have hb := hbase _ (Array.getElem_mem hj) hnr
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨_, hb, rfl, hnr⟩
    have hfw : y.nonForwarding = false := hF.tables.1 y (by rw [hmain]; exact hy)
    have := resolvable_mainRib hy hfw (ip := nh) (len := (network.routers[i].base[j]).network.len.val)
      (network.routers[i].base[j]).network.len.isLt (by rw [hyn]; exact hnet)
    rw [hmain, this]; simp
  · rfl


theorem bgp_of (i : Fin network.size) :
    ∃ p, network.routers[i].bgp = some p ∧ (Bgp.ribSettings p).multipath = false := by
  have := checkBgp_ok
  simp only [checkBgp, List.all_eq_true] at this
  have h := this i (List.mem_finRange i)
  split at h
  · rename_i p hp; exact ⟨p, hp, by simpa using h⟩
  · cases h

theorem others_of (i : Fin network.size) (hi : i.val ≠ e00) :
    network.routers[i].base.all (outsideB blk ·.network) = true ∧
    ∀ u ∈ U i.val, blk u.network = true → u.nonRouting = false ∧ u.bgp.isSome = true := by
  have := checkOthers_ok
  simp only [checkOthers, List.all_eq_true] at this
  have h := this i (List.mem_finRange i)
  simp only [Bool.or_eq_true, beq_iff_eq, hi, false_or, Bool.and_eq_true, Array.all_eq_true',
    Bool.not_eq_true'] at h
  refine ⟨Array.all_eq_true'.mpr h.1, fun u hu hb => ?_⟩
  have := h.2 u hu
  simpa [hb] using this

theorem mem_U_of_best {k : Nat} {x : RouterState} (h : KeepsBlock blk (U k) x) {b : Route}
    (hb : b ∈ x.bgpBest) (hn : b.network = dst) : b ∈ U k :=
  (Every.ofKeeps h).2.2.1 b hb (by simp [InBlock, blk, hn])

/-- After an update of a router other than `edge0_0`, a route it selects for the destination
is in its main RIB, when it selects one. -/
theorem gd_of_select (Y : Fin network.size → RouterState) (hY : ∀ i : Fin network.size, Inv i.val (Y i))
    (i : Fin network.size) (hi : i.val ≠ e00) {st : RouterState}
    (hst : network.routers[i].step network.routers (network.states Y) #[] = .ok st)
    {b : Route} (hb : b ∈ st.bgpBest) (hbn : b.network = dst) : Gd i st := by
  have hinv := inv_step Y hY i hst
  obtain ⟨p, hp, hmp⟩ := bgp_of i
  obtain ⟨hbase, hU⟩ := others_of i hi
  obtain ⟨others, hothers, hmain⟩ := step_main_block (menu := menu0) hst (blockCheck i) hbase
    (inv_states Y hY _).1 (fun l _ => (inv_states Y hY _).1) (fun l _ => (inv_states Y hY _).1)
  rw [hp] at hmain
  simp only [exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
  have hbU := mem_U_of_best hinv.1 hb hbn
  have hbnr := (hU b hbU (by simp [blk, hbn])).1
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn, hbnr⟩
  have hy' := mem_mainRib hy
  rcases Array.mem_append.mp hy' with hyo | hyb
  · exact absurd (by simp [InBlock, blk, hyn]) (hothers y hyo)
  · have hyb := (Array.mem_filter.mp hyb).1
    have hyU := mem_U_of_best hinv.1 hyb hyn
    refine ⟨y, hyb, hyn, (hU y hyU (by simp [blk, hyn])).2, Or.inl ?_⟩
    rw [hmain]; exact isActive_mainRib hy


theorem gd_link (Y : Fin network.size → RouterState) (hY : ∀ i : Fin network.size, Inv i.val (Y i))
    (i k : Fin network.size) (hi : i.val ≠ e00) (l : BgpLink)
    (hl : l ∈ network.routers[i].bgpLinks) (hlk : l.sender = k.val) (hok : linkOkB i.val l = true)
    (hH : Hd i (Y i)) (hG : Gd k (Y k)) : Gd i (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := step_of_update Y i
  rw [heq]
  obtain ⟨p, hp, _⟩ := bgp_of i
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  have hkget : network.routers[l.sender]? = some network.routers[k] := by
    rw [hlk]; simp
  unfold linkOkB at hok
  rw [hkget] at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at hok
  obtain ⟨⟨hkbgp, hadd⟩, hall⟩ := hok
  obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp hkbgp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hkget
  obtain ⟨b, hb, hbn, hbs, hkeep⟩ := hG
  have hYk : network.states Y l.sender = Y k := by rw [hlk]; exact states_val Y k
  have hbU : b ∈ U l.sender := by rw [hlk]; exact mem_U_of_best (hY k).1 hb hbn
  have hball := hall b hbU
  simp only [blk, hbn, beq_self_eq_true, Bool.not_true, Bool.false_or] at hball
  have hbsome : b.bgp.isNone = false := by cases hbb : b.bgp <;> simp_all
  simp only [hbsome, Bool.false_or] at hball
  split at hball
  · rename_i e he
    split at hball
    · rename_i z hz
      rw [get!_eq] at hz hball
      have hex : e ∈ xs := by
        rw [hYk] at hxs
        exact exports_mem' hxs hpk hadd hb hkeep he
      have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[i].index).main) z = true := by
        rw [index_eq, states_val]
        exact resolved_of i (Y i) hH (hY i).2 z hball
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hkget xs hxs e hex z hz hres
      have hyn : y.network = dst := by
        rw [show y.network = z.network from congrArg Prod.fst hyk, (importRoute_network hz).1,
          (exportRoute_network he).1, hbn]
      obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (network.states Y network.routers[i].index).main)
        (old := (network.states Y network.routers[i].index).bgp) hy
      have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
          (Rib.ofRoutes (network.states Y network.routers[i].index).main)
          (network.states Y network.routers[i].index).bgp cands).2 := congrArg Prod.snd hsel
      rw [← hbest] at hb'
      exact gd_of_select Y hY i hi hst hb' (hb'n.trans hyn)
    · cases hball
  · cases hball


theorem gd_e00 (Y : Fin network.size → RouterState) (hY : ∀ i : Fin network.size, Inv i.val (Y i))
    (i : Fin network.size) (hi : i.val = e00) (hH : Hd i (Y i)) :
    Gd i (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := step_of_update Y i
  rw [heq]
  have hr : network.routers[e00]! = network.routers[i] := by rw [← hi]; exact get!_eq i
  have horig := checkOrig_ok
  have hown := checkOwn_ok
  unfold checkOrig at horig
  unfold checkOwn at hown
  rw [hr] at horig hown
  rw [← hi] at horig hown
  obtain ⟨p, hp, _⟩ := bgp_of i
  dsimp only at horig hown
  rw [hp] at horig hown
  simp only [Bool.and_eq_true, Array.any_eq_true, Array.all_eq_true', Bool.not_eq_true',
    beq_iff_eq, Bool.or_eq_true] at horig
  obtain ⟨⟨j, hj, hjnr, hjn⟩, horigU⟩ := horig
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  have hold : network.states Y network.routers[i].index = Y i := by rw [index_eq, states_val]
  -- `edge0_0` originates the destination.
  obtain ⟨rs, hmain, hbase⟩ := hH
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := rs)
    ⟨_, hbase _ (Array.getElem_mem hj) hjnr, hjn, hjnr⟩
  have hynr := nonRouting_of_mainRib hy
  rw [← hmain] at hy
  have hyU : y ∈ U i.val := (Every.ofKeeps (hY i).1).1 y hy (by simp [InBlock, blk, hyn])
  have := horigU y hyU
  simp only [blk, hyn, beq_self_eq_true, Bool.not_true, Bool.false_or, hynr, Bool.false_eq_true,
    false_or, List.any_eq_true] at this
  obtain ⟨⟨name, mech⟩, hnm, hpz⟩ : ∃ x, x ∈ bgpOrigination network.routers[i].config p ∧
      (match x.fst.bind network.routers[i].config.routingPolicies.find? with
        | some pol => match Bgp.redistribute network.routers[i].config p pol x.snd y with
          | Except.ok (some _) => true
          | _ => false
        | none => false) = true := by
    rcases this with (h | h) | h
    · cases h
    · exact h.elim
    · exact h
  split at hpz
  · rename_i pol hpol
    split at hpz
    · rename_i z hz
      obtain ⟨c, hc, hcn⟩ := cand_of_orig hcands hnm hpol (old := network.states Y network.routers[i].index)
        (by rw [hold]; exact hy) hz
      have hcd : c.network = dst := by rw [hcn, redistribute_network hz, hyn]
      have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
          (Rib.ofRoutes (network.states Y network.routers[i].index).main)
          (network.states Y network.routers[i].index).bgp cands).2 := congrArg Prod.snd hsel
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (network.states Y network.routers[i].index).main)
        (old := (network.states Y network.routers[i].index).bgp) hc
      have hbc := mem_selectBgp (Or.inr hb)
      rw [← hbest] at hb
      rw [hcd] at hbn
      -- Every candidate in the block is one `edge0_0` originated.
      simp only [Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true', Bool.not_eq_true',
        Bool.or_eq_true, List.all_eq_true] at hown
      obtain ⟨⟨⟨⟨hexp, hann⟩, hagg⟩, hownU⟩, hlinks⟩ := hown
      have hself : b.bgp.map (·.receivedFrom) = some .self := by
        rcases bgpCandidates_from' hcands hbc with
          ⟨nm, hnm', pol', hpol', x, hx, hred⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ |
          ⟨a, ha, _⟩ | ⟨ys, hys, hb'⟩
        · rw [hold] at hx
          have hxn : x.network = dst := by rw [← redistribute_network hred, hbn]
          have hxU : x ∈ U i.val := (Every.ofKeeps (hY i).1).1 x hx (by simp [InBlock, blk, hxn])
          have := hownU x hxU
          simp only [blk, hxn, beq_self_eq_true, Bool.not_true, Bool.false_or] at this
          have := (this.resolve_left (by decide)) nm hnm'
          rw [hpol'] at this
          simp only [] at this
          rw [hred] at this
          simpa using this
        · rw [hann] at ha; simp at ha
        · have hl' := hlinks l hl
          rw [hk] at hl'
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl'
          obtain ⟨⟨hadd, hgen⟩, hU⟩ := hl'
          have hgen' : ∀ g ∈ l.session.reverse.localEnd.peer.generatedRoutes,
              outsideB blk g.network = true := by
            intro g hg; simp only [Array.all_eq_true'] at hgen; exact hgen g hg
          have := received_fits hxs (inv_states Y hY l.sender).1 hadd hgen' hU hx himp
            (by simp [InBlock, blk, hbn])
          simp at this
        · simp at ha
        · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys b hb'
          rw [hagg] at ha; simp at ha
      refine ⟨b, hb, hbn, ?_, Or.inr ⟨hexp, hself⟩⟩
      cases hbb : b.bgp <;> simp_all
    · cases hpz
  · cases hpz


/-! ## Liveness -/

section Run

variable (ψ : Schedule network.size) (env : network.system.Env)
  (henv : ∀ t i, Quiet network i (env t i))

include henv in
theorem run_active {t : Nat} {i : Fin network.size} (ha : ψ.active (t + 1) i = true) :
    network.system.run ψ env network.init (t + 1) i =
      network.system.update i (fun k => network.system.run ψ env network.init
        (ψ.dataTime (t + 1) i k) k) #[] := by
  have he : env (t + 1) i = #[] := henv (t + 1) i
  rw [run_succ_active network.system ψ env network.init ha, he]

include henv in
theorem ev_hd (i : Fin network.size) (hlive : ψ.Live i) :
    EvAlways fun t => Hd i (network.system.run ψ env network.init t i) :=
  evAlways_update network.system ψ env network.init i [] hlive (by simp) (fun _ _ => True)
    (by simp) (Hd i) fun t ha _ => by
      rw [run_active ψ env henv ha]; exact hd_update _ i

/-- What router `j` must satisfy for router `i` to update well, reading `k`. -/
def Dep (i k : Fin network.size) (j : Fin network.size) (x : RouterState) : Prop :=
  (j = i → Hd j x) ∧ (j = k → Gd j x)

include henv in
theorem ev_gd_e00 (i : Fin network.size) (hi : i.val = e00) (hlive : ψ.Live i)
    (hself : ψ.Fresh i i) :
    EvAlways fun t => Gd i (network.system.run ψ env network.init t i) := by
  refine evAlways_update network.system ψ env network.init i [i] hlive (by simpa using hself)
    (fun j x => Hd j x) (by simpa using ev_hd ψ env henv i hlive) (Gd i) fun t ha hD => ?_
  rw [run_active ψ env henv ha]
  exact gd_e00 _ (fun j => inv_run ψ env henv _ j) i hi (hD i (by simp))

include henv in
theorem ev_gd_link (i k : Fin network.size) (hi : i.val ≠ e00) (hik : i ≠ k) (l : BgpLink)
    (hl : l ∈ network.routers[i].bgpLinks) (hlk : l.sender = k.val) (hok : linkOkB i.val l = true)
    (hlive : ψ.Live i) (hself : ψ.Fresh i i) (hfk : ψ.Fresh i k)
    (hk : EvAlways fun t => Gd k (network.system.run ψ env network.init t k)) :
    EvAlways fun t => Gd i (network.system.run ψ env network.init t i) := by
  refine evAlways_update network.system ψ env network.init i [i, k] hlive
    (by simp [hself, hfk]) (Dep i k) ?_ (Gd i) fun t ha hD => ?_
  · intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · obtain ⟨T, hT⟩ := ev_hd ψ env henv j hlive
      exact ⟨T, fun t ht => ⟨fun _ => hT t ht, fun h => absurd h hik⟩⟩
    · obtain ⟨T, hT⟩ := hk
      exact ⟨T, fun t ht => ⟨fun h => absurd h.symm hik, fun _ => hT t ht⟩⟩
  · rw [run_active ψ env henv ha]
    exact gd_link _ (fun j => inv_run ψ env henv _ j) i k hi l hl hlk hok
      ((hD i (by simp)).1 rfl) ((hD k (by simp)).2 rfl)

end Run


theorem sender_lt {i : Nat} {l : BgpLink} (hok : linkOkB i l = true) : l.sender < network.size := by
  by_cases h : l.sender < network.size
  · exact h
  · have : network.routers[l.sender]? = none := by simp only [Network.size] at h; simp; omega
    simp [linkOkB, this] at hok

section Run

variable (ψ : Schedule network.size) (env : network.system.Env)
  (henv : ∀ t i, Quiet network i (env t i))

include henv in
theorem ev_closure (fail : Nat × Nat) (hne : fail.1 ≠ fail.2) (hlive : ∀ i, ψ.Live i)
    (hfresh : ∀ u v : Fin network.size, failed fail u.val v.val = false → ψ.Fresh v u) :
    ∀ m, ∀ i : Fin network.size, i.val ∈ reachIter fail m →
      EvAlways fun t => Gd i (network.system.run ψ env network.init t i) := by
  have hself : ∀ i : Fin network.size, ψ.Fresh i i := by
    intro i; apply hfresh
    obtain ⟨a, b⟩ := fail
    simp only [failed, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Prod.mk.injEq]
    simp only at hne
    constructor <;> (intro ⟨h1, h2⟩; exact hne (h1.symm.trans h2))
  intro m
  induction m with
  | zero =>
    intro i hi
    simp [reachIter] at hi
    exact ev_gd_e00 ψ env henv i hi (hlive i) (hself i)
  | succ m ih =>
    intro i hi
    simp only [reachIter, reachStep, List.mem_append, List.mem_filter, List.mem_range,
      Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      bne_iff_ne, ne_eq, List.any_eq_true, Array.any_eq_true, decide_eq_true_eq] at hi
    rcases hi with hi | ⟨_, ⟨hnot, hne12⟩, j, hj, ⟨hS, hok⟩, hnf⟩
    · exact ih i hi
    · have hl : network.routers[i.val]!.bgpLinks[j] ∈ network.routers[i].bgpLinks := by
        rw [← get!_eq]; exact Array.getElem_mem hj
      generalize network.routers[i.val]!.bgpLinks[j] = l at hl hS hok hnf
      let k : Fin network.size := ⟨l.sender, sender_lt hok⟩
      have hik : i ≠ k := by
        intro h; apply hnot; rw [h]; exact hS
      exact ev_gd_link ψ env henv i k hne12 hik l hl rfl hok (hlive i) (hself i)
        (hfresh k i (by simpa using hnf)) (ih k hS)

end Run

end FatTreeTrial
