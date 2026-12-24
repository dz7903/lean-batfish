import experiments.fattree.runs.trial.Steps

namespace FatTree.Open.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

/-! ## `localBest` keeps a route of each network -/

theorem tri_keep {acc res : Array Route} {r : Route} {n : Prefix}
    (htri : res = acc.push r ∨ (∃ y ∈ acc, y.network = r.network) ∧ res = acc ∨
      ∃ i, ∃ hi : i < acc.size, acc[i].network = r.network ∧ res = acc.setIfInBounds i r)
    (h : (∃ y ∈ acc, y.network = n) ∨ r.network = n) : ∃ y ∈ res, y.network = n := by
  rcases htri with rfl | ⟨⟨z, hz, hzn⟩, rfl⟩ | ⟨i, hi, hin, rfl⟩
  · rcases h with ⟨y, hy, hyn⟩ | h
    · exact ⟨y, Array.mem_push_of_mem _ hy, hyn⟩
    · exact ⟨r, by simp, h⟩
  · rcases h with ⟨y, hy, hyn⟩ | h
    · exact ⟨y, hy, hyn⟩
    · exact ⟨z, hz, hzn.trans h⟩
  · rcases h with ⟨y, hy, hyn⟩ | h
    · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
      by_cases hij : i = j
      · subst hij
        exact ⟨r, Array.mem_setIfInBounds hi, hin.symm.trans hyn⟩
      · refine ⟨acc[j], ?_, hyn⟩
        rw [← Array.getElem_setIfInBounds_ne hj hij]
        exact Array.getElem_mem _
    · exact ⟨r, Array.mem_setIfInBounds hi, h⟩

theorem localBest_nonempty {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), ((∃ y ∈ acc, y.network = x.network) ∨ ∃ z ∈ l, z.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this _ _ (Or.inr ⟨x, hx, rfl⟩)
  intro l
  induction l with
  | nil =>
    intro acc h
    rcases h with h | ⟨z, hz, _⟩
    · exact h
    · cases hz
  | cons a l ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    by_cases hl : ∃ z ∈ l, z.network = x.network
    · exact Or.inr hl
    · left
      have h' : (∃ y ∈ acc, y.network = x.network) ∨ a.network = x.network := by
        rcases h with h | ⟨z, hz, hzn⟩
        · exact Or.inl h
        · rcases List.mem_cons.mp hz with rfl | hz
          · exact Or.inr hzn
          · exact absurd ⟨z, hz, hzn⟩ hl
      refine tri_keep ?_ h'
      try dsimp only
      split
      · exact Or.inl rfl
      · rename_i i hi
        obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        have hget : acc[i]! = acc[i] := by simp [hlt]
        split
        · exact Or.inr (Or.inr ⟨i, hlt, hpi.1, rfl⟩)
        · exact Or.inr (Or.inl ⟨⟨acc[i], Array.getElem_mem _, hpi.1⟩, rfl⟩)

/-! ## Updates -/

section
variable {N : Network} (U : Nat → Array Route)

def normalB (N : Network) (U : Nat → Array Route) (i : Nat) : Bool :=
  match N.routers[i]? with
  | none => false
  | some r =>
    (match r.bgp with
      | some p => !(Bgp.ribSettings p).multipath
      | none => false) &&
    r.base.all (outsideB blk ·.network) &&
    (U i).all (fun u => u.network != FatTree.dst || (!u.nonRouting && u.admin != 0))

theorem boot_update (hstep : N.stepCheck = true) (i : Fin N.size) (Y : N.system.States)
    (x : Input) (hx : FatTree.Open N i x) : Boot N.routers[i] (N.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N hstep i Y x (open_nh hx)
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  exact ⟨_, hmain, fun c hc => Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hc))))⟩

theorem has_normal (hstep : N.stepCheck = true)
    (hblock : N.routers.all (fun r => N.blockRouterCheck blk U (fun _ _ => #[]) r) = true)
    (hidx : idxOk N = true) (hwan : N.routers.all wanB = true)
    (i : Fin N.size) (hnorm : normalB N U i = true) (Y : N.system.States) (x : Input)
    (hx : FatTree.Open N i x) (hY : ∀ k, Inv U k (Y k)) (hboot : Boot N.routers[i] (Y i))
    (k : Fin N.size) (hl : linkB N U k i = true) (hhas : Has (Y k)) :
    Has (N.system.update i Y x) := by
  have hinv := update_inv U hstep hblock hidx hwan i Y x hx hY
  obtain ⟨st, hst, heq⟩ := update_ok N hstep i Y x (open_nh hx)
  rw [heq] at hinv ⊢
  unfold normalB at hnorm
  rw [Array.getElem?_eq_getElem i.isLt] at hnorm
  simp only [Bool.and_eq_true] at hnorm
  obtain ⟨⟨hmp, hbase⟩, hnr⟩ := hnorm
  split at hmp
  case h_2 => cases hmp
  rename_i p hp
  have hcB : N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[i] = true := by
    simp only [Array.all_eq_true'] at hblock
    exact hblock _ (Array.getElem_mem _)
  have hi := index_eq hidx i
  have hold : KeepsBlock blk (U N.routers[i].index) (N.states Y N.routers[i].index) := by
    rw [hi]; exact states_keeps U hY i.val
  obtain ⟨others, hoth, hm2⟩ := step_main_block hst hcB hbase hold
    (fun l _ => states_keeps U hY l.sender) (fun l _ => states_keeps U hY l.sender)
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  have hs : N.states Y i.val = Y i := states_eq (Y := Y) i.isLt
  rw [hi, hs] at hbgp
  obtain ⟨cands, hc, heqc⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨c, hcm, hcd⟩ := cand_of_link U hl k.isLt i.isLt hp hc hboot (hY k).1 hhas
  obtain ⟨b, hb, hbd⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hcm
  rw [← heqc] at hb
  rw [hcd] at hbd
  have hbU := mem_U_of_keeps hinv.1 hb hbd
  have hbnr : b.nonRouting = false := by
    simp only [Array.all_eq_true'] at hnr
    have := hnr b hbU
    simp [hbd] at this; exact this.1
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp at hmp; simp [hmp]
  have hp' : N.routers[i].bgp = some p := hp
  rw [hp'] at hm2
  simp only [hexp] at hm2
  obtain ⟨y, hy, hyd⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbd, hbnr⟩
  have hyrs := mem_mainRib hy
  rcases Array.mem_append.mp hyrs with hyo | hyb
  · exact absurd (by simp [blk, hyd] : blk y.network = true) (hoth y hyo)
  · have hyU := mem_U_of_keeps hinv.1 (Array.mem_filter.mp hyb).1 hyd
    have hya : y.admin ≠ 0 := by
      simp only [Array.all_eq_true'] at hnr
      have := hnr y hyU
      simp [hyd] at this
      exact this.2
    refine ⟨y, (Array.mem_filter.mp hyb).1, hyd, hya, Or.inl ?_⟩
    rw [hm2]; exact isActive_mainRib hy

def originB (N : Network) (U : Nat → Array Route) (o : Nat) : Bool :=
  match N.routers[o]? with
  | none => false
  | some r => match r.bgp with
    | none => false
    | some p =>
      (r.config.keepsAdmin && r.announcements.isEmpty && p.aggregates.isEmpty &&
        r.externalPeers.all (fun e => decide (1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2))) &&
        r.bgpLinks.all (fun l => decide (1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)))) &&
      r.base.any (fun c => c.network == FatTree.dst && Minimal c &&
        (bgpOrigination r.config p).any fun (name, mech) =>
          match name.bind r.config.routingPolicies.find? with
          | some pol => match Bgp.redistribute r.config p pol mech c with
            | .ok (some r0) => r0.network == FatTree.dst
            | _ => false
          | none => false) &&
      (U o).all (fun u => u.network != FatTree.dst ||
        (u.bgp.map (·.receivedFrom) == some .self && u.admin != 0) || (!u.nonRouting && u.admin == 0))

theorem has_origin (hstep : N.stepCheck = true)
    (hblock : N.routers.all (fun r => N.blockRouterCheck blk U (fun _ _ => #[]) r) = true)
    (hidx : idxOk N = true) (hwan : N.routers.all wanB = true)
    (o : Fin N.size) (horig : originB N U o = true) (Y : N.system.States) (x : Input)
    (hx : FatTree.Open N o x) (hY : ∀ k, Inv U k (Y k)) (hboot : Boot N.routers[o] (Y o)) :
    Has (N.system.update o Y x) := by
  have hinv := update_inv U hstep hblock hidx hwan o Y x hx hY
  obtain ⟨st, hst, heq⟩ := update_ok N hstep o Y x (open_nh hx)
  rw [heq] at hinv ⊢
  unfold originB at horig
  rw [Array.getElem?_eq_getElem o.isLt] at horig
  simp only at horig
  split at horig
  case h_1 => cases horig
  rename_i p hp
  have hp' : N.routers[o].bgp = some p := hp
  simp only [Bool.and_eq_true] at horig
  obtain ⟨⟨hpre, hany⟩, hall⟩ := horig
  simp only [Bool.and_eq_true, Array.all_eq_true', decide_eq_true_eq, Array.isEmpty_iff] at hpre
  obtain ⟨⟨⟨⟨hka, hann⟩, hagg⟩, hext⟩, hlk⟩ := hpre
  obtain ⟨j, hj, hc0⟩ := Array.any_eq_true.mp hany
  simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hc0
  obtain ⟨⟨hc0d, hc0m⟩, ⟨name, mech⟩, hnm, hred⟩ := hc0
  generalize hc0e : N.routers[o.val].base[j] = c0 at hc0d hc0m hred
  have hc0b : c0 ∈ N.routers[o].base := by rw [← hc0e]; exact Array.getElem_mem _
  split at hred
  case h_2 => cases hred
  rename_i pol hpol
  split at hred
  case h_2 => cases hred
  rename_i r0 hr0
  have hpol' : name.bind N.routers[o].config.routingPolicies.find? = some pol := hpol
  have hr0' : Bgp.redistribute N.routers[o].config p pol mech c0 = .ok (some r0) := hr0
  simp only [beq_iff_eq] at hred
  have hi := index_eq hidx o
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, hmain⟩ := step_parts hst
  have hs : N.states Y o.val = Y o := states_eq (Y := Y) o.isLt
  rw [hi, hs] at hbgp
  obtain ⟨cands, hc, heqc⟩ := Router.bgpStep_cands hp' hbgp
  have hcand : ∃ c ∈ cands, c.network = FatTree.dst := by
    have hc0old : c0 ∈ (Y o).main := by
      obtain ⟨rs, hm, hrs⟩ := hboot
      rw [hm]; exact mem_mainRib_min (hrs c0 hc0b) hc0m
    unfold Router.bgpCandidates at hc
    obtain ⟨originated, horigd, hc⟩ := bind_ok hc
    obtain ⟨announced, _, hc⟩ := bind_ok hc
    obtain ⟨received, _, hc⟩ := bind_ok hc
    obtain ⟨external, _, hc⟩ := bind_ok hc
    obtain ⟨aggs, _, hc⟩ := bind_ok hc
    simp only [pure, Except.pure, Except.ok.injEq] at hc
    subst hc
    have hnm' : (name, mech) ∈ (if N.routers[o].config.exportBgpFromBgpRib = true then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
      simpa [bgpOrigination] using hnm
    obtain ⟨zs, hzs⟩ := collect_each horigd hnm'
    have hr0o : r0 ∈ originated := by
      refine collect_mem horigd hnm' hzs ?_
      simp only [hpol'] at hzs
      exact collect_mem hzs (x := c0) (zs := #[r0]) (Array.mem_toList_iff.mpr hc0old)
        (by simp at hr0; simp [hr0, hr0', bind, Except.bind, pure, Except.pure]) (by simp)
    obtain ⟨y, hy, hyn⟩ := localBest_nonempty (p := p) hr0o
    obtain ⟨c, hc, hck⟩ := evictSameSource_source
      (rs := localBest p originated ++ (announced ++ received ++ external).filter (fun x =>
        match x.nextHop with
        | .ip nh => x.protocol == .aggregate || Bgp.resolvable (Rib.ofRoutes (Y o).main) nh
        | _ => true) ++ aggs)
      (Array.mem_append_left _ (Array.mem_append_left _ hy))
    refine ⟨c, hc, ?_⟩
    have : c.network = y.network := congrArg Prod.fst hck
    rw [this, hyn, hred]
  obtain ⟨c, hcm, hcd⟩ := hcand
  obtain ⟨b, hb, hbd⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y o).main) (old := (Y o).bgp) hcm
  rw [← heqc] at hb
  rw [hcd] at hbd
  have hbU := mem_U_of_keeps hinv.1 hb hbd
  simp only [Array.all_eq_true'] at hall
  have hb' := hall b hbU
  simp only [hbd, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
    Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hb'
  rcases hb' with ⟨hself, hba⟩ | ⟨hbnr, hba⟩
  · exact ⟨b, hb, hbd, hba, Or.inr hself⟩
  · exfalso
    have hbc : b ∈ cands := mem_selectBgp (Or.inr (by rw [heqc] at hb; exact hb))
    have := bgpCandidates_admin hc hka hann hagg (m := 1) (by
        intro e he; have := hext e he; simpa using this)
      (by intro l hl; have := hlk l hl; simpa using this) b hbc hbnr
    omega

end

end FatTree.Open.K12.Sol
