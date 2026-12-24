import experiments.fattree.runs.trial.Local

/-!
# Each router's update passes the destination on, along the spanning tree
-/

namespace FatTree.Irregular.K4.Proof

open LeanBatfish LeanBatfish.Model FatTree Reasoning Policy

/-- What a router that is `Good` offers its children. -/
theorem sel_of_good (p : Fin network.size) (x : RouterState) (hK : Keeps p x) (hg : Good p x) :
    ∃ b ∈ x.bgpBest, b.network = dst ∧ b ∈ U p.val ∧
      selB network.routers[p] (p.val == root) b = true ∧
      ((network.routers[p].config.exportBgpFromBgpRib &&
          (b.bgp.map (·.receivedFrom)) == some .self) = true ∨
        (Rib.ofRoutes x.main).isActive b = true) := by
  obtain ⟨b, hbm, hbn, hbc⟩ := hg
  have hblk : blk b.network = true := by simp [blk, hbn]
  have hbU : b ∈ U p.val := (Every.ofKeeps hK).2.2.1 b hbm hblk
  refine ⟨b, hbm, hbn, hbU, ?_⟩
  by_cases hpr : p.val = root
  · rw [if_pos hpr] at hbc
    obtain rfl : p = ⟨root, root_lt⟩ := Fin.ext hpr
    have h3 := root_facts.2.2.1
    have hx := Array.all_eq_true'.mp h3 b hbU
    have hpb : (b.protocol == .bgp || b.protocol == .ibgp) = true := by
      rcases hbc with h | h <;> simp [h]
    rw [hblk, hpb] at hx
    simp only [Bool.not_true, Bool.false_or] at hx
    have hs : selB network.routers[(⟨root, root_lt⟩ : Fin network.size)] true b = true := hx
    refine ⟨by simpa using hs, Or.inl ?_⟩
    unfold selB at hs
    simp only [if_true, Bool.and_eq_true] at hs
    simp only [Bool.and_eq_true]
    exact hs.2
  · rw [if_neg hpr] at hbc
    have : (p.val == root) = false := by simpa using hpr
    rw [this]
    exact ⟨rfl, Or.inr hbc⟩

/-- **The update of a router other than the root**, when its parent is `Good` and its main RIB
has its connected routes, makes it `Good`. -/
theorem step_good (i : Fin network.size) (hi : i.val ≠ root) (Y : Fin network.size → RouterState)
    (hY : ∀ k, Keeps k (Y k)) (hp : Good ⟨parent i, (nonroot_facts i hi).2.2.1⟩
      (Y ⟨parent i, (nonroot_facts i hi).2.2.1⟩))
    (hb : Base i (Y i)) : Good i (Sys.update i Y #[]) := by
  obtain ⟨hbase, hnr, hplt, _, hedge⟩ := nonroot_facts i hi
  have hkst : Keeps i (Sys.update i Y #[]) := keeps_update i Y hY
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok i Y #[] (by simp)
  rw [hupd] at hkst ⊢
  have hidx := index_eq i
  have hmp := no_multipath i
  cases hbgp : network.routers[i].bgp with
  | none => rw [hbgp] at hmp; cases hmp
  | some bp =>
  rw [hbgp] at hmp
  simp only [Option.map_some, Option.some.injEq] at hmp
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hbgp hbgpStep
  -- what the parent selects
  obtain ⟨b, hbm, hbn, hbU, hsel, hkeep⟩ := sel_of_good ⟨parent i, hplt⟩ _ (hY _) hp
  -- the session from the parent
  unfold edgeCheck at hedge
  rw [Array.getElem?_eq_getElem i.isLt, Array.getElem?_eq_getElem hplt] at hedge
  simp only at hedge
  obtain ⟨l, hl, hl'⟩ := Array.any_eq_true'.mp hedge
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hl'
  obtain ⟨⟨hsender, hadd⟩, hall⟩ := hl'
  have hx := Array.all_eq_true'.mp hall b hbU
  have hblk : blk b.network = true := by simp [blk, hbn]
  rw [hblk] at hx
  have hsel' : selB network.routers[parent ↑i] (parent ↑i == root) b = true := hsel
  rw [hsel'] at hx
  simp only [Bool.not_true, Bool.false_or] at hx
  split at hx
  case h_2 => cases hx
  rename_i e he
  split at hx
  case h_2 => cases hx
  rename_i z hz
  simp only [Bool.and_eq_true, beq_iff_eq] at hx
  obtain ⟨hzres, hznet⟩ := hx
  -- the parent's exports
  have hk : network.routers[l.sender]? = some network.routers[parent ↑i] := by
    rw [hsender]; exact Array.getElem?_eq_getElem hplt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hXs : network.states Y l.sender = Y ⟨parent i, hplt⟩ := by
    rw [hsender]; exact states_eq Y _ hplt
  rw [hXs] at hxs
  have hkp := no_multipath ⟨parent i, hplt⟩
  cases hkbgp : network.routers[parent ↑i].bgp with
  | none =>
    have : network.routers[(⟨parent i, hplt⟩ : Fin network.size)].bgp = none := hkbgp
    rw [this] at hkp; cases hkp
  | some kp =>
  have he' := exports_mem' hxs hkbgp hadd hbm hkeep he
  have hXi : network.states Y network.routers[i].index = Y i := by
    rw [hidx]; exact states_eq Y _ i.isLt
  have hzr : resolvedIn (Rib.ofRoutes (network.states Y network.routers[i].index).main) z = true := by
    rw [hXi]; exact resolvedIn_of hb hzres
  have hXl : network.states Y l.sender = Y ⟨parent i, hplt⟩ := hXs
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs (by rw [hXl]; exact hxs) e he' z hz hzr
  have hyn : y.network = dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hznet]
  -- the router selects a route for the destination
  obtain ⟨b0, hb0, hb0n⟩ := selectBgp_nonempty (st := Bgp.ribSettings bp)
    (main := Rib.ofRoutes (network.states Y network.routers[i].index).main)
    (old := (network.states Y network.routers[i].index).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings bp)
      (Rib.ofRoutes (network.states Y network.routers[i].index).main)
      (network.states Y network.routers[i].index).bgp cands).2 := congrArg Prod.snd hres
  rw [← hbest] at hb0
  rw [hyn] at hb0n
  have hb0blk : blk b0.network = true := by simp [blk, hb0n]
  have hb0U : b0 ∈ U i.val := (Every.ofKeeps hkst).2.2.1 b0 hb0 hb0blk
  have hb0nr : b0.nonRouting = false := by
    have := Array.all_eq_true'.mp hnr b0 hb0U
    rw [hb0blk] at this
    simpa using this
  -- it is active in the main RIB
  have hc : network.blockRouterCheck blk U menu network.routers[i] = true :=
    Array.all_eq_true'.mp blockCheck_ok _ (Array.getElem_mem _)
  obtain ⟨others, hoth, hmain⟩ := step_main_block (U := U) (menu := menu) hst hc hbase
    (keeps_states Y hY _) (fun l _ => keeps_states Y hY _) (fun l _ => keeps_states Y hY _)
  rw [hbgp] at hmain
  have hexp : exposed (Bgp.ribSettings bp) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  dsimp only at hmain
  rw [hexp] at hmain
  obtain ⟨y', hy'm, hy'n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b0, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb0, by simp [hb0nr]⟩), hb0n, hb0nr⟩
  have hy'r := mem_mainRib hy'm
  rcases Array.mem_append.mp hy'r with hy'o | hy'f
  · exact absurd (show InBlock blk y' by simp [InBlock, blk, hy'n]) (hoth y' hy'o)
  · refine ⟨y', (Array.mem_filter.mp hy'f).1, hy'n, ?_⟩
    rw [if_neg hi, hmain]
    exact isActive_mainRib hy'm


/-- **The update of the root**, when its main RIB has its connected routes, makes it `Good`. -/
theorem root_good (Y : Fin network.size → RouterState) (hY : ∀ k, Keeps k (Y k))
    (hb : Base ⟨root, root_lt⟩ (Y ⟨root, root_lt⟩)) :
    Good ⟨root, root_lt⟩ (Sys.update ⟨root, root_lt⟩ Y #[]) := by
  obtain ⟨hann, hagg, _, horig⟩ := root_facts
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok ⟨root, root_lt⟩ Y #[] (by simp)
  rw [hupd]
  have hidx := index_eq ⟨root, root_lt⟩
  have hmp := no_multipath ⟨root, root_lt⟩
  have hroot : network.routers[(⟨root, root_lt⟩ : Fin network.size)] =
      network.routers[root]'root_lt := rfl
  rw [hroot] at hst hidx hmp
  cases hbgp : (network.routers[root]'root_lt).bgp with
  | none => rw [hbgp] at hmp; cases hmp
  | some bp =>
  rw [hbgp] at hagg
  simp only [Option.map_some, Option.some.injEq] at hagg
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hbgp hbgpStep
  have hprot := cands_protocol hcands hann hagg
  -- the connected route and its redistribution
  unfold rootOrigB at horig
  rw [hbgp] at horig
  simp only at horig
  obtain ⟨c, hcm, hc'⟩ := Array.any_eq_true'.mp horig
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc'
  obtain ⟨⟨⟨ha, hm⟩, hnr⟩, hpols⟩ := hc'
  obtain ⟨⟨name, mech⟩, hnm, hpol⟩ := List.any_eq_true.mp hpols
  simp only at hpol
  split at hpol
  case h_2 => cases hpol
  rename_i pol hpolfind
  split at hpol
  case h_2 => cases hpol
  rename_i y hred
  have hyn : y.network = dst := by simpa using hpol
  have hXi : network.states Y (network.routers[root]'root_lt).index = Y ⟨root, root_lt⟩ := by
    rw [hidx]; exact states_eq Y _ root_lt
  have hcmain : c ∈ (network.states Y (network.routers[root]'root_lt).index).main := by
    obtain ⟨_, _, hbc⟩ := hb
    rw [hXi]; exact hbc c hcm ha hm hnr
  -- the redistributed route is among the originated routes
  have hcands' := hcands
  unfold Router.bgpCandidates at hcands'
  obtain ⟨originated, horig', h⟩ := bind_ok hcands'
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hnm' : (name, mech) ∈ (if (network.routers[root]'root_lt).config.exportBgpFromBgpRib then
      [(bp.redistributionPolicy, OriginMechanism.redistribute),
        (bp.independentNetworkPolicy, OriginMechanism.network)]
      else [(bp.redistributionPolicy, OriginMechanism.redistribute)]) := by
    simpa [bgpOrigination] using hnm
  obtain ⟨zs, hzs⟩ := collect_each horig' hnm'
  have hzs0 := hzs
  simp only [hpolfind] at hzs
  have hyzs : y ∈ zs := collect_mem hzs (x := c) (Array.mem_toList_iff.mpr hcmain) (zs := #[y])
    (by simp [hred, bind, Except.bind, pure, Except.pure]) (by simp)
  have hyo : y ∈ originated := collect_mem horig' hnm' hzs0 hyzs
  obtain ⟨o, ho, hon⟩ := localBest_network (p := bp) hyo
  obtain ⟨c', hc'm, hc'k⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ ho))
  have hc'n : c'.network = dst := by
    have := congrArg Prod.fst hc'k
    simp only [sourceKey] at this
    rw [this, hon, hyn]
  obtain ⟨b0, hb0, hb0n⟩ := selectBgp_nonempty (st := Bgp.ribSettings bp)
    (main := Rib.ofRoutes (network.states Y (network.routers[root]'root_lt).index).main)
    (old := (network.states Y (network.routers[root]'root_lt).index).bgp) hc'm
  have hbest := congrArg Prod.snd hres
  simp only at hbest
  have hb0c := mem_selectBgp (Or.inr hb0)
  rw [← hbest] at hb0
  refine ⟨b0, hb0, hb0n.trans hc'n, ?_⟩
  rw [if_pos rfl]
  exact hprot b0 hb0c

end FatTree.Irregular.K4.Proof
