import experiments.fattree.runs.trial.Checks

/-!
# Facts about one router's update, for the liveness proof
-/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- A router sends, over a session without add-path, the export of each best path it keeps
for export. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s ||
      (Rib.ofRoutes ks.main).isActive r) = true) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp only [hkeep, he, bind, Except.bind, pure, Except.pure, if_true]
      rfl
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- Setting an element keeps a route of each network, when the new route has the network of
the one it replaces. -/
theorem set_keeps_network {acc : Array Route} {i : Nat} {r y : Route} (hi : i < acc.size)
    (hn : acc[i].network = r.network) (hy : y ∈ acc) :
    ∃ y' ∈ acc.set! i r, y'.network = y.network := by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  simp only [Array.set!_eq_setIfInBounds]
  by_cases hij : i = j
  · subst hij
    exact ⟨r, Array.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩, hn.symm⟩
  · refine ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by simpa using hj, ?_⟩, rfl⟩
    exact Array.getElem_setIfInBounds_ne hj hij

theorem foldl_keeps {f : Array Route → Route → Array Route} {x : Route}
    (hf : ∀ acc a N, (N = a.network ∨ ∃ y ∈ acc, y.network = N) → ∃ y ∈ f acc a, y.network = N) :
    ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ih _ (Or.inr (hf acc x _ (Or.inl rfl)))
      · exact ih _ (Or.inl h)
    · exact ih _ (Or.inr (hf acc a _ (Or.inr h)))

/-- `localBest` keeps a route of each network it is given. -/
theorem localBest_nonempty {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_keeps ?_ _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  intro acc a N hN
  dsimp only
  split
  · rcases hN with rfl | ⟨y, hy, rfl⟩
    · exact ⟨a, Array.mem_push_self, rfl⟩
    · exact ⟨y, Array.mem_push_of_mem _ hy, rfl⟩
  · rename_i i hfi
    obtain ⟨hi, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hfi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    split
    · rcases hN with rfl | ⟨y, hy, rfl⟩
      · refine ⟨a, ?_, rfl⟩
        simp only [Array.set!_eq_setIfInBounds]
        exact Array.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩
      · exact set_keeps_network hi hpi.1 hy
    · rcases hN with rfl | ⟨y, hy, rfl⟩
      · exact ⟨acc[i], Array.getElem_mem hi, hpi.1⟩
      · exact ⟨y, hy, rfl⟩

/-- What a router originates by redistribution is among its candidates, up to the source. -/
theorem bgpCandidates_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy}
    (hm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {x : Route} (hx : x ∈ old.main)
    {o : Route} (ho : Bgp.redistribute r.config p pol mech x = .ok (some o)) :
    ∃ y ∈ cands, y.network = o.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hinner : ∃ zs, (Router.collect old.main.toList fun x =>
      (do return (← Bgp.redistribute r.config p pol mech x).toArray : EvalM (Array Route))) = .ok zs ∧
      o ∈ zs := by
    cases hc : (Router.collect old.main.toList fun x =>
      (do return (← Bgp.redistribute r.config p pol mech x).toArray : EvalM (Array Route))) with
    | error e =>
      exfalso
      have := collect_each horig (x := (name, mech)) hm
      obtain ⟨zs, hzs⟩ := this
      simp only [hpol] at hzs
      rw [hc] at hzs
      cases hzs
    | ok zs =>
      refine ⟨zs, rfl, collect_mem hc (Array.mem_toList_iff.mpr hx) (zs := #[o]) ?_ (by simp)⟩
      simp [ho, bind, Except.bind, pure, Except.pure]
  obtain ⟨zs, hzs, hoz⟩ := hinner
  have ho' : o ∈ originated := by
    refine collect_mem horig (x := (name, mech)) hm (zs := zs) ?_ hoz
    simp only [hpol]
    exact hzs
  obtain ⟨y, hy, hyn⟩ := localBest_nonempty (p := p) ho'
  obtain ⟨y', hy', hk⟩ := evictSameSource_source (rs := localBest p originated ++
    (announced ++ received ++ external).filter (fun x => match x.nextHop with
      | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
      | _ => true) ++ aggs) (x := y) (by simp [hy])
  refine ⟨y', hy', ?_⟩
  have : y'.network = y.network := congrArg Prod.fst hk
  rw [this, hyn]

/-- A connected route of distance 0 and metric 0 stays in the main RIB. -/
theorem base_in_main {rs : Array Route} {b : Route} (hb : b ∈ rs) (ha : b.admin = 0)
    (hm : b.metric = 0) (hnr : b.nonRouting = false) : b ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-! ## Predicates on router states -/

section
variable (N : Network) (U : Nat → Array Route) (e0 : Nat)

/-- Router `k` keeps the destination in `U k`. -/
def KB (k : Fin N.size) (st : RouterState) : Prop := KeepsBlock blk (U k.val) st

/-- The main RIB of router `b` is a main RIB built from routes that include its base routes. -/
def BaseIn (b : Fin N.size) (st : RouterState) : Prop :=
  ∃ rs, st.main = mainRib rs ∧ ∀ y ∈ N.routers[b].base, y ∈ rs

/-- Router `a` selects a route for the destination that it keeps for export: for `e0` a
non-routing one, for the others an active one. -/
def Good (a : Fin N.size) (st : RouterState) : Prop :=
  ∃ y ∈ st.bgpBest, y.network = FatTree.dst ∧
    (if a.val = e0 then y.nonRouting = true else (Rib.ofRoutes st.main).isActive y = true)

end

theorem blk_iff {p : Prefix} : blk p = true ↔ p = FatTree.dst := by
  simp [blk]

theorem states_fin {N : Network} (Y : Fin N.size → RouterState) (i : Fin N.size) :
    N.states Y i.val = Y i := by
  simp [Network.states]

theorem states_keeps {N : Network} {U : Nat → Array Route} {Y : Fin N.size → RouterState}
    (hKB : ∀ k, KB N U k (Y k)) (k : Nat) : KeepsBlock blk (U k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hKB ⟨k, ‹_›⟩
  · exact keepsBlock_empty

theorem update_step {N : Network} (hc : N.stepCheck = true) (i : Fin N.size)
    (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[i].step N.routers (N.states Y) #[] = .ok st ∧
      N.system.update i Y #[] = st :=
  update_ok N hc i Y #[] (by simp)

theorem index_of {N : Network} (hidx : indexB N = true) (i : Fin N.size) :
    N.routers[i].index = i.val ∧ ∀ l ∈ N.routers[i].bgpLinks, l.sender ≠ i.val := by
  unfold indexB at hidx
  simp only [List.all_eq_true, List.mem_range] at hidx
  have := hidx i.val i.isLt
  simp only [Fin.getElem?_fin, Array.getElem?_eq_getElem i.isLt] at this
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', bne_iff_ne, ne_eq] at this
  exact ⟨this.1, fun l hl => this.2 l hl⟩

theorem block_of {N : Network} {U : Nat → Array Route} (hblock : blockB N U = true)
    (i : Fin N.size) : N.blockRouterCheck blk U menu N.routers[i] = true := by
  unfold blockB at hblock
  simp only [Array.all_eq_true'] at hblock
  exact hblock _ (Array.getElem_mem _)

/-- Every update keeps the destination in `U`. -/
theorem kb_update {N : Network} {U : Nat → Array Route} (hc : N.stepCheck = true)
    (hidx : indexB N = true) (hblock : blockB N U = true) (i : Fin N.size)
    (Y : Fin N.size → RouterState) (hKB : ∀ k, KB N U k (Y k)) :
    KB N U i (N.system.update i Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_step hc i Y
  rw [hupd]
  have hi := (index_of hidx i).1
  have := step_block hst (block_of hblock i) (by rw [hi]; exact states_keeps hKB _)
    (by simp) (fun l _ => states_keeps hKB _) (fun l _ => states_keeps hKB _)
    (fun l _ => states_keeps hKB _)
  rw [hi] at this
  exact this

/-- After an update, the main RIB is built from the base routes and others. -/
theorem base_update {N : Network} (hc : N.stepCheck = true) (i : Fin N.size)
    (Y : Fin N.size → RouterState) : BaseIn N i (N.system.update i Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_step hc i Y
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun y hy => ?_⟩
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hy))))

/-- A route that resolves through a connected route resolves in a main RIB with the base
routes. -/
theorem resolved_of_base {N : Network} {b : Fin N.size} {st : RouterState} (hB : BaseIn N b st)
    {z : Route} (hz : resolvB N.routers[b] z = true) : resolvedIn (Rib.ofRoutes st.main) z = true := by
  obtain ⟨rs, hmain, hbase⟩ := hB
  unfold resolvedIn
  unfold resolvB at hz
  split
  · rename_i nh hnh
    rw [hnh] at hz
    simp only [Bool.or_eq_true] at hz ⊢
    rcases hz with hz | hz
    · exact Or.inl hz
    · right
      unfold connB at hz
      simp only [List.any_eq_true, Array.any_eq_true', Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_true'] at hz
      obtain ⟨len, _, r0, hr0, ⟨⟨⟨⟨hnet, ha⟩, hm⟩, hnr⟩, hnf⟩⟩ := hz
      rw [hmain]
      exact resolvable_mainRib (base_in_main (hbase r0 hr0) ha hm hnr) hnf len.isLt hnet
  · rfl

/-- **Transfer.** If router `a` selects a route for the destination it keeps for export, and
the link of `b` from `a` passes the check, an update of `b` selects an active route for it. -/
theorem transfer {N : Network} {U : Nat → Array Route} {e0 : Nat} (hc : N.stepCheck = true)
    (hidx : indexB N = true) (hblock : blockB N U = true) {a b : Fin N.size}
    (hlink : linkB N U e0 a b = true) (htarget : targetB N U e0 b = true)
    (Y : Fin N.size → RouterState) (hKB : ∀ k, KB N U k (Y k)) (hA : Good N e0 a (Y a))
    (hB : BaseIn N b (Y b)) : Good N e0 b (N.system.update b Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_step hc b Y
  rw [hupd]
  have hib := (index_of hidx b).1
  have hXb : N.states Y N.routers[b].index = Y b := by rw [hib]; exact states_fin Y b
  -- The link.
  unfold linkB at hlink
  simp only [Fin.getElem?_fin, Array.getElem?_eq_getElem b.isLt,
    Array.getElem?_eq_getElem a.isLt, Bool.and_eq_true, Array.any_eq_true'] at hlink
  obtain ⟨hbgpa, l, hl, hlok⟩ := hlink
  obtain ⟨pa, hpa⟩ := Option.isSome_iff_exists.mp hbgpa
  unfold linkOk at hlok
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Array.all_eq_true',
    Bool.or_eq_true] at hlok
  obtain ⟨⟨⟨hsender, hadd⟩, hgen⟩, hall⟩ := hlok
  -- The target.
  unfold targetB at htarget
  simp only [Fin.getElem?_fin, Array.getElem?_eq_getElem b.isLt, Bool.and_eq_true,
    bne_iff_ne, ne_eq, Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at htarget
  obtain ⟨hbne, ⟨hmp, hbase⟩, hUb⟩ := htarget
  split at hmp
  case h_2 => cases hmp
  rename_i pb hpb
  -- The route `a` selects.
  obtain ⟨y, hy, hyn, hycond⟩ := hA
  have hyblk : blk y.network = true := blk_iff.mpr hyn
  have hyU : y ∈ U a.val := (Every.ofKeeps (hKB a)).2.2.1 y hy hyblk
  have hsend : sendable e0 a.val y = true := by
    unfold sendable
    simp only [hyblk, Bool.true_and, Bool.or_eq_true, bne_iff_ne, ne_eq]
    by_cases ha : a.val = e0
    · simp only [ha, ↓reduceIte] at hycond; exact Or.inr hycond
    · exact Or.inl ha
  rcases hall y hyU with hns | ⟨hok, hkeep⟩
  · rw [hsend] at hns; cases hns
  unfold sendOkB at hok
  split at hok
  case h_2 => cases hok
  rename_i e' hexp
  split at hok
  case h_2 => cases hok
  rename_i z himp
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hzblk, hzres⟩ := hok
  -- The step of `b`.
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hpb hbgpStep
  have hk : N.routers[l.sender]? = some N.routers[a] := by
    rw [hsender]; exact Array.getElem?_eq_getElem a.isLt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  rw [hsender, states_fin] at hxs
  have he' : e' ∈ xs := by
    refine exports_mem' hxs hpa hadd hy ?_ hexp
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    by_cases ha : a.val = e0
    · rcases hkeep with h | h
      · exact absurd ha (by simpa using h)
      · exact Or.inl (Or.inl (Or.inr h))
    · simp only [ha, ↓reduceIte] at hycond
      exact Or.inr hycond
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[b].index).main) z = true := by
    rw [hXb]; exact resolved_of_base hB hzres
  have hxs' : N.routers[a].exports (N.states Y l.sender) l.session.reverse = .ok xs := by
    rw [hsender, states_fin]; exact hxs
  obtain ⟨y', hy', hky⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs' e' he' z himp hres
  obtain ⟨c, hc', hcn⟩ := selectBgp_nonempty (st := Bgp.ribSettings pb)
    (main := Rib.ofRoutes (N.states Y N.routers[b].index).main)
    (old := (N.states Y N.routers[b].index).bgp) hy'
  have hcbest : c ∈ st.bgpBest := by
    have := congrArg Prod.snd hsel
    simp only at this
    rw [this]; exact hc'
  have hcdst : c.network = FatTree.dst := by
    rw [hcn, show y'.network = z.network from congrArg Prod.fst hky]
    exact blk_iff.mp hzblk
  -- `c` is in `U b`, hence routing; the main RIB holds a route for the destination.
  have hKBst : KB N U b st := by
    have := kb_update hc hidx hblock b Y hKB
    rw [hupd] at this; exact this
  have hcU : c ∈ U b.val := (Every.ofKeeps hKBst).2.2.1 c hcbest (blk_iff.mpr hcdst)
  have hcnr : c.nonRouting = false := by
    rcases hUb c hcU with h | h
    · rw [blk_iff.mpr hcdst] at h; cases h
    · exact h
  obtain ⟨others, hoth, hmain⟩ := step_main_block hst (block_of hblock b)
    (by simp only [Fin.getElem_fin]; exact Array.all_eq_true'.mpr hbase)
    (by rw [hXb, hib]; exact hKB b) (fun l _ => states_keeps hKB _) (fun l _ => states_keeps hKB _)
  simp only [Fin.getElem_fin, hpb] at hmain
  unfold exposed at hmain
  simp only [hmp] at hmain
  obtain ⟨y2, hy2, hy2n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    (p := FatTree.dst) ⟨c, by simp [hcbest, hcnr], hcdst, hcnr⟩
  have hy2b : y2 ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib hy2) with h | h
    · exact absurd (show blk y2.network = true from blk_iff.mpr hy2n) (hoth y2 h)
    · exact (Array.mem_filter.mp h).1
  refine ⟨y2, hy2b, hy2n, ?_⟩
  simp only [hbne, ↓reduceIte]
  rw [hmain]
  exact isActive_mainRib hy2

/-- **Origin.** Once its main RIB holds its base routes, an update of `e0` selects a
non-routing route for the destination. -/
theorem origin {N : Network} {U : Nat → Array Route} {e0 : Nat} (hc : N.stepCheck = true)
    (hidx : indexB N = true) (hblock : blockB N U = true) (horig : originB N U e0 = true)
    (he0 : e0 < N.size) (Y : Fin N.size → RouterState) (hKB : ∀ k, KB N U k (Y k))
    (hB : BaseIn N ⟨e0, he0⟩ (Y ⟨e0, he0⟩)) :
    Good N e0 ⟨e0, he0⟩ (N.system.update ⟨e0, he0⟩ Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_step hc ⟨e0, he0⟩ Y
  rw [hupd]
  have hib := (index_of hidx ⟨e0, he0⟩).1
  have hXb : N.states Y N.routers[(⟨e0, he0⟩ : Fin N.size)].index = Y ⟨e0, he0⟩ := by
    rw [hib]; exact states_fin Y _
  unfold originB at horig
  simp only [Array.getElem?_eq_getElem he0] at horig
  split at horig
  case h_2 => cases horig
  rename_i p hp
  simp only [Bool.and_eq_true, Array.any_eq_true', Array.all_eq_true', List.any_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at horig
  obtain ⟨⟨⟨hann, hagg⟩, c0, hc0, ⟨⟨⟨hc0blk, hc0a⟩, hc0m⟩, hc0nr⟩, ⟨name, mech⟩, hm, hred⟩, hlinks⟩ :=
    horig
  split at hred
  case h_2 => cases hred
  rename_i pol hpol
  split at hred
  case h_2 => cases hred
  rename_i o hred'
  -- `c0` is in the main RIB `e0` reads.
  obtain ⟨rs, hmainY, hbaseY⟩ := hB
  have hc0main : c0 ∈ (N.states Y N.routers[(⟨e0, he0⟩ : Fin N.size)].index).main := by
    rw [hXb, hmainY]
    exact base_in_main (hbaseY c0 hc0) hc0a hc0m hc0nr
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  have hp' : N.routers[(⟨e0, he0⟩ : Fin N.size)].bgp = some p := hp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp' hbgpStep
  obtain ⟨y, hy, hyn⟩ := bgpCandidates_originated hcands hm hpol hc0main hred'
  obtain ⟨c, hc', hcn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[(⟨e0, he0⟩ : Fin N.size)].index).main)
    (old := (N.states Y N.routers[(⟨e0, he0⟩ : Fin N.size)].index).bgp) hy
  have hcbest : c ∈ st.bgpBest := by
    have := congrArg Prod.snd hsel
    simp only at this
    rw [this]; exact hc'
  have hcdst : c.network = FatTree.dst := by
    rw [hcn, hyn, redistribute_network hred']
    exact blk_iff.mp hc0blk
  refine ⟨c, hcbest, hcdst, ?_⟩
  simp only [↓reduceIte]
  have hccand : c ∈ cands := mem_selectBgp (Or.inr hc')
  rcases bgpCandidates_from hcands hccand with
    ⟨pol', mech', x, _, hx⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, himp⟩ | ⟨a, ha, _⟩ |
    ⟨ys, hys, hcy⟩
  · exact redistribute_nonRouting hx
  · simp only [Fin.getElem_fin] at ha
    simp [Array.isEmpty_iff.mp hann] at ha
  · have hl' := hlinks l hl
    simp only [hk, Bool.and_eq_true, Bool.not_eq_true'] at hl'
    obtain ⟨⟨hadd, hgen⟩, hU⟩ := hl'
    have hfit := received_fits hxs (states_keeps hKB _) hadd
      (fun g hg => (Array.all_eq_true'.mp hgen) g hg) hU hx himp
    exact absurd (hfit (blk_iff.mpr hcdst)) (by simp)
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys c hcy
    simp [Array.isEmpty_iff.mp hagg] at ha

end FatTree.Sol
