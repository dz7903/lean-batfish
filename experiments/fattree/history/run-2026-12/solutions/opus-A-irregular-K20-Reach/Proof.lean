import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Live
import experiments.fattree.spec.Properties.Reach

/-!
# Every router eventually selects a route for the destination

For any network that passes `checksWith N A`.
-/

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

/-! ## Helpers -/

theorem blk_iff {p : Prefix} : blk p = true ↔ p = dst := by
  simp [blk]

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  intro y hy
  simp [RouterState.routes] at hy

theorem mainRib_routing {rs : Array Route} {y : Route} (h : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_bestBy h)).2
  simpa using this

/-- A router sends the export of each best path it keeps (`exports_mem` with the general
condition on the routes it advertises). -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hact : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self))
    {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hkeep : (s.advertiseInactive ||
      (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      Bgp.isReflectable r p.clientToClientReflection s || (Rib.ofRoutes ks.main).isActive r)
      = true := by
    rcases hact with h | ⟨h1, h2⟩
    · simp [h]
    · simp [h1, h2]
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
    · simp only [hkeep, ite_true]
      simp [he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-! ## The checks -/

variable {N : Network} {A : Array (Array Route)}

/-- The routes for the destination each router may hold. -/
def Uf (A : Array (Array Route)) (i : Nat) : Array Route := A.getD i #[]

def dep (N : Network) (A : Array (Array Route)) (i : Nat) : Nat := (depths N A).getD i 1000

theorem checks_parts (hc : checksWith N A = true) :
    N.stepCheck = true ∧ (∀ i : Fin N.size, N.routers[i].index = i.val) ∧
    ∀ i : Fin N.size, routerB N A (depths N A) N.routers[i] = true := by
  simp only [checksWith, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Array.all_eq_true', beq_iff_eq] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  refine ⟨h1, fun i => ?_, fun i => h3 _ (Array.getElem_mem _)⟩
  have := h2 i.val i.isLt
  simpa [Array.getD, i.isLt] using this

theorem router_parts (h : routerB N A (depths N A) r = true) :
    N.blockRouterCheck blk (Uf A) menu0 r = true ∧ fwdRouterB r = true ∧
    r.externalPeers.isEmpty = true ∧
    (dep N A r.index = 0 → rootB A r = true) ∧
    (dep N A r.index ≠ 0 → otherB N A (depths N A) r = true) := by
  simp only [routerB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, fun hd => ?_, fun hd => ?_⟩
  · have hz : ((depths N A).getD r.index 1000 == 0) = true := by simpa [dep] using hd
    rw [hz, if_pos rfl] at h4; exact h4
  · have hz : ((depths N A).getD r.index 1000 == 0) = false := by simpa [dep] using hd
    rw [hz] at h4; exact h4

/-! ## The invariant -/

/-- What every router keeps at all times. -/
def Inv (A : Array (Array Route)) (i : Nat) (x : RouterState) : Prop :=
  KeepsBlock blk (Uf A i) x ∧ AllFwd x

theorem inv_states (Y : Fin N.size → RouterState) (hY : ∀ k : Fin N.size, Inv A k.val (Y k)) :
    ∀ k, Inv A k (N.states Y k) := by
  intro k
  unfold Network.states
  split
  · exact hY _
  · exact ⟨keepsBlock_empty, allFwd_empty⟩

theorem states_fin (Y : Fin N.size → RouterState) (k : Fin N.size) : N.states Y k.val = Y k := by
  simp [Network.states, k.isLt]

/-- An update keeps the invariant. -/
theorem inv_step (hc : checksWith N A = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ k : Fin N.size, Inv A k.val (Y k)) {st : RouterState}
    (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st) : Inv A i.val st := by
  obtain ⟨_, hidx, hr⟩ := checks_parts hc
  obtain ⟨hblock, hfwd, _⟩ := router_parts (hr i)
  have hS := inv_states Y hY
  have hb := step_block hst hblock (by rw [hidx i]; exact (hS _).1) (by simp)
    (fun l _ => (hS _).1) (fun l _ => (hS _).1) (fun l _ => (hS _).1)
  rw [hidx i] at hb
  exact ⟨hb, step_fwd hst hfwd (fun k => (hS k).2) (by simp)⟩

theorem update_eq (hc : checksWith N A = true) (i : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[i].step N.routers (N.states Y) #[] = .ok st ∧
      N.system.update i Y #[] = st :=
  update_ok N (checks_parts hc).1 i Y #[] (by simp)

theorem inv_run (hc : checksWith N A = true) (ψ : Schedule N.size) (env : N.system.Env)
    (henv : ∀ t i, Quiet N i (env t i)) :
    ∀ t (i : Fin N.size), Inv A i.val (N.system.run ψ env N.init t i) := by
  apply System.run_invariant_adm N.system (Quiet N) (fun i x => Inv A i.val x) N.init
  · intro i; exact ⟨keepsBlock_empty, allFwd_empty⟩
  · intro i Y x hx hY
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, hst, heq⟩ := update_eq hc i Y
    rw [heq]
    exact inv_step hc i Y hY hst
  · exact henv

/-! ## The main RIB after an update -/

/-- The main RIB is built from the router's connected routes, among others. -/
def Post (N : Network) (i : Fin N.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ b ∈ N.routers[i].base, b ∈ rs

theorem post_step {i : Fin N.size} {X : Nat → RouterState} {input : Input} {st : RouterState}
    (h : N.routers[i].step N.routers X input = .ok st) : Post N i st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  refine ⟨_, hmain, fun b hb => ?_⟩
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))

theorem resolved_of (i : Fin N.size) {x : RouterState} (hpost : Post N i x) (hfwd : AllFwd x)
    {w : Route} (hw : resolvesB N.routers[i] w = true) :
    resolvedIn (Rib.ofRoutes x.main) w = true := by
  unfold resolvedIn
  unfold resolvesB at hw
  cases hnh : w.nextHop with
  | ip nh =>
    simp only [hnh] at hw ⊢
    simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hw
    obtain ⟨b, hb, hnr, hnet⟩ := hw
    obtain ⟨rs, hmain, hbase⟩ := hpost
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := rs) ⟨b, hbase b hb, rfl, hnr⟩
    have hyf : y.nonForwarding = false := hfwd.tables.1 y (by rw [hmain]; exact hy)
    rw [hmain, resolvable_mainRib hy hyf b.network.len.isLt (by rw [hyn]; exact hnet)]
    simp
  | _ => simp

/-! ## `localBest` keeps a route of each network -/

theorem foldl_net (f : Array Route → Route → Array Route)
    (hf : ∀ acc a, (∃ y ∈ f acc a, y.network = a.network) ∧
      ∀ z ∈ acc, ∃ y ∈ f acc a, y.network = z.network) (x : Route) :
    ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl f acc, y.network = x.network := by
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hf acc x).1
      · exact Or.inl h
    · obtain ⟨y', hy', hy'n⟩ := (hf acc a).2 y hy
      exact Or.inr ⟨y', hy', hy'n.trans hyx⟩

theorem localBest_net {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_net _ (fun acc a => ?_) x _ _ (Or.inl (Array.mem_toList_iff.mpr hx))
  dsimp only
  split
  · exact ⟨⟨a, Array.mem_push_self, rfl⟩, fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    split
    · refine ⟨⟨a, ?_, rfl⟩, fun z hz => ?_⟩
      · simp only [Array.set!_eq_setIfInBounds]
        exact Array.mem_setIfInBounds hlt
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
        by_cases hij : i = j
        · subst hij
          refine ⟨a, ?_, hpi.1.symm⟩
          simp only [Array.set!_eq_setIfInBounds]
          exact Array.mem_setIfInBounds hlt
        · refine ⟨acc[j], ?_, rfl⟩
          simp only [Array.set!_eq_setIfInBounds]
          rw [Array.mem_iff_getElem]
          exact ⟨j, by simpa using hj, by rw [Array.getElem_setIfInBounds hj, if_neg hij]⟩
    · exact ⟨⟨acc[i], Array.getElem_mem _, hpi.1⟩, fun z hz => ⟨z, hz, rfl⟩⟩

/-! ## Selecting a route for the destination -/

/-- A router selects a route for the destination, which it may send on. -/
def Live (N : Network) (A : Array (Array Route)) (i : Fin N.size) (x : RouterState) : Prop :=
  Post N i x ∧ ∃ y ∈ x.bgpBest, y.network = dst ∧
    ((Rib.ofRoutes x.main).isActive y = true ∨
      (N.routers[i].config.exportBgpFromBgpRib = true ∧ y.bgp.map (·.receivedFrom) = some .self)) ∧
    ¬ (y.nonRouting = false ∧ y.admin = 0) ∧ Inv A i.val x

theorem fits_best {k : Nat} {x : RouterState} (h : Inv A k x) {y : Route} (hy : y ∈ x.bgpBest)
    (hd : y.network = dst) : y ∈ Uf A k :=
  (Every.ofKeeps h.1).2.2.1 y hy (blk_iff.mpr hd)

theorem fits_main {k : Nat} {x : RouterState} (h : Inv A k x) {y : Route} (hy : y ∈ x.main)
    (hd : y.network = dst) : y ∈ Uf A k :=
  (Every.ofKeeps h.1).1 y hy (blk_iff.mpr hd)

theorem getElem?_fin {i : Nat} (hi : i < N.size) {k : Router} (hk : N.routers[i]? = some k) :
    k = N.routers[i] := by
  rw [Array.getElem?_eq_getElem hi] at hk
  exact (Option.some.inj hk).symm

/-- **A child selects** when its parent does. -/
theorem child_selects (hc : checksWith N A = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ k : Fin N.size, Inv A k.val (Y k)) {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks)
    (hj : l.sender < N.size) (hg : goodLink N A N.routers[i] l = true)
    (hlive : Live N A ⟨l.sender, hj⟩ (Y ⟨l.sender, hj⟩)) (hpost : Post N i (Y i))
    {p : BgpProcess} (hp : N.routers[i].bgp = some p) {st : RouterState}
    (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st) :
    ∃ z ∈ st.bgpBest, z.network = dst := by
  obtain ⟨_, hidx, _⟩ := checks_parts hc
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  unfold goodLink at hg
  split at hg
  · rename_i k hk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at hg
    obtain ⟨⟨hkb, hap⟩, hall⟩ := hg
    have hkeq := getElem?_fin hj hk
    obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
    obtain ⟨_, y, hy, hyn, hkeep, hnz, hinvj⟩ := hlive
    have hyU := fits_best hinvj hy hyn
    have hu := hall y hyU
    rw [show blk y.network = true from blk_iff.mpr hyn] at hu
    have hnz' : (!y.nonRouting && y.admin == 0) = false := by
      cases h : y.nonRouting <;> simp_all
    simp only [Bool.not_true, Bool.false_or, hnz'] at hu
    split at hu
    · rename_i v hv
      split at hu
      · rename_i w hw
        simp only [Bool.and_eq_true] at hu
        obtain ⟨hwb, hwr⟩ := hu
        obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp hkb
        have hys : y ∈ (N.states Y l.sender).bgpBest := by
          rw [states_fin Y ⟨l.sender, hj⟩]; exact hy
        have hkeep' : (Rib.ofRoutes (N.states Y l.sender).main).isActive y = true ∨
            (k.config.exportBgpFromBgpRib = true ∧ y.bgp.map (·.receivedFrom) = some .self) := by
          rw [states_fin Y ⟨l.sender, hj⟩, hkeq]; exact hkeep
        have hvx := exports_mem' hxs hpk hap hys hkeep' hv
        have hpost' : Post N i (N.states Y N.routers[i].index) := by
          rw [hidx i, states_fin]; exact hpost
        have hfwd' : AllFwd (N.states Y N.routers[i].index) := by
          rw [hidx i, states_fin]; exact (hY i).2
        have hres := resolved_of i hpost' hfwd' hwr
        obtain ⟨c, hcm, hck⟩ := (bgpCandidates_mem hcands).2 l hl k hk xs hxs v hvx w hw hres
        obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
          (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
          (old := (N.states Y N.routers[i].index).bgp) hcm
        refine ⟨b, ?_, ?_⟩
        · have : st.bgpBest = (selectBgp (Bgp.ribSettings p)
              (Rib.ofRoutes (N.states Y N.routers[i].index).main)
              (N.states Y N.routers[i].index).bgp cands).2 := by rw [← hsel]
          rw [this]; exact hb
        · have hcw : c.network = w.network := congrArg Prod.fst hck
          rw [hbn, hcw]; exact blk_iff.mp hwb
      · simp at hu
    · simp at hu
  · simp at hg

/-- **The root selects** its own route. -/
theorem root_live (hc : checksWith N A = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ k : Fin N.size, Inv A k.val (Y k)) (hroot : rootB A N.routers[i] = true)
    (hpost : Post N i (Y i)) {st : RouterState}
    (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st) : Live N A i st := by
  obtain ⟨_, hidx, _⟩ := checks_parts hc
  unfold rootB at hroot
  split at hroot
  · cases hroot
  rename_i p hp
  simp only [Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true', Array.isEmpty_iff,
    Bool.not_eq_true', decide_eq_true_eq] at hroot
  obtain ⟨⟨⟨⟨⟨⟨⟨hexp, hka⟩, hann⟩, hagg⟩, hext⟩, hadm⟩, hbase⟩, hU⟩ := hroot
  rw [hidx i] at hU
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hcands0 := hcands
  have hold : N.states Y N.routers[i].index = Y i := by rw [hidx i, states_fin]
  -- The connected route for the destination is in the main RIB, and redistributed.
  obtain ⟨rs, hmain, hbase'⟩ := hpost
  obtain ⟨b0, hb0, hb0b, hb0nr⟩ := hbase
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := rs) ⟨b0, hbase' b0 hb0, rfl, hb0nr⟩
  have hyd : y.network = dst := hyn.trans (blk_iff.mp hb0b)
  have hymain : y ∈ (Y i).main := by rw [hmain]; exact hy
  have hynr := mainRib_routing hy
  have hu := hU y (fits_main (hY i) hymain hyd)
  rw [show blk y.network = true from blk_iff.mpr hyd, hynr] at hu
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.false_or, Bool.not_false,
    List.any_eq_true] at hu
  obtain ⟨_, ⟨name, mech⟩, hmem, hm⟩ := hu
  split at hm
  · rename_i pol hpol
    split at hm
    · rename_i w hw
      unfold Router.bgpCandidates at hcands
      obtain ⟨originated, horig, h⟩ := bind_ok hcands
      obtain ⟨announced, _, h⟩ := bind_ok h
      obtain ⟨received, _, h⟩ := bind_ok h
      obtain ⟨external, _, h⟩ := bind_ok h
      obtain ⟨aggs, _, h⟩ := bind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      have hmem' : (name, mech) ∈ (if N.routers[i].config.exportBgpFromBgpRib = true then
          [(p.redistributionPolicy, OriginMechanism.redistribute),
            (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
        simpa [bgpOrigination] using hmem
      obtain ⟨zs, hzs⟩ := collect_each horig hmem'
      have hw' : w ∈ zs := by
        simp only [hpol] at hzs
        have hyold : y ∈ (N.states Y N.routers[i].index).main.toList := by
          rw [hold]; exact Array.mem_toList_iff.mpr hymain
        exact collect_mem hzs hyold (zs := #[w])
          (by simp only [Fin.getElem_fin] at hw ⊢; rw [hw]; rfl) (by simp)
      have hwo := collect_mem horig hmem' hzs hw'
      obtain ⟨w', hw'l, hw'n⟩ := localBest_net (p := p) hwo
      obtain ⟨c, hcm, hck⟩ := evictSameSource_source (rs := localBest p originated ++
        (announced ++ received ++ external).filter (fun x => match x.nextHop with
          | .ip nh => x.protocol == .aggregate ||
              Bgp.resolvable (Rib.ofRoutes (N.states Y N.routers[i].index).main) nh
          | _ => true) ++ aggs)
        (Array.mem_append_left _ (Array.mem_append_left _ hw'l))
      replace hcm : c ∈ cands := by rw [← h]; exact hcm
      obtain ⟨z, hz, hzn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
        (old := (N.states Y N.routers[i].index).bgp) hcm
      have hzb : z ∈ st.bgpBest := by
        have : st.bgpBest = (selectBgp (Bgp.ribSettings p)
            (Rib.ofRoutes (N.states Y N.routers[i].index).main)
            (N.states Y N.routers[i].index).bgp cands).2 := by rw [← hsel]
        rw [this]; exact hz
      have hzd : z.network = dst := by
        have hcw : c.network = w'.network := congrArg Prod.fst hck
        rw [hzn, hcw, hw'n]; exact blk_iff.mp hm
      have hzc : z ∈ cands := mem_selectBgp (Or.inr hz)
      have hadmin := bgpCandidates_admin hcands0 hka hann hagg (m := 1)
        (by intro e he; rw [hext] at he; simp at he) (fun l hl => hadm l hl) z hzc
      have hinv := inv_step hc i Y hY hst
      have hzu := hU z (fits_best hinv hzb hzd)
      rw [show blk z.network = true from blk_iff.mpr hzd] at hzu
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq] at hzu
      have hrf : z.bgp.map (·.receivedFrom) = some .self := by
        rcases hzu.1 with h1 | h1
        · exact h1
        · simp only [Bool.not_eq_true', beq_iff_eq] at h1
          have := hadmin h1.1
          omega
      refine ⟨post_step hst, z, hzb, hzd, Or.inr ⟨hexp, hrf⟩, ?_, hinv⟩
      rintro ⟨h1, h2⟩
      have := hadmin h1
      omega
    · simp at hm
  · simp at hm

/-- **Another router** that selects a route for the destination may send it on. -/
theorem other_live (hc : checksWith N A = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ k : Fin N.size, Inv A k.val (Y k)) (hother : otherB N A (depths N A) N.routers[i] = true)
    {st : RouterState} (hst : N.routers[i].step N.routers (N.states Y) #[] = .ok st)
    (hsel : ∃ z ∈ st.bgpBest, z.network = dst) : Live N A i st := by
  obtain ⟨_, hidx, hr⟩ := checks_parts hc
  obtain ⟨hblock, _⟩ := router_parts (hr i)
  unfold otherB at hother
  simp only [Bool.and_eq_true] at hother
  obtain ⟨⟨⟨hbase, hmp⟩, hU⟩, _⟩ := hother
  rw [hidx i] at hU
  have hS := inv_states Y hY
  obtain ⟨others, hout, hmain⟩ := step_main_block hst hblock hbase
    (by rw [hidx i]; exact (hS _).1) (fun l _ => (hS _).1) (fun l _ => (hS _).1)
  have hinv := inv_step hc i Y hY hst
  split at hmp
  · rename_i p hp
    simp only [Bool.not_eq_true'] at hmp
    have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
      unfold exposed; simp [hmp]
    rw [hp] at hmain
    simp only [hexp] at hmain
    simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
      bne_iff_ne, ne_eq] at hU
    have hUd : ∀ u ∈ Uf A i.val, u.network = dst → u.nonRouting = false ∧ ¬ u.admin = 0 := by
      intro u hu hud
      rcases hU u hu with h | h
      · rw [blk_iff.mpr hud] at h; cases h
      · exact h
    obtain ⟨z, hz, hzd⟩ := hsel
    have hz' := hUd z (fits_best hinv hz hzd) hzd
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
      ⟨z, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hz, by simp [hz'.1]⟩), rfl, hz'.1⟩
    have hyd : y.network = dst := hyn.trans hzd
    have hyb : y ∈ st.bgpBest := by
      rcases Array.mem_append.mp (mem_mainRib hy) with h | h
      · exact absurd (blk_iff.mpr hyd) (hout y h)
      · exact (Array.mem_filter.mp h).1
    have hym : y ∈ st.main := by rw [hmain]; exact hy
    have hy' := hUd y (fits_main hinv hym hyd) hyd
    refine ⟨post_step hst, y, hyb, hyd, Or.inl ?_, fun h => hy'.2 h.2, hinv⟩
    rw [hmain]; exact isActive_mainRib hy
  · cases hmp

/-! ## Runs -/

section Runs

variable (hc : checksWith N A = true) (ψ : Schedule N.size) (hψ : ψ.Fair) (env : N.system.Env)
  (henv : ∀ t i, Quiet N i (env t i))
include hc hψ henv

theorem post_eventually (i : Fin N.size) :
    ∃ T, ∀ t, T ≤ t → Post N i (N.system.run ψ env N.init t i) := by
  refine eventually_of_reads N.system ψ hψ env N.init i (fun _ _ => True) (Post N i)
    ⟨0, fun _ _ _ => trivial⟩ fun Y t _ => ?_
  have hx : env t i = #[] := henv t i
  rw [hx]
  obtain ⟨st, hst, heq⟩ := update_eq hc i Y
  rw [heq]
  exact post_step hst

theorem live_eventually : ∀ d (i : Fin N.size), dep N A i.val = d →
    ∃ T, ∀ t, T ≤ t → Live N A i (N.system.run ψ env N.init t i) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
  intro i hd
  obtain ⟨_, hidx, hr⟩ := checks_parts hc
  obtain ⟨_, _, _, hroot, hother⟩ := router_parts (hr i)
  rw [hidx i] at hroot hother
  have hinv := inv_run hc ψ env henv (A := A)
  obtain ⟨Tp, hTp⟩ := post_eventually hc ψ hψ env henv i
  by_cases h0 : dep N A i.val = 0
  · refine eventually_of_reads N.system ψ hψ env N.init i
      (fun k x => Inv A k.val x ∧ (k = i → Post N i x)) (Live N A i)
      ⟨Tp, fun t ht k => ⟨hinv t k, fun hk => by subst hk; exact hTp t ht⟩⟩ fun Y t hQ => ?_
    have hx : env t i = #[] := henv t i
    rw [hx]
    obtain ⟨st, hst, heq⟩ := update_eq hc i Y
    rw [heq]
    exact root_live hc i Y (fun k => (hQ k).1) (hroot h0) ((hQ i).2 rfl) hst
  · have hot := hother h0
    have hot' := hot
    unfold otherB at hot
    simp only [Bool.and_eq_true, Array.any_eq_true', decide_eq_true_eq] at hot
    obtain ⟨⟨⟨_, hmp⟩, _⟩, l, hl, ⟨hj, hlt⟩, hg⟩ := hot
    obtain ⟨p, hp⟩ : ∃ p, N.routers[i].bgp = some p := by
      cases h : N.routers[i].bgp with
      | none => rw [h] at hmp; cases hmp
      | some p => exact ⟨p, rfl⟩
    have hlt' : dep N A l.sender < d := by
      rw [← hd]; simp only [dep]; rw [hidx i] at hlt; exact hlt
    obtain ⟨Tl, hTl⟩ := ih _ hlt' ⟨l.sender, hj⟩ rfl
    let j : Fin N.size := ⟨l.sender, hj⟩
    refine eventually_of_reads N.system ψ hψ env N.init i
      (fun k x => Inv A k.val x ∧ (k = i → Post N i x) ∧ (k = j → Live N A j x)) (Live N A i)
      ⟨max Tp Tl, fun t ht k => ⟨hinv t k, fun hk => by subst hk; exact hTp t (by omega),
        fun hk => by subst hk; exact hTl t (by omega)⟩⟩ fun Y t hQ => ?_
    have hx : env t i = #[] := henv t i
    rw [hx]
    obtain ⟨st, hst, heq⟩ := update_eq hc i Y
    rw [heq]
    have hsel := child_selects hc i Y (fun k => (hQ k).1) hl hj hg ((hQ j).2.2 rfl)
      ((hQ i).2.1 rfl) hp hst
    exact other_live hc i Y (fun k => (hQ k).1) hot' hst hsel

end Runs

/-- **Every router eventually selects a route for the destination**, in any network that
passes the checks. -/
theorem reach_of_checks (hc : checksWith N A = true) :
    N.system.EventuallyStable (Quiet N) N.init (Reach.Requirement N) := by
  intro ψ hψ env henv
  obtain ⟨T, hT⟩ := uniform (fun i t => Live N A i (N.system.run ψ env N.init t i))
    fun i => live_eventually hc ψ hψ env henv _ i rfl
  refine ⟨T, fun t ht i => ?_⟩
  obtain ⟨_, y, hy, hyd, _⟩ := hT i t ht
  exact ⟨y, hy, hyd⟩

end Trial
