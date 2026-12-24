import experiments.fattree.spec.Spec
import experiments.fattree.runs.trial.RLemmas

/-! One router's update, for the liveness proof: generic in the network. -/

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model Reasoning

/-- The block of the proof: the destination. -/
abbrev blk (p : Prefix) : Bool := p == FatTree.dst

section
variable (N : Network) (U : Nat → Array Route)

/-- The per-router invariant. -/
def Inv (j : Fin N.size) (x : RouterState) : Prop := KeepsBlock blk (U j) x ∧ AllFwd x

/-- Router `j` selects a route for the destination that it sends on. -/
def G (j : Fin N.size) (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ (r.admin = 0 → r.nonRouting = true) ∧
    ((Rib.ofRoutes x.main).isActive r = true ∨
    (N.routers[j].config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) = true)

/-- The main RIB of `j` has a route for the network of each of its routing base routes. -/
def Conn (j : Fin N.size) (x : RouterState) : Prop :=
  (∃ rs, x.main = mainRib rs) ∧
    ∀ y ∈ N.routers[j].base, y.nonRouting = false → ∃ y' ∈ x.main, y'.network = y.network

/-- `z` has a next hop that a base route of `r` covers. -/
def resolvesB (r : Router) (z : Route) : Bool :=
  match z.nextHop with
  | .ip nh => r.base.any fun y => !y.nonRouting &&
      (List.finRange 33).any fun len => y.network == Prefix.make nh len
  | _ => false

/-- Route `r` of `k`, sent over link `l` of `j`, is imported by `j` as a route for the
destination whose next hop a base route covers. -/
def linkOkB (j : Fin N.size) (k : Router) (l : BgpLink) (r : Route) : Bool :=
  match Bgp.exportRoute k.config l.session.reverse r with
  | .ok (some e) => match Bgp.importRoute N.routers[j].config l.session e with
    | .ok (some z) => z.network == FatTree.dst && resolvesB N.routers[j] z
    | _ => false
  | _ => false

end

theorem states_self {N : Network} {Y : Fin N.size → RouterState} (j : Fin N.size) :
    N.states Y j.val = Y j := by
  simp [Network.states]

theorem keeps_states {N : Network} {U : Nat → Array Route} {Y : Fin N.size → RouterState}
    (hinv : ∀ k, Inv N U k (Y k)) (m : Nat) : KeepsBlock blk (U m) (N.states Y m) := by
  unfold Network.states
  split
  · exact (hinv _).1
  · exact keepsBlock_empty

theorem fwd_states {N : Network} {U : Nat → Array Route} {Y : Fin N.size → RouterState}
    (hinv : ∀ k, Inv N U k (Y k)) (m : Nat) : AllFwd (N.states Y m) := by
  unfold Network.states
  split
  · exact (hinv _).2
  · simp [AllFwd, Every, RouterState.routes]

theorem inv_init {N : Network} {U : Nat → Array Route} (j : Fin N.size) :
    Inv N U j (N.init j) :=
  ⟨keepsBlock_empty, by simp [Network.init, AllFwd, Every, RouterState.routes]⟩

theorem inv_step {N : Network} {U : Nat → Array Route} {j : Fin N.size}
    (hidx : N.routers[j].index = j.val)
    (hblk : N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[j] = true)
    (hfwd : fwdRouterB N.routers[j] = true)
    {Y : Fin N.size → RouterState} (hinv : ∀ k, Inv N U k (Y k)) {st : RouterState}
    (hst : N.routers[j].step N.routers (N.states Y) #[] = .ok st) : Inv N U j st := by
  refine ⟨?_, step_fwd hst hfwd (fwd_states hinv) (by simp)⟩
  have := step_block (menu := fun _ _ => #[]) hst hblk (by rw [hidx]; exact keeps_states hinv _)
    (by simp) (fun l _ => keeps_states hinv _) (fun l _ => keeps_states hinv _)
    (fun l _ => keeps_states hinv _)
  rw [hidx] at this
  exact this

theorem conn_step {N : Network} {j : Fin N.size} {X : Nat → RouterState} {st : RouterState}
    (hst : N.routers[j].step N.routers X #[] = .ok st) : Conn N j st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨⟨_, hmain⟩, fun y hy hnr => ?_⟩
  rw [hmain]
  exact mainRib_nonempty ⟨y, Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hy)))), rfl, hnr⟩

/-- A candidate from redistributing a main-RIB route. -/
theorem bgpCandidates_redist {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy} {x y : Route}
    (hm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) (hx : x ∈ old.main)
    (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ c ∈ cands, c.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hyo : y ∈ originated := by
    have hm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, .network)]
        else [(p.redistributionPolicy, .redistribute)]) := hm
    obtain ⟨zs, hzs⟩ := collect_each horig hm'
    refine collect_mem horig hm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (zs := #[y]) (Array.mem_toList_iff.mpr hx)
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y', hy', hyn⟩ := localBest_cover (p := p) hyo
  obtain ⟨c, hc, hck⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy') :
      y' ∈ localBest p originated ++ _ ++ aggs)
  exact ⟨c, hc, (congrArg Prod.fst hck).trans hyn⟩

theorem linkOk_spec {N : Network} {j : Fin N.size} {k : Router} {l : BgpLink} {r : Route}
    (h : linkOkB N j k l r = true) :
    ∃ e z nh, Bgp.exportRoute k.config l.session.reverse r = .ok (some e) ∧
      Bgp.importRoute N.routers[j].config l.session e = .ok (some z) ∧ z.network = FatTree.dst ∧
      z.nextHop = .ip nh ∧ ∃ y ∈ N.routers[j].base, y.nonRouting = false ∧
        ∃ len : Fin 33, y.network = Prefix.make nh len := by
  unfold linkOkB at h
  split at h
  · rename_i e he
    split at h
    · rename_i z hz
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hzn, hres⟩ := h
      unfold resolvesB at hres
      split at hres
      · rename_i nh hnh
        simp only [Array.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          List.any_eq_true, beq_iff_eq] at hres
        obtain ⟨i, hi, hnr, len, _, hlen⟩ := hres
        exact ⟨e, z, nh, he, hz, hzn, hnh, _, Array.getElem_mem hi, hnr, len, hlen⟩
      · cases hres
    · cases h
  · cases h

/-- The resolution of a next hop that a base route covers, in a main RIB with a route for the
base route's network. -/
theorem resolvable_of_conn {N : Network} {U : Nat → Array Route} {j : Fin N.size}
    {x : RouterState} (hc : Conn N j x) (hinv : Inv N U j x) {y : Route}
    (hy : y ∈ N.routers[j].base) (hnr : y.nonRouting = false) {nh : Ip} {len : Fin 33}
    (hnet : y.network = Prefix.make nh len) : Bgp.resolvable (Rib.ofRoutes x.main) nh = true := by
  obtain ⟨⟨rs, hrs⟩, hcov⟩ := hc
  obtain ⟨y', hy', hyn⟩ := hcov y hy hnr
  have hf : y'.nonForwarding = false := hinv.2.tables.1 y' hy'
  rw [hrs] at hy' ⊢
  obtain ⟨len, hl⟩ := len
  exact resolvable_mainRib hy' hf hl (hyn.trans hnet)

/-- **A child gets a route from its parent.** -/
theorem child_step {N : Network} {U : Nat → Array Route} {j k : Fin N.size}
    (hc : N.stepCheck = true) (hidx : N.routers[j].index = j.val)
    (hblk : N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[j] = true)
    (hfwd : fwdRouterB N.routers[j] = true)
    {l : BgpLink} (hl : l ∈ N.routers[j].bgpLinks) (hlk : l.sender = k.val)
    {pk : BgpProcess} (hpk : N.routers[k].bgp = some pk)
    {pj : BgpProcess} (hpj : N.routers[j].bgp = some pj)
    (hmp : (Bgp.ribSettings pj).multipath = false)
    (hap : l.session.reverse.additionalPaths = false)
    (hbase : N.routers[j].base.all (outsideB blk ·.network) = true)
    (hlink : ∀ r ∈ U k, r.network = FatTree.dst → (r.admin = 0 → r.nonRouting = true) →
      linkOkB N j N.routers[k] l r = true)
    (hUj : ∀ r ∈ U j, r.network = FatTree.dst → r.nonRouting = false ∧ r.admin = 20 ∧ r.metric = 0)
    {Y : Fin N.size → RouterState} (hinv : ∀ k, Inv N U k (Y k)) (hG : G N k (Y k))
    (hconn : Conn N j (Y j)) : G N j (N.system.update j Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_ok N hc j Y #[] (by simp)
  rw [hupd]
  have hX : N.states Y N.routers[j].index = Y j := by rw [hidx]; exact states_self j
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hpj hbgp
  have hk' : N.routers[l.sender]? = some N.routers[k] := by
    rw [hlk]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk'
  have hXk : N.states Y l.sender = Y k := by rw [hlk]; exact states_self k
  rw [hXk] at hxs
  obtain ⟨r, hr, hrn, hr0, hkeep⟩ := hG
  have hrU : r ∈ U k := (hinv k).1.1 r (by simp [hr]) (by simp [InBlock, hrn])
  obtain ⟨e, z, nh, he, hz, hzn, hnh, y, hy, hynr, len, hylen⟩ := linkOk_spec (hlink r hrU hrn hr0)
  have hexp := exports_mem' hxs hpk hap hr hkeep he
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[j].index).main) z = true := by
    rw [hX]
    unfold resolvedIn
    rw [hnh]
    simp only [Bool.or_eq_true]
    exact Or.inr (resolvable_of_conn hconn (hinv j) hy hynr hylen)
  obtain ⟨c, hc', hck⟩ := (bgpCandidates_mem hcands).2 l hl _ hk' xs (by rw [hXk]; exact hxs)
    e hexp z hz hres
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings pj)
    (main := Rib.ofRoutes (N.states Y N.routers[j].index).main)
    (old := (N.states Y N.routers[j].index).bgp) hc'
  rw [← hsel] at hb
  have hcn : c.network = FatTree.dst := (congrArg Prod.fst hck).trans hzn
  have hbd : b.network = FatTree.dst := hbn.trans hcn
  have hinvst := inv_step hidx hblk hfwd hinv hst
  have hbU : b ∈ U j := hinvst.1.1 b (by simp [hb]) (by simp [InBlock, hbd])
  refine ⟨b, hb, hbd, fun h0 => ?_, Or.inl ?_⟩
  · have := (hUj b hbU hbd).2.1; omega
  -- `b` is active: every routing route for the destination offered to the main RIB is
  -- a best path, of `U j`, with the same preference.
  obtain ⟨others, hothers, hmain⟩ := step_main_block (menu := fun _ _ => #[]) hst hblk hbase
    (by rw [hidx]; exact keeps_states hinv _) (fun l _ => keeps_states hinv _)
    (fun l _ => keeps_states hinv _)
  simp only [hpj, exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
  rw [hmain]
  apply isActive_mainRib
  obtain ⟨hbnr, hba, hbm⟩ := hUj b hbU hbd
  refine mem_mainRib_of_min (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩))
    hbnr fun y hy hyn _ => ?_
  rcases Array.mem_append.mp hy with hy | hy
  · exact absurd (by simp [InBlock, hyn, hbd]) (hothers y hy)
  · have hyb := (Array.mem_filter.mp hy).1
    have hyU : y ∈ U j := hinvst.1.1 y (by simp [hyb]) (by simp [InBlock, hyn, hbd])
    obtain ⟨_, hya, hym⟩ := hUj y hyU (hyn.trans hbd)
    simp [Rib.morePreferred, Rib.mainPreference, hya, hym, hba, hbm]

/-- **The origin selects its own route.** -/
theorem root_step {N : Network} {U : Nat → Array Route} {j : Fin N.size}
    (hc : N.stepCheck = true) (hidx : N.routers[j].index = j.val)
    (hblk : N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[j] = true)
    (hfwd : fwdRouterB N.routers[j] = true)
    {pj : BgpProcess} (hpj : N.routers[j].bgp = some pj)
    (hexp : N.routers[j].config.exportBgpFromBgpRib = true)
    (hka : N.routers[j].config.keepsAdmin = true) (hann : N.routers[j].announcements = #[])
    (hagg : pj.aggregates = #[])
    (hext : ∀ e ∈ N.routers[j].externalPeers,
      1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2))
    (hlinks : ∀ l ∈ N.routers[j].bgpLinks,
      1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session))
    (hbase : ∃ y ∈ N.routers[j].base, y.network = FatTree.dst ∧ y.nonRouting = false)
    (horig : ∀ x ∈ U j, x.network = FatTree.dst → x.nonRouting = false →
      ∃ name mech pol y, (name, mech) ∈ bgpOrigination N.routers[j].config pj ∧
        name.bind N.routers[j].config.routingPolicies.find? = some pol ∧
        Bgp.redistribute N.routers[j].config pj pol mech x = .ok (some y) ∧
        y.network = FatTree.dst)
    (hsel : ∀ r ∈ U j, r.network = FatTree.dst →
      (r.bgp.map (·.receivedFrom) == some .self) = true ∨ (r.admin = 0 ∧ r.nonRouting = false))
    {Y : Fin N.size → RouterState} (hinv : ∀ k, Inv N U k (Y k))
    (hconn : Conn N j (Y j)) : G N j (N.system.update j Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_ok N hc j Y #[] (by simp)
  rw [hupd]
  have hX : N.states Y N.routers[j].index = Y j := by rw [hidx]; exact states_self j
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel'⟩ := Router.bgpStep_cands hpj hbgp
  obtain ⟨y0, hy0, hy0n, hy0r⟩ := hbase
  obtain ⟨⟨rs, hrs⟩, hcov⟩ := hconn
  obtain ⟨x, hx, hxn⟩ := hcov y0 hy0 hy0r
  have hxnr : x.nonRouting = false := by rw [hrs] at hx; exact nonRouting_of_mainRib hx
  have hxd : x.network = FatTree.dst := hxn.trans hy0n
  have hxU : x ∈ U j := (hinv j).1.1 x (by simp [hx]) (by simp [InBlock, hxd])
  obtain ⟨name, mech, pol, y, hm, hpol, hred, hyd⟩ := horig x hxU hxd hxnr
  rw [← hX] at hx
  obtain ⟨c, hc', hcn⟩ := bgpCandidates_redist hcands hm hpol hx hred
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings pj)
    (main := Rib.ofRoutes (N.states Y N.routers[j].index).main)
    (old := (N.states Y N.routers[j].index).bgp) hc'
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hadm := bgpCandidates_admin hcands hka hann hagg (m := 1) hext hlinks b hbc
  rw [← hsel'] at hb
  have hbd : b.network = FatTree.dst := hbn.trans (hcn.trans hyd)
  have hinvst := inv_step hidx hblk hfwd hinv hst
  have hbU : b ∈ U j := hinvst.1.1 b (by simp [hb]) (by simp [InBlock, hbd])
  refine ⟨b, hb, hbd, fun h0 => ?_, ?_⟩
  · cases hnr : b.nonRouting
    · have := hadm hnr; omega
    · rfl
  · rcases hsel b hbU hbd with h | ⟨h0, hnr⟩
    · exact Or.inr (by simp only [hexp, Bool.true_and]; exact h)
    · have := hadm hnr; omega

end FatTree.Guarded.K12.Proof
