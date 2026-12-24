import experiments.fattree.runs.trial.Keep
import experiments.fattree.runs.trial.Links3

/-!
# The converged predicates, and what one update does for them

* `Res v`: router `v`'s main RIB resolves the addresses of all its BGP neighbors;
* `Conn`: the origin's main RIB holds its connected route for the destination;
* `Sel v`: router `v` selects a route for the destination, of its interface, that it sends on
  (active in its main RIB, or originated by the origin itself).
-/

namespace FatTree.Irregular.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

attribute [local irreducible] FatTree.Irregular.K20.network FatTree.Irregular.K20.snapshot

def Res (v : Fin network.size) (x : RouterState) : Prop :=
  ∀ l ∈ network.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true

def Conn (x : RouterState) : Prop :=
  ∃ y ∈ x.main, y.network = FatTree.dst ∧ y.bgp = none ∧ y.generated = false ∧
    y.protocol = .connected

def Sel (v : Fin network.size) (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ InB (clsOf v) r ∧
    ((clsOf v = .o ∧ r.bgp.map (·.receivedFrom) = some .self) ∨
      (Rib.ofRoutes x.main).isActive r = true)

/-! ## One update -/

theorem upd (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st := by
  have hx' : x = #[] := hx
  subst hx'
  exact update_ok network step_check v Y #[] (by simp)

theorem states_fin (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  unfold Network.states
  simp [v.isLt]

theorem mem_mainRib_of_min {rs : Array Route} {y : Route} (hy : y ∈ rs) (hnr : y.nonRouting = false)
    (ha : y.admin = 0) (hm : y.metric = 0) : y ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hy, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true']
  intro y' _
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem bgp_some (v : Fin network.size) :
    ∃ p, network.routers[v].bgp = some p ∧ (Bgp.ribSettings p).multipath = false := by
  have h := (ok_parts v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  revert h
  cases hp : network.routers[v].bgp with
  | none => simp
  | some p => intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨p, rfl, h.2⟩

theorem exposed_best {p : BgpProcess} (h : (Bgp.ribSettings p).multipath = false)
    (kept best : Array Route) : exposed (Bgp.ribSettings p) kept best = best := by
  simp [exposed, h]

/-! ## Resolution of the neighbors' addresses -/

theorem root_res (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x) : Res v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := upd v Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro l hl
  have h := (ok_parts v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [Array.all_eq_true'] at h
  have h2 := h l hl
  simp only [Bool.and_eq_true] at h2
  obtain ⟨y, hy, hly⟩ := Array.any_eq_true'.mp h2.2
  simp only [linkRoute, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hly
  obtain ⟨⟨⟨⟨hn, ha⟩, hm⟩, hnr⟩, hnf⟩ := hly
  rw [hmain]
  refine resolvable_mainRib (mem_mainRib_of_min ?_ hnr ha hm) hnf (by decide) hn
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hy))))

/-! ## Delivery over a CB-edge -/

/-- The edges' links are those of `deliverTable`. -/
theorem mem_deliver (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hcb : cbPair (clsOf l.sender) (clsOf v) = true) :
    ({ sender := l.sender, receiver := v.val, session := l.session
       label := ⟨clsOf l.sender, clsOf v⟩ } : LinkSpec Lbl) ∈ deliverTable.links := by
  simp only [deliverTable, List.mem_filter]
  exact ⟨mem_allLinks v hl, hcb⟩

theorem exports_mem_self {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hexp : k.config.exportBgpFromBgpRib = true)
    (hself : r.bgp.map (·.receivedFrom) = some .self) {e : Route}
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
    · simp [hexp, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl


theorem inB_of_iface {v : Fin network.size} (hvo : clsOf v ≠ .o) {b : Route}
    (h : Iface (clsOf v) b) : InB (clsOf v) b := by
  revert h hvo
  cases clsOf v <;> simp [Iface]

theorem base_outside (v : Fin network.size) (hvo : clsOf v ≠ .o) :
    network.routers[v].base.all (outsideB blk ·.network) = true := by
  have h := (ok_parts v).2.2.2.2.2.1
  have hv : (v.val == originIdx) = false := by
    have : ¬ v.val = originIdx := fun h => hvo ((cls_o_iff v).mpr h)
    simpa using this
  simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', hv, Bool.false_and,
    Bool.false_eq_true, or_false] at h
  simp only [Array.all_eq_true', outsideB, Bool.not_eq_true']
  exact h

/-- At a router other than the origin, a selected route of the interface gives one that is
active in the main RIB. -/
theorem sel_of_best (v : Fin network.size) (hvo : clsOf v ≠ .o) (Y : Fin network.size → RouterState)
    (x : Input) (hY : ∀ w : Fin network.size, KeepsBlockP blk (P w) (Y w)) (st : RouterState)
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st)
    (hinv : KeepsBlockP blk (P v) st) (b : Route) (hb : b ∈ st.bgpBest)
    (hbn : b.network = FatTree.dst) : Sel v st := by
  obtain ⟨p, hp, hmp⟩ := bgp_some v
  have hfits := (Every.ofKeepsP hinv).2.2.1
  have hinB : ∀ y ∈ st.bgpBest, y.network = FatTree.dst → InB (clsOf v) y := fun y hy hyn =>
    inB_of_iface hvo (hfits y hy (by simp [InBlock, blk, hyn]))
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP hst (blockRouter v) (base_outside v hvo)
    (by rw [idx_eq]; exact states_keeps Y hY v) (fun l _ => states_keeps Y hY _)
    (fun l _ => states_keeps Y hY _)
  rw [hp] at hmain
  simp only [exposed_best hmp] at hmain
  have hbnr : b.nonRouting = false := by
    have h1 := (hinB b hb hbn).2.1
    have h2 := hvo
    revert h1 h2; cases clsOf v <;> simp [NR]
  obtain ⟨b', hb'm, hb'n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn, hbnr⟩
  have hb'best : b' ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib hb'm) with h | h
    · exact absurd (by simp [InBlock, blk, hb'n]) (hoth b' h)
    · exact (Array.mem_filter.mp h).1
  refine ⟨b', hb'best, hb'n, hinB b' hb'best hb'n, Or.inr ?_⟩
  rw [hmain]
  exact isActive_mainRib hb'm

/-- **A CB-edge**: once the sender selects a route of its interface that it sends on, and the
receiver resolves its neighbors' addresses, the receiver's update selects one. -/
theorem edge_sel (v : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[v].bgpLinks)
    (hcb : cbPair (clsOf l.sender) (clsOf v) = true) (hu : l.sender < network.size)
    (Y : Fin network.size → RouterState) (x : Input) (hx : FatTree.Quiet network v x)
    (hY : ∀ w : Fin network.size, KeepsBlockP blk (P w) (Y w))
    (hQ : Sel ⟨l.sender, hu⟩ (Y ⟨l.sender, hu⟩)) (hres : Res v (Y v)) :
    Sel v (network.system.update v Y x) := by
  have hvo : clsOf v ≠ .o := by
    intro h; rw [h] at hcb; revert hcb; cases clsOf l.sender <;> simp [cbPair]
  obtain ⟨st, hst, heq⟩ := upd v Y x hx
  have hinv : KeepsBlockP blk (P v) st := heq ▸ inv_step v Y x hx hY
  rw [heq]
  obtain ⟨p, hp, -⟩ := bgp_some v
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc', hsel⟩ := Router.bgpStep_cands hp hbgp
  have hk : network.routers[l.sender]? = some network.routers[(⟨l.sender, hu⟩ : Fin network.size)] := by
    simp [hu]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc' hl hk
  have hxs' := hxs
  rw [states_fin Y ⟨l.sender, hu⟩] at hxs'
  obtain ⟨r0, hr0, hn0, hin0, hkeep0⟩ := hQ
  have hvc := deliver_vc _ (mem_deliver v hl hcb) r0 (fun q hq => by
    simp only [deliverTable, Option.some.injEq] at hq; rw [hn0, hq]) hin0
  have hvc' : Triple (transfer (configAt snapshot l.sender) (configAt snapshot v) l.session r0) True
      (fun o => ∃ z, o = some z ∧ (InB (clsOf v) z ∧ z.nextHop = .ip l.session.remoteIp))
      (fun _ => False) := hvc
  obtain ⟨e, he, z, hz, hzin, hznh⟩ := through_of_triple hvc'
  have hlinks := (ok_parts v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [Array.all_eq_true'] at hlinks
  have hlv := hlinks l hl
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlv
  have hap : l.session.reverse.additionalPaths = false := hlv.1.1.1.1
  obtain ⟨pk, hpk, -⟩ := bgp_some ⟨l.sender, hu⟩
  rw [← cfg_eq ⟨l.sender, hu⟩] at he
  have hee : e ∈ xs := by
    rcases hkeep0 with ⟨-, hself⟩ | hact
    · exact exports_mem_self hxs' hpk hap hr0 (ok_parts ⟨l.sender, hu⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hself he
    · exact exports_mem hxs' hpk hap hr0 hact he
  rw [← cfg_eq v] at hz
  have hres' : resolvedIn (Rib.ofRoutes (network.states Y network.routers[v].index).main) z = true := by
    unfold resolvedIn
    rw [hznh, idx_eq, states_fin]
    simp [hres l hl]
  obtain ⟨y, hy, hky⟩ := (bgpCandidates_mem hc').2 l hl _ hk xs hxs e hee z hz hres'
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hky
    simp only [sourceKey] at this
    rw [this, (Reasoning.importRoute_network hz).1, (Reasoning.exportRoute_network he).1, hn0]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[v].index).main)
    (old := (network.states Y network.routers[v].index).bgp) hy
  have hbest := congrArg Prod.snd hsel
  simp only at hbest
  rw [← hbest] at hb
  exact sel_of_best v hvo Y x hY st hst hinv b hb (hbn.trans hyn)

end FatTree.Irregular.K20.Proof
