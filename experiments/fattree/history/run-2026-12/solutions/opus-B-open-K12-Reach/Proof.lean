import experiments.fattree.runs.trial.Graph

/-!
# The verification conditions of the CB-graph

Stated for any network `N` that passes the checks (`allChecks`); the fat tree passes them by
evaluation (`allChecks_ok`).
-/

namespace FatTree.Open.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
open LeanBatfish.Policy LeanBatfish.Reasoning

/-! ## The invariant and the converged predicates -/

section
variable (N : Network) (Ut : Array (Array Route))

/-- The routes a router holds for the destination are among `U`. -/
def Inv (v : Fin N.size) (X : RouterState) : Prop := KeepsBlock block (U Ut v.val) X

def Q (v : Fin N.size) : Idx → RouterState → Prop
  | .nh, X =>
    (∀ l ∈ N.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
    (∀ c ∈ N.routers[v].base, c.network = dst → c.admin = 0 → c.metric = 0 →
      ∃ y ∈ X.main, y ∈ N.routers[v].base ∧ y.network = dst)
  | .route, X => ∃ r ∈ X.bgpBest, r ∈ G Ut v.val

end

/-! ## The checks -/

section
variable {N : Network} {Ut : Array (Array Route)}

theorem checks (hN : allChecks N Ut = true) : N.stepCheck = true ∧
    routersOk N (routerCheck N Ut) = true ∧ e00 < N.size ∧
    originCheck (N.routers.getD e00 default) = true ∧
    ∀ v : Fin N.size, chainsOk (cbRoots N) (cbEdges N Ut) 0 v .route (cert N Ut (v, .route)) = true := by
  simp only [allChecks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hN
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hN
  exact ⟨h1, h2, h3, h4, fun v => h5 v (List.mem_finRange v)⟩

theorem routersOk_spec {check : Nat → Router → Bool} (h : routersOk N check = true)
    (i : Fin N.size) : check i.val N.routers[i] = true := by
  simp only [routersOk, List.all_eq_true] at h
  exact h i (List.mem_finRange i)

/-- What the check of one router gives. -/
structure RouterFacts (N : Network) (Ut : Array (Array Route)) (i : Nat) (r : Router) : Prop where
  index : r.index = i
  block : N.blockRouterCheck block (U Ut) emptyMenu r = true
  wan : ∀ e ∈ r.externalPeers, wanRejectB r.config e.2 = true
  keepsAdmin : r.config.keepsAdmin = true
  ann : r.announcements = #[]
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates = #[]
  linkAdmin : ∀ l ∈ r.bgpLinks, 1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)
  extAdmin : ∀ e ∈ r.externalPeers, 1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)
  statics : r.conditionalStatics = #[]
  generated : r.vrf.generatedRoutes = #[]
  isis : r.isis = none
  ospf : r.ospf = none
  baseRouting : ∀ c ∈ r.base, c.nonRouting = false
  baseForwarding : ∀ c ∈ r.base, c.nonForwarding = false
  links : ∀ l ∈ r.bgpLinks, l.sender < N.size ∧ ∃ c ∈ r.base, c.admin = 0 ∧ c.metric = 0 ∧
    c.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩
  origin : ∀ x ∈ U Ut i, x.network = dst → fromOriginB x = true

theorem routerFacts {i : Nat} {r : Router} (h : routerCheck N Ut i r = true) :
    RouterFacts N Ut i r := by
  simp only [routerCheck, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', Array.isEmpty_iff,
    Option.isNone_iff_eq_none, decide_eq_true_eq, Array.any_eq_true', bne_iff_ne, ne_eq,
    Bool.or_eq_true, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_, h7, h8, h9, h10, h11, h12, h13, h14, h15, ?_⟩
  · split at h6
    · rename_i p hp
      exact ⟨p, hp, by simpa using h6⟩
    · cases h6
  · intro x hx hd
    rcases h16 x hx with h | h
    · exact absurd hd h
    · exact h

theorem facts (hN : allChecks N Ut = true) (v : Fin N.size) : RouterFacts N Ut v.val N.routers[v] :=
  routerFacts (routersOk_spec (checks hN).2.1 v)

/-! ## Reading states -/

theorem states_fin (Y : Fin N.size → RouterState) (v : Fin N.size) : N.states Y v.val = Y v := by
  simp [Network.states]

theorem keeps_states {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N Ut w (Y w)) (k : Nat) :
    KeepsBlock block (U Ut k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

theorem open_nextHop {v : Fin N.size} {x : Input} (h : Open N v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, he⟩ := h a ha
  rw [he]
  rfl

/-! ## What comes from outside -/

theorem wanRejectB_spec {c : Configuration} {s : Bgp.Session} (h : wanRejectB c s = true) :
    ∃ pol name l fs, s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some pol ∧
      pol.statements = #[.ifThen (.matchPrefixSet (.named name))
        #[.traceable #[.static .returnFalse]] fs] ∧
      c.routeFilterLists.find? name = some l ∧ l.permits dst = true := by
  unfold wanRejectB at h
  split at h
  · rename_i pol hpol
    split at h
    · rename_i name ts fs hst
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      split at h2
      · rename_i l hl
        split at h1
        · rename_i inner hts
          split at h1
          · rename_i hin
            refine ⟨pol, name, l, fs, hpol, ?_, hl, h2⟩
            have e1 : ts = #[.traceable inner] := Array.toList_inj.mp (by simpa using hts)
            have e2 : inner = #[.static .returnFalse] := Array.toList_inj.mp (by simpa using hin)
            subst e1 e2
            exact Array.toList_inj.mp (by simpa using hst)
          · cases h1
        · cases h1
      · cases h2
    · cases h
  · cases h

theorem import_fits {c : Configuration} {s : Bgp.Session} (hw : wanRejectB c s = true)
    (Uv : Array Route) (y : Route) : fitsOpt block Uv (Bgp.importRoute c s y) = true := by
  unfold fitsOpt
  split
  · rename_i z hz
    unfold fitsB
    have hn := (importRoute_network hz).1
    by_cases hd : y.network = dst
    · exfalso
      obtain ⟨pol, name, l, fs, hpol, hst, hl, hp⟩ := wanRejectB_spec hw
      exact importRoute_reject_first hpol hst hl (hd ▸ hp) hz
    · simp [block, hn, hd]
  · rfl

theorem blockCheck_menu {N : Network} {r : Router} {Uf : Nat → Array Route}
    {menu : Nat → Ip → Array Route} (h : N.blockRouterCheck block Uf emptyMenu r = true)
    (hext : ∀ e ∈ r.externalPeers, wanRejectB r.config e.2 = true) :
    N.blockRouterCheck block Uf menu r = true := by
  simp only [Network.blockRouterCheck, bgpBlockB, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, ⟨⟨⟨h9, h10⟩, _⟩, h12⟩⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, ⟨⟨⟨h9, h10⟩, ?_⟩, h12⟩⟩
  simp only [Array.all_eq_true']
  intro e he y _
  exact import_fits (hext e he) _ _

/-! ## The invariant -/

/-- An update succeeds. -/
theorem update_step (hN : allChecks N Ut = true) (v : Fin N.size) (Y : Fin N.size → RouterState)
    {x : Input} (hx : Open N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st ∧ N.system.update v Y x = st :=
  update_ok N (checks hN).1 v Y x (open_nextHop hx)

/-- **Updates keep the invariant.** -/
theorem inv_update (hN : allChecks N Ut = true) (v : Fin N.size) (Y : Fin N.size → RouterState)
    {x : Input} (hx : Open N v x) (hY : ∀ w, Inv N Ut w (Y w)) :
    Inv N Ut v (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step hN v Y hx
  rw [heq]
  have hf := facts hN v
  have h := step_block (menu := fun _ ip => (x.filter (·.1 == ip)).map (·.2)) hst
    (blockCheck_menu hf.block hf.wan) (keeps_states hY _)
    (fun a ha _ => Array.mem_map.mpr ⟨a, Array.mem_filter.mpr ⟨ha, by simp⟩, rfl⟩)
    (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _)
  rw [hf.index] at h
  exact h

/-! ## The main RIB: every update resolves the neighbors -/

/-- What an update puts in the main RIB: the base routes, and BGP routes, whose distance is not
0. -/
theorem main_parts (hN : allChecks N Ut = true) (v : Fin N.size) (Y : Fin N.size → RouterState)
    {x : Input} {st : RouterState} (hst : N.routers[v].step N.routers (N.states Y) x = .ok st) :
    ∃ rs, st.main = mainRib rs ∧ (∀ c ∈ N.routers[v].base, c ∈ rs) ∧
      ∀ y ∈ rs, y.nonRouting = false → y.admin = 0 → y ∈ N.routers[v].base := by
  have hf := facts hN v
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts hst
  have hstat' : stat = #[] := by
    unfold Router.activeStatics at hstat
    rw [hf.statics] at hstat
    simp [Router.collect, pure, Except.pure] at hstat
    first | exact hstat | exact hstat.symm
  have hgens' : gens = #[] := by
    unfold Router.generated at hgens
    rw [hf.generated] at hgens
    simp [pure, Except.pure] at hgens
    first | exact hgens | exact hgens.symm
  have hospf' : ospfRes.2.2.2.2 = #[] := by
    unfold Router.ospfStep at hospf
    rw [hf.ospf] at hospf
    simp [pure, Except.pure] at hospf
    rw [← hospf]
  have hisis' : isisRes.2.2 = #[] := by
    unfold Router.isisStep at hisis
    rw [hf.isis] at hisis
    simp [pure, Except.pure] at hisis
    rw [← hisis]
  obtain ⟨p, hp, hagg⟩ := hf.bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hadm := bgpCandidates_admin hc hf.keepsAdmin hf.ann hagg (m := 1) hf.extAdmin hf.linkAdmin
  refine ⟨_, hmain, fun c hcb => ?_, fun y hy hnr ha => ?_⟩
  · simp only [Array.mem_append, hcb, true_or]
  · rw [hstat', hgens', hospf', hisis', hp] at hy
    simp only [Array.append_empty, Array.mem_append] at hy
    rcases hy with hy | hy
    · exact hy
    · exfalso
      have hy := (Array.mem_filter.mp hy).1
      have hsel1 : st.bgp = _ := congrArg Prod.fst hsel
      have hsel2 : st.bgpBest = _ := congrArg Prod.snd hsel
      have hyc : y ∈ cands := by
        rcases mem_exposed hy with hy | hy
        · rw [hsel1] at hy
          exact mem_selectBgp (Or.inl hy)
        · rw [hsel2] at hy
          exact mem_selectBgp (Or.inr hy)
      have := hadm y hyc hnr
      omega

/-- **The CB-roots `nh`**: after any update, a router's main RIB resolves its neighbors and holds
its connected route for the destination, if it has one. -/
theorem nh_update (hN : allChecks N Ut = true) (v : Fin N.size) (Y : Fin N.size → RouterState)
    {x : Input} (hx : Open N v x) : Q N Ut v .nh (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step hN v Y hx
  rw [heq]
  obtain ⟨rs, hmain, hbase, hadm0⟩ := main_parts hN v Y hst
  have hf := facts hN v
  have key : ∀ c ∈ N.routers[v].base, c.admin = 0 → c.metric = 0 →
      ∃ y ∈ mainRib rs, y.network = c.network ∧ y ∈ N.routers[v].base := by
    intro c hc ha hm
    have hcf : c ∈ rs.filter (fun r => !r.nonRouting) :=
      Array.mem_filter.mpr ⟨hbase c hc, by simp [hf.baseRouting c hc]⟩
    obtain ⟨y, hy, hyn, hpref⟩ := bestBy_least (key := Rib.mainPreference) hcf
    have hyf := Array.mem_filter.mp (mem_bestBy hy)
    have hya : y.admin = 0 := by
      simp only [Rib.morePreferred, Rib.mainPreference, ha, hm, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, Bool.and_eq_false_imp, beq_iff_eq] at hpref
      omega
    exact ⟨y, hy, hyn, hadm0 y hyf.1 (by simpa using hyf.2) hya⟩
  refine ⟨fun l hl => ?_, fun c hc hd ha hm => ?_⟩
  · obtain ⟨_, c, hc, ha, hm, hnet⟩ := hf.links l hl
    obtain ⟨y, hy, hyn, hyb⟩ := key c hc ha hm
    rw [hmain]
    exact resolvable_mainRib hy (hf.baseForwarding y hyb) (by decide) (hyn.trans hnet)
  · obtain ⟨y, hy, hyn, hyb⟩ := key c hc ha hm
    exact ⟨y, hmain ▸ hy, hyb, hyn.trans hd⟩


/-! ## Selecting a route for the destination -/

/-- The candidates for the destination are BGP routes. -/
theorem cands_protocol {r : Router} {i : Nat} (hf : RouterFacts N Ut i r) {p : BgpProcess}
    (hp : r.bgp = some p)
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates N.routers p X old oldMain input = .ok cands)
    {y : Route} (hy : y ∈ cands) : y.protocol = .bgp ∨ y.protocol = .ibgp := by
  rcases bgpCandidates_from h hy with ⟨_, _, _, _, h⟩ | ⟨a, ha, _⟩ | ⟨_, _, _, _, _, _, _, _, h⟩ |
      ⟨_, _, _, _, h⟩ | ⟨ys, hys, hy⟩
  · exact Or.inl (redistribute_protocol h)
  · rw [hf.ann] at ha; simp at ha
  · exact importRoute_protocol h
  · exact importRoute_protocol h
  · obtain ⟨p', hp', hagg⟩ := hf.bgp
    obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy
    rw [hp] at hp'
    cases hp'
    rw [hagg] at ha
    simp at ha

/-- **A router that has a candidate for the destination selects a route of `G` for it.** -/
theorem route_update (hN : allChecks N Ut = true) (v : Fin N.size) (Y : Fin N.size → RouterState)
    {x : Input} (hx : Open N v x) (hY : ∀ w, Inv N Ut w (Y w))
    (hc : ∀ p cands, N.routers[v].bgp = some p →
      N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) x =
        .ok cands → ∃ c ∈ cands, c.network = dst) :
    Q N Ut v .route (N.system.update v Y x) := by
  have hinv := inv_update hN v Y hx hY
  obtain ⟨st, hst, heq⟩ := update_step hN v Y hx
  rw [heq] at hinv ⊢
  have hf := facts hN v
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [hf.index, states_fin] at hbgp
  obtain ⟨p, hp, _⟩ := hf.bgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hsel2 : st.bgpBest = _ := congrArg Prod.snd hsel
  obtain ⟨c, hcm, hcn⟩ := hc p cands hp hcands
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hcm
  rw [← hsel2] at hb
  have hbd : b.network = dst := hbn.trans hcn
  have hbU : b ∈ U Ut v.val := (Every.ofKeeps hinv).2.2.1 b hb (by simp [InBlock, block, hbd])
  have hbc : b ∈ cands := mem_selectBgp (Or.inr (hsel2 ▸ hb))
  refine ⟨b, hb, Array.mem_filter.mpr ⟨hbU, ?_⟩⟩
  rcases cands_protocol hf hp hcands hbc with h | h <;> simp [hbd, h]


/-! ## The CB-edges -/

theorem mem_cbEdges {e : Edge N.size Idx} (he : e ∈ cbEdges N Ut) :
    ∃ v : Fin N.size, ∃ l ∈ N.routers[v].bgpLinks, ∃ h : l.sender < N.size,
      linkOk N Ut N.routers[v] l = true ∧ l.sender ≠ v.val ∧
      e = { src := ⟨l.sender, h⟩, prem := .route, dst := v, own := [.nh], concl := .route } := by
  simp only [cbEdges, edgesOf, List.mem_flatMap, List.mem_filterMap, List.mem_filter,
    Array.mem_toList_iff] at he
  obtain ⟨v, _, l, ⟨hl, hok⟩, hmk⟩ := he
  unfold mkEdge at hmk
  split at hmk
  · rename_i h
    cases hmk
    exact ⟨v, l, hl, h.1, hok, h.2, rfl⟩
  · cases hmk

theorem edge_ne {e : Edge N.size Idx} (he : e ∈ cbEdges N Ut) : e.src ≠ e.dst := by
  obtain ⟨v, l, _, h, _, hne, rfl⟩ := mem_cbEdges he
  intro heq
  exact hne (congrArg Fin.val heq)

theorem linkOk_spec {r : Router} {l : BgpLink} (h : linkOk N Ut r l = true) :
    ∃ k, N.routers[l.sender]? = some k ∧ (∃ p, k.bgp = some p) ∧
      l.session.reverse.additionalPaths = false ∧ l.session.reverse.advertiseInactive = true ∧
      ∀ r0 ∈ G Ut l.sender, ∃ e z, Bgp.exportRoute k.config l.session.reverse r0 = .ok (some e) ∧
        Bgp.importRoute r.config l.session e = .ok (some z) ∧ z.nextHop = .ip l.session.remoteIp := by
  unfold linkOk at h
  split at h
  · rename_i k hk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at h
    obtain ⟨⟨⟨hb, hadd⟩, hai⟩, hall⟩ := h
    refine ⟨k, hk, Option.isSome_iff_exists.mp hb, hadd, hai, fun r0 hr0 => ?_⟩
    have := hall r0 hr0
    split at this
    · rename_i e he
      split at this
      · rename_i z hz
        exact ⟨e, z, he, hz, of_decide_eq_true this⟩
      · cases this
    · cases this
  · cases h

/-- **The CB-edges**: over a link where every route of `G` gets through, a router whose neighbor
selects a route of `G` and whose main RIB resolves its neighbors selects a route of `G`. -/
theorem edge_update (hN : allChecks N Ut = true) {e : Edge N.size Idx} (he : e ∈ cbEdges N Ut)
    (Y : Fin N.size → RouterState) {x : Input} (hx : Open N e.dst x)
    (hY : ∀ w, Inv N Ut w (Y w)) (hsrc : Q N Ut e.src e.prem (Y e.src))
    (hown : ∀ j ∈ e.own, Q N Ut e.dst j (Y e.dst)) :
    Q N Ut e.dst e.concl (N.system.update e.dst Y x) := by
  obtain ⟨v, l, hl, hlt, hok, _, rfl⟩ := mem_cbEdges he
  have hnh : Q N Ut v .nh (Y v) := hown .nh (by simp)
  obtain ⟨r0, hr0, hr0G⟩ := hsrc
  obtain ⟨k, hk, ⟨pk, hpk⟩, hadd, hai, hall⟩ := linkOk_spec hok
  obtain ⟨e', z, he', hz, hznh⟩ := hall r0 hr0G
  refine route_update hN v Y hx hY fun p cands hp hcands => ?_
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hstate : N.states Y l.sender = Y ⟨l.sender, hlt⟩ := states_fin Y ⟨l.sender, hlt⟩
  rw [hstate] at hxs
  have he'm := exports_mem_inactive hxs hpk hadd hai hr0 he'
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp [hnh.1 l hl]
  rw [← hstate] at hxs
  obtain ⟨y, hy, hkey⟩ := (bgpCandidates_mem hcands).2 l hl k hk xs hxs e' he'm z hz hres
  refine ⟨y, hy, ?_⟩
  have hyz : y.network = z.network := congrArg Prod.fst hkey
  have hr0d : r0.network = dst := by
    have := (Array.mem_filter.mp hr0G).2
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  rw [hyz, (importRoute_network hz).1, (exportRoute_network he').1, hr0d]


/-! ## The CB-root of `edge0_0` -/

theorem originCheck_spec {r : Router} (h : originCheck r = true) :
    (∃ c ∈ r.base, c.network = dst ∧ c.admin = 0 ∧ c.metric = 0) ∧
    ∀ y ∈ r.base, y.network = dst → ∃ p, r.bgp = some p ∧
      ∃ name mech, (name, mech) ∈ bgpOrigination r.config p ∧ ∃ pol,
        name.bind r.config.routingPolicies.find? = some pol ∧ ∃ z,
          Bgp.redistribute r.config p pol mech y = .ok (some z) ∧ z.network = dst := by
  simp only [originCheck, Bool.and_eq_true, Array.any_eq_true', Array.all_eq_true',
    beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨_, c, hc, ⟨hcd, hca⟩, hcm⟩, hall⟩ := h
  refine ⟨⟨c, hc, hcd, hca, hcm⟩, fun y hy hyd => ?_⟩
  rcases hall y hy with h | h
  · exact absurd hyd h
  · split at h
    · rename_i p hp
      simp only [List.any_eq_true] at h
      obtain ⟨⟨name, mech⟩, hnm, h⟩ := h
      refine ⟨p, hp, name, mech, hnm, ?_⟩
      simp only [] at h
      split at h
      · rename_i pol hpol
        refine ⟨pol, hpol, ?_⟩
        split at h
        · rename_i z hz
          exact ⟨z, hz, by simpa using h⟩
        · cases h
      · cases h
    · cases h

/-- **The CB-root `route` of `edge0_0`**: once its main RIB holds its connected route for the
destination, `edge0_0` originates it and selects a route of `G` for it. -/
theorem root_update (hN : allChecks N Ut = true) (hlt : e00 < N.size) (Y : Fin N.size → RouterState)
    {x : Input} (hx : Open N ⟨e00, hlt⟩ x) (hY : ∀ w, Inv N Ut w (Y w))
    (hown : Q N Ut ⟨e00, hlt⟩ .nh (Y ⟨e00, hlt⟩)) :
    Q N Ut ⟨e00, hlt⟩ .route (N.system.update ⟨e00, hlt⟩ Y x) := by
  have hget : N.routers.getD e00 default = N.routers[(⟨e00, hlt⟩ : Fin N.size)] := by
    simp [Array.getD, hlt]
  have ho := originCheck_spec ((checks hN).2.2.2.1)
  rw [hget] at ho
  refine route_update hN _ Y hx hY fun p cands hp hcands => ?_
  obtain ⟨⟨c, hc, hcd, hca, hcm⟩, hall⟩ := ho
  obtain ⟨y, hy, hyb, hyd⟩ := hown.2 c hc hcd hca hcm
  obtain ⟨p', hp', name, mech, hnm, pol, hpol, z, hz, hzd⟩ := hall y hyb hyd
  rw [hp] at hp'
  cases hp'
  unfold Router.bgpCandidates at hcands
  obtain ⟨originated, horig, h⟩ := bind_ok hcands
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hnm' : (name, mech) ∈ (if N.routers[(⟨e00, hlt⟩ : Fin N.size)].config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hnm'
  simp only [hpol] at hzs
  have hzo : z ∈ originated := by
    refine collect_mem horig hnm' (zs := zs) (by simpa only [hpol] using hzs) ?_
    exact collect_mem hzs (x := y) (zs := #[z]) (Array.mem_toList_iff.mpr hy)
      (by
        have hz' : Bgp.redistribute N.routers[e00].config p pol mech y = .ok (some z) := hz
        simp [hz']; rfl) (by simp)
  obtain ⟨w, hw, hwd⟩ := localBest_cover (p := p) hzo
  obtain ⟨y', hy', hkey⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hw) :
      w ∈ localBest p originated ++ _ ++ aggs)
  exact ⟨y', hy', (congrArg Prod.fst hkey).trans (hwd.trans hzd)⟩

end

end FatTree.Open.K12.Proof
