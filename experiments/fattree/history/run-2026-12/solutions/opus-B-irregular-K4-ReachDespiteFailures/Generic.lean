import LeanBatfishLib

/-!
# Generic facts about one router's update, for the CB-graph of `Solution`

Facts about the BGP routes for one prefix that a router's update produces, stated for any
network: what a router exports, which candidates its BGP RIB selects from, and when its best
path for the prefix is active in its main RIB.
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model Reasoning Policy

/-- The condition under which a router exports one of its best paths (part of
`Router.exportPairs`), for sessions without add-path or reflection. -/
def keepOk (k : Router) (ks : RouterState) (r : Route) : Prop :=
  (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) = true ∨
    (Rib.ofRoutes ks.main).isActive r = true

/-- A router sends, over a session without add-path, the export of each best path that it
keeps for export. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : keepOk k ks r) {e : Route}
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
    · rcases hkeep with hk | hk
      · simp only [Bool.and_eq_true] at hk
        simp [hk, he, bind, Except.bind, pure, Except.pure]
      · simp [hk, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- One step of `localBest`'s fold. -/
def localStep (p : BgpProcess) (acc : Array Route) (r : Route) : Array Route :=
  let mech := (r.bgp.map (·.originMechanism)).getD .learned
  match acc.findIdx? fun o => o.network == r.network &&
      (o.bgp.map (·.originMechanism)).getD .learned == mech with
  | none => acc.push r
  | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc

theorem localStep_keeps {p : BgpProcess} {acc : Array Route} {r : Route} :
    (∃ z ∈ localStep p acc r, z.network = r.network) ∧
    ∀ y ∈ acc, ∃ z ∈ localStep p acc r, z.network = y.network := by
  unfold localStep
  dsimp only
  split
  · exact ⟨⟨r, Array.mem_push_self, rfl⟩, fun y hy => ⟨y, Array.mem_push_of_mem _ hy, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hget, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hget
    split
    · simp only [Array.set!, Array.setIfInBounds, hlt, ↓reduceDIte]
      refine ⟨⟨r, Array.mem_set hlt, rfl⟩, fun y hy => ?_⟩
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
      by_cases hij : i = j
      · subst hij
        exact ⟨r, Array.mem_set hlt, hget.1.symm⟩
      · refine ⟨acc[j], ?_, rfl⟩
        have : (acc.set i r hlt)[j]'(by simpa using hj) = acc[j] := by
          simp [Array.getElem_set, hij]
        rw [← this]
        exact Array.getElem_mem _
    · exact ⟨⟨acc[i], Array.getElem_mem hlt, hget.1⟩, fun y hy => ⟨y, hy, rfl⟩⟩

/-- `localBest` keeps a route of each network it is given one for. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {y : Route} (hy : y ∈ rs) :
    ∃ z ∈ localBest p rs, z.network = y.network := by
  have hdef : localBest p rs = rs.foldl (localStep p) #[] := rfl
  rw [hdef, ← Array.foldl_toList]
  have hy := Array.mem_toList_iff.mpr hy
  generalize rs.toList = l at hy
  suffices ∀ (l : List Route) (acc : Array Route), (y ∈ l ∨ ∃ z ∈ acc, z.network = y.network) →
      ∃ z ∈ l.foldl (localStep p) acc, z.network = y.network from this l #[] (Or.inl hy)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨z, hz, hzy⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr localStep_keeps.1
      · exact Or.inl h
    · obtain ⟨z', hz', h'⟩ := (localStep_keeps (p := p) (acc := acc) (r := a)).2 z hz
      exact Or.inr ⟨z', hz', h'.trans hzy⟩

/-! ## The setting: one prefix, menus, and the invariant -/

/-- The block of one prefix. -/
def blk (L : Prefix) (n : Prefix) : Bool := n == L

section
variable (N : Network) (U : Nat → Array Route) (L : Prefix) (m : Nat)

/-- The invariant: the routes for `L` are among the menu, and every route is usable for
forwarding. -/
def Inv (v : Fin N.size) (x : RouterState) : Prop := KeepsBlock (blk L) (U v.val) x ∧ AllFwd x

/-- The routes for `L` of the menu of `v` that a BGP RIB may select. -/
def good (v : Nat) : Array Route :=
  (U v).filter fun b => b.network == L && (b.nonRouting || decide (m ≤ b.admin))

/-- The routes for `L` of the menu of `v` that may win in the main RIB over BGP routes. -/
def conn (v : Nat) : Array Route :=
  (U v).filter fun b => b.network == L && !b.nonRouting && decide (b.admin < m)

/-- The router's best path for `L` is one of `good`, kept for export. -/
def HasQ (v : Fin N.size) (x : RouterState) : Prop :=
  ∃ b ∈ x.bgpBest, b.network = L ∧ b ∈ good U L m v.val ∧ keepOk N.routers[v] x b

/-- The router's main RIB has a route for `L` that it may originate in BGP. -/
def ConnQ (v : Fin N.size) (x : RouterState) : Prop :=
  ∃ x0 ∈ x.main, x0.network = L ∧ x0 ∈ conn U L m v.val

/-- The next hops the router's sessions use. -/
def readyIps (v : Fin N.size) : List Ip := N.routers[v].bgpLinks.toList.map (·.session.remoteIp)

/-- The next hops of the router's sessions resolve. -/
def ReadyQ (v : Fin N.size) (x : RouterState) : Prop :=
  ∀ ip ∈ readyIps N v, Bgp.resolvable (Rib.ofRoutes x.main) ip = true

end

/-! ## Checks on the network -/

/-- The checks on every router: updates do not fail and keep routes usable, the menus are
closed, and BGP distances are at least `m`. -/
def routerChecks (N : Network) (U : Nat → Array Route) (L : Prefix) (m : Nat) (v : Fin N.size) :
    Bool :=
  let r := N.routers[v]
  N.routerOkB r && fwdRouterB r && decide (r.index = v.val) &&
  N.blockRouterCheck (blk L) U (fun _ _ => #[]) r &&
  r.config.keepsAdmin && r.announcements.isEmpty && r.externalPeers.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.bgpLinks.all (fun l => decide (m ≤ Bgp.adminCost l.session.localEnd.process
    (learnedProto l.session))) &&
  -- A best path for `L` is kept for export: originated, or routing.
  (good U L m v.val).all (fun b =>
    (r.config.exportBgpFromBgpRib && (b.bgp.map (·.receivedFrom)) == some .self) ||
    (!b.nonRouting && r.base.all (outsideB (blk L) ·.network)))

section
variable {N : Network} {U : Nat → Array Route} {L : Prefix} {m : Nat}

theorem states_lt {Y : Fin N.size → RouterState} (v : Fin N.size) : N.states Y v.val = Y v := by
  simp [Network.states]

theorem states_inv {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U L w (Y w)) (k : Nat) :
    KeepsBlock (blk L) (U k) (N.states Y k) ∧ AllFwd (N.states Y k) := by
  unfold Network.states
  split
  · rename_i h; exact hY ⟨k, h⟩
  · exact ⟨keepsBlock_empty, by simp [AllFwd, Every, RouterState.routes]⟩

/-! ## What one update gives -/

theorem checks_parts {v : Fin N.size} (hc : routerChecks N U L m v = true) :
    N.routerOkB N.routers[v] = true ∧ fwdRouterB N.routers[v] = true ∧
    N.routers[v].index = v.val ∧
    N.blockRouterCheck (blk L) U (fun _ _ => #[]) N.routers[v] = true ∧
    N.routers[v].config.keepsAdmin = true ∧ N.routers[v].announcements = #[] ∧
    N.routers[v].externalPeers = #[] ∧
    (∃ p, N.routers[v].bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false) ∧
    (∀ l ∈ N.routers[v].bgpLinks, m ≤ Bgp.adminCost l.session.localEnd.process
      (learnedProto l.session)) ∧
    (∀ b ∈ good U L m v.val,
      (N.routers[v].config.exportBgpFromBgpRib && (b.bgp.map (·.receivedFrom)) == some .self) = true ∨
      (b.nonRouting = false ∧ N.routers[v].base.all (outsideB (blk L) ·.network) = true)) := by
  simp only [routerChecks, Bool.and_eq_true, decide_eq_true_eq, Array.isEmpty_iff,
    Array.all_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h11⟩ := hc
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, ?_⟩
  · split at h8
    · rename_i p hp
      simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at h8
      exact ⟨p, hp, h8.1, h8.2⟩
    · cases h8
  · intro b hb
    have := h11 b hb
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at this
    rcases this with h | h
    · left; simpa using h
    · right; exact ⟨h.1, Array.all_eq_true'.mpr h.2⟩

theorem exposed_best {st : Bgp.RibSettings} (h : st.multipath = false) (kept best : Array Route) :
    exposed st kept best = best := by
  unfold exposed; simp [h]

/-- An update: the invariant, and the best paths selected among the candidates. -/
theorem step_facts {v : Fin N.size} (hc : routerChecks N U L m v = true)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U L w (Y w)) {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st) :
    Inv N U L v st ∧ ∃ p cands, N.routers[v].bgp = some p ∧
      N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) #[] =
        .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
  obtain ⟨_, hfwd, hidx, hblock, -, -, -, ⟨p, hp, -, -⟩, -, -⟩ := checks_parts hc
  have hst := states_inv hY
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := step_block h hblock (by rw [hidx, states_lt]; exact (hY v).1) (by simp)
      (fun l _ => (hst _).1) (fun l _ => (hst _).1) (fun l _ => (hst _).1)
    rwa [hidx] at this
  · exact step_fwd h hfwd (fun k => (hst k).2) (by simp)
  · obtain ⟨_, _, _, _, _, _, hbgp, -⟩ := step_parts h
    rw [hidx, states_lt] at hbgp
    obtain ⟨cands, hcands, heq⟩ := Router.bgpStep_cands hp hbgp
    refine ⟨p, cands, hp, hcands, ?_⟩
    rw [← heq]

/-- The best paths that are routing routes have at least distance `m`. -/
theorem best_admin {v : Fin N.size} (hc : routerChecks N U L m v = true)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U L w (Y w)) {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st) :
    ∀ y ∈ st.bgpBest, y.nonRouting = false → m ≤ y.admin := by
  obtain ⟨_, _, _, _, hka, hann, hext, ⟨p, hp, hagg, -⟩, hlinks, -⟩ := checks_parts hc
  obtain ⟨-, p', cands, hp', hcands, hbest⟩ := step_facts hc hY h
  rw [hp] at hp'; cases hp'
  intro y hy hnr
  rw [hbest] at hy
  exact bgpCandidates_admin hcands hka hann hagg (fun e he => by rw [hext] at he; simp at he)
    hlinks y (mem_selectBgp (Or.inr hy)) hnr

theorem good_of_best {v : Fin N.size} (hc : routerChecks N U L m v = true)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U L w (Y w)) {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st) :
    ∀ y ∈ st.bgpBest, y.network = L → y ∈ good U L m v.val := by
  obtain ⟨hinv, -⟩ := step_facts hc hY h
  have hadm := best_admin hc hY h
  intro y hy hyL
  refine Array.mem_filter.mpr ⟨(Every.ofKeeps hinv.1).2.2.1 y hy (by simp [InBlock, blk, hyL]), ?_⟩
  cases hnr : y.nonRouting
  · simp [hyL, hadm y hy hnr]
  · simp [hyL]

/-- **A candidate for `L` gives a best path for `L` that is kept for export.** -/
theorem has_of_cand {v : Fin N.size} (hc : routerChecks N U L m v = true)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U L w (Y w)) {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st)
    (hcand : ∀ p cands, N.routers[v].bgp = some p →
      N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) #[] =
        .ok cands → ∃ c ∈ cands, c.network = L) :
    HasQ N U L m v st := by
  obtain ⟨hinv, p, cands, hp, hcands, hbest⟩ := step_facts hc hY h
  obtain ⟨_, _, hidx, hblock, -, -, -, ⟨p', hp', -, hmp⟩, -, hkeep⟩ := checks_parts hc
  rw [hp] at hp'; cases hp'
  obtain ⟨c, hc', hcL⟩ := hcand p cands hp hcands
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hc'
  rw [← hbest] at hb
  have hbL : b.network = L := hbn.trans hcL
  have hgood := good_of_best hc hY h
  rcases hkeep b (hgood b hb hbL) with hself | ⟨hnr, hbase⟩
  · exact ⟨b, hb, hbL, hgood b hb hbL, Or.inl hself⟩
  · have hst := states_inv hY
    obtain ⟨others, hout, hmain⟩ := step_main_block h hblock hbase
      (by rw [hidx, states_lt]; exact (hY v).1) (fun l _ => (hst _).1) (fun l _ => (hst _).1)
    rw [hp] at hmain
    simp only at hmain
    rw [exposed_best hmp] at hmain
    obtain ⟨y, hy, hyL⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
      ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩), hbL, hnr⟩
    rcases Array.mem_append.mp (mem_mainRib hy) with hyo | hyb
    · exact absurd (show blk L y.network = true by simp [blk, hyL]) (hout y hyo)
    · obtain ⟨hyb, -⟩ := Array.mem_filter.mp hyb
      refine ⟨y, hyb, hyL, hgood y hyb hyL, Or.inr ?_⟩
      rw [hmain]
      exact isActive_mainRib hy


/-! ## CB-edges: a best path for `L` crosses a session -/

/-- The check of a CB-edge from `u` to `v`: `v` has a session from `u` without add-path, and
every route of `good u`, exported to `v` and imported by it, gives a route for `L` whose next hop
is one of `v`'s sessions'. -/
def edgeOkB (N : Network) (U : Nat → Array Route) (L : Prefix) (m : Nat) (u v : Fin N.size) :
    Bool :=
  match N.routers[v].bgpLinks.find? (·.sender == u.val) with
  | none => false
  | some l => !l.session.reverse.additionalPaths && N.routers[u].bgp.isSome &&
      (good U L m u.val).all fun b =>
        match Bgp.exportRoute N.routers[u].config l.session.reverse b with
        | .ok (some e) => match Bgp.importRoute N.routers[v].config l.session e with
          | .ok (some z) => z.network == L && (match z.nextHop with
              | .ip ip => (readyIps N v).contains ip
              | _ => true)
          | _ => false
        | _ => false

theorem cand_of_edge {u v : Fin N.size} (he : edgeOkB N U L m u v = true)
    {Y : Fin N.size → RouterState} (hu : HasQ N U L m u (Y u)) (hv : ReadyQ N v (Y v))
    {p : BgpProcess} {cands : Array Route}
    (hcands : N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) #[] = .ok cands) :
    ∃ c ∈ cands, c.network = L := by
  unfold edgeOkB at he
  split at he
  · cases he
  rename_i l hl
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true',
    Option.isSome_iff_exists] at he
  obtain ⟨⟨hap, pu, hpu⟩, hall⟩ := he
  have hlm : l ∈ N.routers[v].bgpLinks := Array.mem_of_find?_eq_some hl
  have hsender : l.sender = u.val := by simpa using Array.find?_some hl
  have hk : N.routers[l.sender]? = some N.routers[u] := by simp [hsender]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hlm hk
  rw [hsender, states_lt] at hxs
  obtain ⟨b, hb, hbL, hbg, hkeep⟩ := hu
  have hcb := hall b hbg
  split at hcb
  · rename_i e hexp
    split at hcb
    · rename_i z himp
      simp only [Bool.and_eq_true, beq_iff_eq] at hcb
      obtain ⟨hzL, hnh⟩ := hcb
      have hex := exports_mem' hxs hpu hap hb hkeep hexp
      have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
        unfold resolvedIn
        split
        · rename_i ip hip
          rw [hip] at hnh
          simp only [List.contains_iff_mem] at hnh
          simp [hv ip hnh]
        · rfl
      obtain ⟨y, hy, hyz⟩ := (bgpCandidates_mem hcands).2 l hlm _ (by rw [hk]) xs
        (by rw [hsender, states_lt]; exact hxs) e hex z himp hres
      exact ⟨y, hy, (congrArg Prod.fst hyz).trans hzL⟩
    · cases hcb
  · cases hcb


/-! ## CB-roots -/

/-- Each next hop of `v`'s sessions is in the prefix of one of its routing base routes. -/
def readyOkB (N : Network) (v : Fin N.size) : Bool :=
  (readyIps N v).all fun ip => N.routers[v].base.any fun c =>
    !c.nonRouting && (List.finRange 33).any fun len => c.network == Prefix.make ip len

/-- The base routes of a router are offered to its main RIB after an update. -/
theorem base_mainRib {v : Fin N.size} (hc : routerChecks N U L m v = true)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U L w (Y w)) {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st) {c : Route}
    (hcb : c ∈ N.routers[v].base) (hnr : c.nonRouting = false) :
    ∃ y ∈ st.main, y.network = c.network ∧
      Rib.morePreferred (Rib.mainPreference c) (Rib.mainPreference y) = false ∧
      y.nonRouting = false ∧ y.nonForwarding = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  have hfwd := (AllFwd.tables (step_facts hc hY h).1.2).1
  have key : ∀ rs : Array Route, c ∈ rs → (∀ y ∈ mainRib rs, y.nonForwarding = false) →
      ∃ y ∈ mainRib rs, y.network = c.network ∧
        Rib.morePreferred (Rib.mainPreference c) (Rib.mainPreference y) = false ∧
        y.nonRouting = false ∧ y.nonForwarding = false := by
    intro rs hc hf
    obtain ⟨y, hy, hyn, hyp⟩ := bestBy_least (key := Rib.mainPreference)
      (Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩ : c ∈ rs.filter (!·.nonRouting))
    have hynr : y.nonRouting = false := by
      have := (Array.mem_filter.mp (mem_dedup hy)).1
      simpa using (Array.mem_filter.mp this).2
    exact ⟨y, hy, hyn, hyp, hynr, hf y hy⟩
  rw [hmain] at hfwd ⊢
  refine key _ ?_ hfwd
  exact Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hcb))))


theorem ready_root {v : Fin N.size} (hc : routerChecks N U L m v = true) (hr : readyOkB N v = true)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U L w (Y w)) {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : ReadyQ N v st := by
  intro ip hip
  have h1 := List.all_eq_true.mp hr ip hip
  simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    beq_iff_eq] at h1
  obtain ⟨c, hcb, hnr, len, -, hlen⟩ := h1
  obtain ⟨y, hy, hyn, -, -, hyf⟩ := base_mainRib hc hY h hcb hnr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  rw [hmain] at hy ⊢
  exact resolvable_mainRib hy hyf len.isLt (by rw [hyn, hlen])

/-- `v` has a routing base route for `L` with a distance below `m`. -/
def connOkB (N : Network) (L : Prefix) (m : Nat) (v : Fin N.size) : Bool :=
  N.routers[v].base.any fun c => c.network == L && !c.nonRouting && decide (c.admin < m)

theorem conn_root {v : Fin N.size} (hc : routerChecks N U L m v = true)
    (hk : connOkB N L m v = true)
    {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N U L w (Y w)) {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : ConnQ N U L m v st := by
  simp only [connOkB, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    decide_eq_true_eq] at hk
  obtain ⟨c, hcb, ⟨hcL, hnr⟩, hadm⟩ := hk
  obtain ⟨y, hy, hyn, hyp, hynr, -⟩ := base_mainRib hc hY h hcb hnr
  have hyL : y.network = L := hyn.trans hcL
  refine ⟨y, hy, hyL, Array.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact (Every.ofKeeps (step_facts hc hY h).1.1).1 y hy (by simp [InBlock, blk, hyL])
  · have : ¬ c.admin < y.admin := by
      intro hlt; simp [Rib.morePreferred, Rib.mainPreference, hlt] at hyp
    simp only [hyL, beq_self_eq_true, hynr, Bool.not_false, Bool.and_self, Bool.true_and,
      decide_eq_true_eq]
    omega

/-- Every route of `conn v` is originated in BGP, for `L`. -/
def originOkB (N : Network) (U : Nat → Array Route) (L : Prefix) (m : Nat) (v : Fin N.size) :
    Bool :=
  match N.routers[v].bgp with
  | some p => (conn U L m v.val).all fun x0 =>
      (bgpOrigination N.routers[v].config p).any fun (name, mech) =>
        match name.bind N.routers[v].config.routingPolicies.find? with
        | some pol => match Bgp.redistribute N.routers[v].config p pol mech x0 with
          | .ok (some y) => y.network == L
          | _ => false
        | none => false
  | none => false

theorem cand_of_origin {v : Fin N.size} (hk : originOkB N U L m v = true)
    {Y : Fin N.size → RouterState} (hconn : ConnQ N U L m v (Y v))
    {p : BgpProcess} (hp : N.routers[v].bgp = some p) {cands : Array Route}
    (hcands : N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) #[] = .ok cands) :
    ∃ c ∈ cands, c.network = L := by
  obtain ⟨x0, hx0, -, hx0c⟩ := hconn
  unfold originOkB at hk
  rw [hp] at hk
  simp only [Array.all_eq_true', List.any_eq_true] at hk
  obtain ⟨⟨name, mech⟩, hmem, hok⟩ := hk x0 hx0c
  split at hok
  · rename_i pol hpol
    simp only at hpol
    split at hok
    · rename_i y hred
      simp only [beq_iff_eq] at hok
      simp only at hred
      unfold Router.bgpCandidates at hcands
      obtain ⟨originated, horig, hcands⟩ := bind_ok hcands
      obtain ⟨_, _, hcands⟩ := bind_ok hcands
      obtain ⟨_, _, hcands⟩ := bind_ok hcands
      obtain ⟨_, _, hcands⟩ := bind_ok hcands
      obtain ⟨_, _, hcands⟩ := bind_ok hcands
      simp only [pure, Except.pure, Except.ok.injEq] at hcands
      subst hcands
      have hmem' : (name, mech) ∈ (if N.routers[v].config.exportBgpFromBgpRib then
          [(p.redistributionPolicy, OriginMechanism.redistribute),
            (p.independentNetworkPolicy, .network)]
          else [(p.redistributionPolicy, .redistribute)]) := hmem
      obtain ⟨zs, hzs⟩ := collect_each horig hmem'
      have hy : y ∈ originated := by
        refine collect_mem horig hmem' hzs ?_
        simp only [hpol] at hzs
        exact collect_mem hzs (x := x0) (zs := #[y]) (Array.mem_toList_iff.mpr hx0)
          (by rw [show Bgp.redistribute _ p pol mech x0 = .ok (some y) from hred]; rfl) (by simp)
      obtain ⟨z, hz, hzn⟩ := localBest_network (p := p) hy
      obtain ⟨c, hc, hcz⟩ := evictSameSource_source
        (Array.mem_append_left _ (Array.mem_append_left _ hz))
      exact ⟨c, hc, ((congrArg Prod.fst hcz).trans hzn).trans hok⟩
    · cases hok
  · cases hok


theorem edgeOkB_link {u v : Fin N.size} (he : edgeOkB N U L m u v = true) :
    ∃ l ∈ N.routers[v].bgpLinks, l.sender = u.val := by
  unfold edgeOkB at he
  split at he
  · cases he
  · rename_i l hl
    exact ⟨l, Array.mem_of_find?_eq_some hl, by simpa using Array.find?_some hl⟩

end

end FatTreeTrial
