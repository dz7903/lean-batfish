import experiments.fattree.runs.trial.Defs

/-!
# The CB-graph of the destination, for any network that passes the checks

`routerCheck` on every router gives the verification conditions of a `SystemCBGraph`:

* invariant: every router keeps the destination's block in its routes of `U`
  (`KeepsBlock`, by `step_block`), and every route is usable for forwarding (`AllFwd`);
* `conn`: the next hops of the routes of `U` resolve in the main RIB (a root at each router);
* `orig`: the origin holds its connected route for the destination in its main RIB (a root);
* `sel`: the router selects a BGP route for the destination that it sends on (a root at the
  origin, and an edge over each link on which what the source sends is imported).
-/

namespace FatTree.Irregular.K20.Sol

open LeanBatfish LeanBatfish.Model FatTree LeanBatfish.Theory IndexedCBGraph Reasoning

/-! ## Generic facts -/

theorem fold_keeps (f : Array Route → Route → Array Route)
    (h1 : ∀ acc r net, (∃ y ∈ acc, y.network = net) → ∃ y ∈ f acc r, y.network = net)
    (h2 : ∀ acc r, ∃ y ∈ f acc r, y.network = r.network) :
    ∀ (l : List Route) (init : Array Route),
      (∀ net, (∃ y ∈ init, y.network = net) → ∃ y ∈ l.foldl f init, y.network = net) ∧
      ∀ x ∈ l, ∃ y ∈ l.foldl f init, y.network = x.network := by
  intro l
  induction l with
  | nil => intro init; exact ⟨fun _ h => h, fun _ h => absurd h List.not_mem_nil⟩
  | cons a as ih =>
    intro init
    simp only [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := ih (f init a)
    refine ⟨fun net h => ih1 net (h1 init a net h), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ih1 _ (h2 init x)
    · exact ih2 x hx

theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine (fold_keeps _ ?_ ?_ rs.toList #[]).2 x (Array.mem_toList_iff.mpr hx)
  · intro acc r net ⟨y, hy, hn⟩
    dsimp only
    split
    · exact ⟨y, Array.mem_push_of_mem _ hy, hn⟩
    · rename_i i hf
      obtain ⟨hi, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      split
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hy
        rw [Array.set!_eq_setIfInBounds]
        by_cases hji : j = i
        · subst hji
          exact ⟨r, Array.mem_setIfInBounds hj, by rw [← hn, ← hpi.1]⟩
        · refine ⟨acc[j], ?_, hn⟩
          have : (acc.setIfInBounds i r)[j]'(by simpa using hj) = acc[j] := by
            exact Array.getElem_setIfInBounds_ne hj (Ne.symm hji)
          rw [← this]; exact Array.getElem_mem _
      · exact ⟨y, hy, hn⟩
  · intro acc r
    dsimp only
    split
    · exact ⟨r, Array.mem_push_self, rfl⟩
    · rename_i i hf
      obtain ⟨hi, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hpi
      split
      · rw [Array.set!_eq_setIfInBounds]
        exact ⟨r, Array.mem_setIfInBounds hi, rfl⟩
      · exact ⟨acc[i]!, by rw [getElem!_pos acc i hi]; exact Array.getElem_mem _,
          by rw [getElem!_pos acc i hi]; exact hpi.1⟩

/-- A router sends, over a session without add-path, the export of each best path it keeps
for export: active in its main RIB, or originated by itself when it exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self)) {e : Route}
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
    · rcases hkeep with hact | ⟨hexp, hself⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [hexp, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- A route the router redistributes, by one of its origination policies, from a route of its
old main RIB, gives a candidate of its BGP RIB for the same network. -/
theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy} {x y : Route}
    (hpol : (name, mech) ∈ bgpOrigination r.config p)
    (hfind : name.bind r.config.routingPolicies.find? = some pol) (hx : x ∈ old.main)
    (hy : Bgp.redistribute r.config p pol mech x = .ok (some y)) :
    ∃ c ∈ cands, c.network = y.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨zs, hzs⟩ := collect_each horig hpol
  simp only [hfind] at hzs
  have hyz : y ∈ zs := collect_mem hzs (Array.mem_toList_iff.mpr hx) (zs := #[y])
    (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  have hyo : y ∈ originated := collect_mem horig hpol (by simp only [hfind]; exact hzs) hyz
  obtain ⟨z, hz, hzn⟩ := localBest_network (p := p) hyo
  obtain ⟨c, hc, hck⟩ := evictSameSource_source
    (Array.mem_append_left (aggs) (Array.mem_append_left (Array.filter _ _) hz))
  exact ⟨c, hc, by rw [← hzn]; exact congrArg Prod.fst hck⟩

/-! ## The checks -/

section
variable {N : Network} {U : Nat → Array Route} (hc : ∀ i : Fin N.size, routerCheck N U i = true)
include hc

theorem rc_parts (i : Fin N.size) :
    N.routers[i].index = i.val ∧ N.blockRouterCheck blk U menu0 N.routers[i] = true ∧
    fwdRouterB N.routers[i] = true ∧ N.routerOkB N.routers[i] = true ∧
    (∀ x ∈ U i, blk x.network = true → vfB N i x = true) ∧
    (∀ x ∈ U i, nhOk N.routers[i] x = true) ∧
    (∃ p, N.routers[i].bgp = some p ∧ (Bgp.ribSettings p).multipath = false) := by
  have h := hc i
  unfold routerCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, _⟩ := h
  refine ⟨h1, h2, h3, h4, fun x hx hb => ?_, h6, ?_⟩
  · rcases h5 x hx with h | h
    · rw [hb] at h; cases h
    · exact h
  · split at h7
    · rename_i p hp; exact ⟨p, hp, by simpa using h7⟩
    · cases h7

theorem rc_other (i : Fin N.size) (ho : isOrigin N.routers[i] = false) :
    N.routers[i].base.all (outsideB blk ·.network) = true ∧
    ∀ y ∈ U i, blk y.network = true → y.nonRouting = false ∧ y.bgp.isSome = true := by
  have h := hc i
  unfold routerCheck at h
  simp only [ho, Bool.and_eq_true, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, h8, h9⟩ := h
  refine ⟨h8, fun y hy hb => ?_⟩
  simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at h9
  rcases h9 y hy with h | h
  · rw [hb] at h; cases h
  · simpa using h

theorem rc_origin (i : Fin N.size) (ho : isOrigin N.routers[i] = true) :
    N.routers[i].conditionalStatics = #[] ∧ N.routers[i].vrf.generatedRoutes = #[] ∧
    N.routers[i].ospf = none ∧ N.routers[i].isis = none ∧
    N.routers[i].config.exportBgpFromBgpRib = true ∧ N.routers[i].config.keepsAdmin = true ∧
    N.routers[i].announcements = #[] ∧ N.routers[i].externalPeers = #[] ∧
    (N.routers[i].base.filter (blk ·.network)).size = 1 ∧
    (∀ p, N.routers[i].bgp = some p → p.aggregates = #[] ∧
      (∀ l ∈ N.routers[i].bgpLinks,
        20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) ∧
      ∀ c ∈ N.routers[i].base, blk c.network = true → c.nonRouting = false ∧ c.admin < 20 ∧
        ∃ name mech pol y, (name, mech) ∈ bgpOrigination N.routers[i].config p ∧
          name.bind N.routers[i].config.routingPolicies.find? = some pol ∧
          Bgp.redistribute N.routers[i].config p pol mech c = .ok (some y) ∧
          blk y.network = true) ∧
    ∀ y ∈ U i, blk y.network = true →
      (y.nonRouting = false ∧ y.admin < 20 ∧ y ∈ N.routers[i].base) ∨
      (y.nonRouting = true ∧ y.bgp.isSome = true ∧ y.bgp.map (·.receivedFrom) = some .self) := by
  have h := hc i
  unfold routerCheck at h
  simp only [ho, Bool.and_eq_true, ↓reduceIte, and_assoc] at h
  obtain ⟨_, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, h5, h6,
    by simpa using h7, by simpa using h8, by simpa using h9, ?_, ?_⟩
  · intro p hp
    rw [hp] at h10
    simp only [Bool.and_eq_true, Array.all_eq_true', decide_eq_true_eq] at h10
    obtain ⟨⟨ha, hl⟩, hb⟩ := h10
    refine ⟨by simpa using ha, hl, fun c hcb hcblk => ?_⟩
    have := hb c (Array.mem_filter.mpr ⟨hcb, hcblk⟩)
    simp only [Bool.not_eq_true', List.any_eq_true] at this
    obtain ⟨⟨hnr, hadm⟩, ⟨name, mech⟩, hmem, hpol⟩ := this
    refine ⟨hnr, hadm, ?_⟩
    split at hpol
    · rename_i pol hfind
      split at hpol
      · rename_i y hy
        exact ⟨name, mech, pol, y, hmem, hfind, hy, hpol⟩
      · cases hpol
    · cases hpol
  · intro y hy hb
    simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at h12
    rcases h12 y hy with h | h
    · rw [hb] at h; cases h
    · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Array.contains_iff_mem] at h
      rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h2, h3⟩

theorem stepCheck_ok : N.stepCheck = true := by
  unfold Network.stepCheck
  rw [Array.all_eq_true']
  intro r hr
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hr
  exact (rc_parts hc ⟨j, hj⟩).2.2.2.1

theorem states_self (Y : Fin N.size → RouterState) (v : Fin N.size) :
    N.states Y N.routers[v].index = Y v := by
  rw [(rc_parts hc v).1]
  simp [Network.states]

end

theorem states_all {N : Network} {P : Nat → RouterState → Prop} (h0 : ∀ k, P k {})
    {Y : Fin N.size → RouterState} (hY : ∀ w : Fin N.size, P w (Y w)) (k : Nat) :
    P k (N.states Y k) := by
  unfold Network.states
  split
  · exact hY ⟨k, ‹_›⟩
  · exact h0 k

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, RouterState.routes, Every]

/-- The invariant: the router keeps the destination's block in `U`, and every route it holds
is usable for forwarding. -/
def Inv (U : Nat → Array Route) (v : Nat) (s : RouterState) : Prop :=
  KeepsBlock blk (U v) s ∧ AllFwd s

section
variable {N : Network} {U : Nat → Array Route} (hc : ∀ i : Fin N.size, routerCheck N U i = true)
include hc

theorem update_eq (v : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧
      N.system.update v Y #[] = st :=
  update_ok N (stepCheck_ok hc) v Y #[] (by simp)

theorem step_inv {v : Fin N.size} {Y : Fin N.size → RouterState} {st : RouterState}
    (hY : ∀ w : Fin N.size, Inv U w (Y w))
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : Inv U v st := by
  have hk : ∀ k, KeepsBlock blk (U k) (N.states Y k) :=
    states_all (P := fun k s => KeepsBlock blk (U k) s) (fun _ => keepsBlock_empty)
      (fun w => (hY w).1)
  have hf : ∀ k, AllFwd (N.states Y k) :=
    states_all (P := fun _ s => AllFwd s) (fun _ => allFwd_empty) (fun w => (hY w).2)
  have hidx := (rc_parts hc v).1
  refine ⟨?_, step_fwd hst (rc_parts hc v).2.2.1 hf (by simp)⟩
  have := step_block hst (rc_parts hc v).2.1 (hk _) (by simp) (fun l _ => hk _) (fun l _ => hk _)
    (fun l _ => hk _)
  rwa [hidx] at this

end

/-- The converged predicates. -/
def Q (N : Network) (U : Nat → Array Route) (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, s => ∀ x ∈ U v, resolvedIn (Rib.ofRoutes s.main) x = true
  | .orig, s => ∀ c ∈ N.routers[v].base, blk c.network = true → c ∈ s.main
  | .sel, s => ∃ b ∈ s.bgpBest, b.network = dst ∧ b.bgp.isSome = true ∧
      ((Rib.ofRoutes s.main).isActive b = true ∨
        (N.routers[v].config.exportBgpFromBgpRib = true ∧ b.bgp.map (·.receivedFrom) = some .self))

theorem eq_of_filter_size_one {a : Array Route} {p : Route → Bool} (h : (a.filter p).size = 1)
    {x y : Route} (hx : x ∈ a) (hpx : p x = true) (hy : y ∈ a) (hpy : p y = true) : x = y := by
  have hx' : x ∈ (a.filter p).toList := Array.mem_toList_iff.mpr (Array.mem_filter.mpr ⟨hx, hpx⟩)
  have hy' : y ∈ (a.filter p).toList := Array.mem_toList_iff.mpr (Array.mem_filter.mpr ⟨hy, hpy⟩)
  rw [← Array.length_toList] at h
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp h
  rw [hz] at hx' hy'
  simp only [List.mem_singleton] at hx' hy'
  rw [hx', hy']

theorem states_val {N : Network} (Y : Fin N.size → RouterState) (v : Fin N.size) :
    N.states Y v.val = Y v := by
  simp [Network.states]

theorem blk_iff {p : Prefix} : blk p = true ↔ p = dst := by
  simp [blk]

section
variable {N : Network} {U : Nat → Array Route} (hc : ∀ i : Fin N.size, routerCheck N U i = true)
include hc

theorem conn_update {v : Fin N.size} {Y : Fin N.size → RouterState} {st : RouterState}
    (hY : ∀ w : Fin N.size, Inv U w (Y w))
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : Q N U v .conn st := by
  intro x hx
  have hnh := (rc_parts hc v).2.2.2.2.2.1 x hx
  obtain ⟨ospfRes, isisRes, stat, gens, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  have hfwd := (Every.ofKeeps (step_inv hc hY hst).1)
  have hfwd' := (AllFwd.tables (step_inv hc hY hst).2).1
  unfold resolvedIn
  unfold nhOk at hnh
  split
  · rename_i nh hnhx
    rw [hnhx] at hnh
    simp only [Bool.or_eq_true, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hnh ⊢
    rcases hnh with h | ⟨b, hb, hnr, hbn⟩
    · exact Or.inl h
    · right
      obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := b.network) ⟨b,
        Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
          (Array.mem_append_left _ (Array.mem_append_left _ hb)))), rfl, hnr⟩
      rw [hmain]
      exact resolvable_mainRib hy (hfwd' y (hmain ▸ hy)) b.network.len.isLt (by rw [hyn]; exact hbn)
  · rfl

theorem orig_update {v : Fin N.size} (ho : isOrigin N.routers[v] = true)
    {Y : Fin N.size → RouterState} {st : RouterState}
    (hY : ∀ w : Fin N.size, Inv U w (Y w))
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : Q N U v .orig st := by
  intro c hcb hcblk
  obtain ⟨h1, h2, h3, h4, -, -, -, -, h9, -, hU⟩ := rc_origin hc v ho
  obtain ⟨p, hp, hmp⟩ := (rc_parts hc v).2.2.2.2.2.2
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, -, hstat, hgens, -, -, hmain⟩ :=
    step_parts hst
  simp only [Fin.getElem_fin] at h1 h2 h3 h4 hstat hgens hospf hisis
  have hstat' : stat = #[] := by
    unfold Router.activeStatics at hstat
    rw [h1] at hstat
    simpa [Router.collect, pure, Except.pure] using hstat.symm
  have hgens' : gens = #[] := by
    unfold Router.generated at hgens
    simpa [h2, pure, Except.pure] using hgens.symm
  have hospf' : ospfRes = (#[], #[], #[], #[], #[]) := by
    unfold Router.ospfStep at hospf
    simpa [h3, pure, Except.pure] using hospf.symm
  have hisis' : isisRes = (#[], #[], #[]) := by
    unfold Router.isisStep at hisis
    simpa [h4, pure, Except.pure] using hisis.symm
  have hkeep := Every.ofKeeps (step_inv hc hY hst).1
  have hcnr := ((rc_origin hc v ho).2.2.2.2.2.2.2.2.2.1 p hp).2.2 c hcb hcblk
  rw [hmain, hstat', hgens', hospf', hisis', hp]
  refine mem_mainRib_of_only (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hcb))))) hcnr.1 fun y hy hyn hynr => ?_
  have hyblk : blk y.network = true := by rw [hyn]; exact hcblk
  have hyb : y ∈ N.routers[v].base := by
    simp only [Array.mem_append, Array.append_empty] at hy
    rcases hy with hy | hy
    · exact hy
    · have hy := (Array.mem_filter.mp hy).1
      simp only [exposed, hmp, Bool.not_false, ↓reduceIte] at hy
      rcases hU y ((hkeep.2.2.1) y hy hyblk) hyblk with ⟨_, _, hb⟩ | ⟨hnr, _⟩
      · exact hb
      · rw [hnr] at hynr; cases hynr
  exact eq_of_filter_size_one (by simpa using h9) hyb hyblk hcb hcblk

theorem sel_root {v : Fin N.size} (ho : isOrigin N.routers[v] = true)
    {Y : Fin N.size → RouterState} {st : RouterState}
    (hY : ∀ w : Fin N.size, Inv U w (Y w)) (hown : Q N U v .orig (Y v))
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : Q N U v .sel st := by
  obtain ⟨-, -, -, -, h5, h6, h7, h8, h9, hb, hU⟩ := rc_origin hc v ho
  obtain ⟨p, hp, hmp⟩ := (rc_parts hc v).2.2.2.2.2.2
  obtain ⟨hagg, hlinks, hbase⟩ := hb p hp
  obtain ⟨c, hc'⟩ : ∃ c, c ∈ N.routers[v].base.filter (blk ·.network) :=
    ⟨_, Array.getElem_mem (i := 0) (by simpa using (show _ = 1 from by simpa using h9) ▸ Nat.one_pos)⟩
  obtain ⟨hcb, hcblk⟩ := Array.mem_filter.mp hc'
  obtain ⟨_, _, name, mech, pol, y, hmem, hfind, hred, hyblk⟩ := hbase c hcb hcblk
  obtain ⟨-, -, -, -, -, -, hbgp, -, -, -, -, -⟩ := step_parts hst
  rw [states_self hc] at hbgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨d, hd, hdn⟩ := bgpCandidates_orig hcands hmem hfind (hown c hcb hcblk) hred
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hd
  have hsel2 : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
      cands).2 := by rw [← hsel]
  have hb' : b ∈ st.bgpBest := by rw [hsel2]; exact hb
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hbblk : blk b.network = true := by rw [hbn, hdn]; exact hyblk
  have hbU : b ∈ U v := (Every.ofKeeps (step_inv hc hY hst).1).2.2.1 b hb' hbblk
  have hadm := bgpCandidates_admin hcands h6 (by simpa using h7) (by simpa using hagg) (m := 20)
    (by intro e he; rw [h8] at he; simp at he) hlinks b hbc
  rcases hU b hbU hbblk with ⟨hnr, hlt, _⟩ | ⟨_, hbs, hself⟩
  · exact absurd (hadm hnr) (by omega)
  · exact ⟨b, hb', blk_iff.mp hbblk, hbs, Or.inr ⟨h5, hself⟩⟩

theorem sel_edge {u v : Fin N.size} (hno : isOrigin N.routers[v] = false) {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) (hls : l.sender = u.val)
    (hlok : linkOk U N.routers[u] N.routers[v] l = true)
    {Y : Fin N.size → RouterState} {st : RouterState}
    (hY : ∀ w : Fin N.size, Inv U w (Y w)) (hsrc : Q N U u .sel (Y u))
    (hown : Q N U v .conn (Y v))
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : Q N U v .sel st := by
  obtain ⟨b, hb, hbn, hbs, hkeep⟩ := hsrc
  have hbblk : blk b.network = true := blk_iff.mpr hbn
  have hbU : b ∈ U u := (Every.ofKeeps (hY u).1).2.2.1 b hb hbblk
  have hiu := (rc_parts hc u).1
  have hiv := (rc_parts hc v).1
  unfold linkOk at hlok
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true] at hlok
  obtain ⟨hadd, hall⟩ := hlok
  have hx := hall b (by rw [hiu]; exact hbU)
  simp only [hbblk, hbs, Bool.true_eq_false, false_or] at hx
  split at hx
  case h_2 => cases hx
  rename_i y hexp
  split at hx
  case h_2 => cases hx
  rename_i z himp
  simp only [Bool.and_eq_true, Array.contains_iff_mem] at hx
  obtain ⟨hzblk, hzU⟩ := hx
  rw [hiv] at hzU
  obtain ⟨p, hp, hmp⟩ := (rc_parts hc v).2.2.2.2.2.2
  obtain ⟨pu, hpu, _⟩ := (rc_parts hc u).2.2.2.2.2.2
  obtain ⟨-, -, -, -, -, -, hbgp, -, -, -, -, -⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hk : N.routers[l.sender]? = some N.routers[u] := by
    rw [hls]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hxs' := hxs
  rw [hls, states_val] at hxs'
  have hy := exports_mem' hxs' hpu (by simpa using hadd) hb hkeep hexp
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    rw [states_self hc]; exact hown z hzU
  obtain ⟨c, hcm, hck⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs y hy z himp hres
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty hcm
  have hsel2 : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (N.states Y N.routers[v].index).main) (N.states Y N.routers[v].index).bgp
      cands).2 := by rw [← hsel]
  have hb'best : b' ∈ st.bgpBest := by rw [hsel2]; exact hb'
  have hb'dst : b'.network = dst := by
    rw [hb'n, show c.network = z.network from congrArg Prod.fst hck]; exact blk_iff.mp hzblk
  have hinv := Every.ofKeeps (step_inv hc hY hst).1
  have hother := rc_other hc v hno
  have hb'U := hother.2 b' (hinv.2.2.1 b' hb'best (blk_iff.mpr hb'dst)) (blk_iff.mpr hb'dst)
  have hk' : ∀ k, KeepsBlock blk (U k) (N.states Y k) :=
    states_all (P := fun k s => KeepsBlock blk (U k) s) (fun _ => keepsBlock_empty)
      (fun w => (hY w).1)
  obtain ⟨others, hoth, hmain⟩ := step_main_block hst (rc_parts hc v).2.1 hother.1 (hk' _)
    (fun _ _ => hk' _) (fun _ _ => hk' _)
  rw [hp] at hmain
  have hb'f : b' ∈ st.bgpBest.filter (fun x => !x.nonRouting) :=
    Array.mem_filter.mpr ⟨hb'best, by simp [hb'U.1]⟩
  simp only [exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
  obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty (p := dst)
    ⟨b', Array.mem_append_right _ hb'f, hb'dst,
      hb'U.1⟩
  have hy'best : y' ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib hy') with h | h
    · exact absurd (blk_iff.mpr hy'n) (hoth y' h)
    · exact (Array.mem_filter.mp h).1
  have hy'U := hother.2 y' (hinv.2.2.1 y' hy'best (blk_iff.mpr hy'n)) (blk_iff.mpr hy'n)
  refine ⟨y', hy'best, hy'n, hy'U.2, Or.inl ?_⟩
  rw [hmain]
  exact isActive_mainRib hy'

end

/-! ## The CB-graph -/

theorem mem_edgesOf {N : Network} {U : Nat → Array Route} {e : Edge N.size Idx}
    (he : e ∈ edgesOf N U) :
    isOrigin N.routers[e.dst] = false ∧ e.prem = .sel ∧ e.concl = .sel ∧ e.own = [.conn] ∧
      e.src.val ≠ e.dst.val ∧ ∃ l ∈ N.routers[e.dst].bgpLinks, l.sender = e.src.val ∧
        linkOk U N.routers[e.src] N.routers[e.dst] l = true := by
  unfold edgesOf at he
  simp only [List.mem_flatMap, List.mem_finRange, true_and] at he
  obtain ⟨v, hv⟩ := he
  split at hv
  · simp at hv
  · rename_i hno
    simp only [List.mem_filterMap, Array.mem_toList_iff] at hv
    obtain ⟨l, hl, hle⟩ := hv
    split at hle
    · rename_i hlt
      split at hle
      · rename_i hok
        simp only [Option.some.injEq] at hle
        subst hle
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hok
        exact ⟨by simpa using hno, rfl, rfl, rfl, hok.1, l, hl, rfl, hok.2⟩
      · cases hle
    · cases hle

theorem mem_rootsOf {N : Network} {r : Root N.size Idx} (hr : r ∈ rootsOf N) :
    (r.own = [] ∧ r.concl = .conn) ∨
    (isOrigin N.routers[r.router] = true ∧
      ((r.own = [] ∧ r.concl = .orig) ∨ (r.own = [.orig] ∧ r.concl = .sel))) := by
  unfold rootsOf at hr
  simp only [List.mem_flatMap, List.mem_finRange, true_and] at hr
  obtain ⟨v, hv⟩ := hr
  split at hv
  · rename_i ho
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨ho, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨ho, Or.inr ⟨rfl, rfl⟩⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
    subst hv
    exact Or.inl ⟨rfl, rfl⟩

instance : DecidableEq (Network.system N).State := inferInstanceAs (DecidableEq RouterState)

/-- The CB-graph of the destination. -/
def graph (N : Network) (U : Nat → Array Route) (hc : ∀ i : Fin N.size, routerCheck N U i = true) :
    SystemCBGraph N.system (Quiet N) Idx ({} : RouterState) where
  Inv v s := Inv U v s
  Q := Q N U
  roots := rootsOf N
  edges := edgesOf N U
  edge_ne e he h := (mem_edgesOf he).2.2.2.2.1 (congrArg Fin.val h)
  inv_empty v := ⟨keepsBlock_empty, allFwd_empty⟩
  inv_update v Y x hx hY := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, hst, heq⟩ := update_eq hc v Y
    rw [heq]
    exact step_inv hc hY hst
  root_update r hr Y x hx hY hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, hst, heq⟩ := update_eq hc r.router Y
    rw [heq]
    rcases mem_rootsOf hr with ⟨_, hcl⟩ | ⟨ho, ⟨_, hcl⟩ | ⟨hown', hcl⟩⟩
    · rw [hcl]; exact conn_update hc hY hst
    · rw [hcl]; exact orig_update hc ho hY hst
    · rw [hcl]
      exact sel_root hc ho hY (hown .orig (by rw [hown']; simp)) hst
  edge_update e he Y x hx hY hsrc hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, hst, heq⟩ := update_eq hc e.dst Y
    rw [heq]
    obtain ⟨hno, hprem, hcl, hown', _, l, hl, hls, hlok⟩ := mem_edgesOf he
    rw [hcl]
    rw [hprem] at hsrc
    exact sel_edge hc hno hl hls hlok hY hsrc (hown .conn (by rw [hown']; simp)) hst

/-! ## The property -/

theorem utdB_sound {l : List Nat} (h : utdB l = true) : UpThenDown l := by
  unfold utdB at h
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, -, hup, hdown⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, hup, hdown⟩

theorem vfB_sound {N : Network} {i : Fin N.size} {r : Route} (h : vfB N i r = true) :
    FatTree.ValleyFree N i r := by
  unfold vfB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, utdB_sound h⟩
  · cases h

/-- **Valley-free routing**, for a network that passes the checks: concluded from the
CB-graph `graph` (`SystemCBGraph.eventuallyStable`). -/
theorem valleyFree_of_checks {N : Network} {U : Nat → Array Route}
    (hc : ∀ i : Fin N.size, routerCheck N U i = true)
    (hcl : (List.finRange N.size).all (fun v =>
      decide ((v, Idx.sel) ∈ closure (rootsOf N) (edgesOf N U) 8)) = true) :
    N.system.EventuallyStable (Quiet N) N.init (ValleyFree.Requirement N) := by
  refine (graph N U hc).eventuallyStable (X := N.init)
    (fun v => ⟨keepsBlock_empty, allFwd_empty⟩)
    ((List.finRange N.size).map fun v => (v, Idx.sel)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    have := List.all_eq_true.mp hcl v (List.mem_finRange v)
    exact connected_of_mem_closure (k := 8) (of_decide_eq_true this)
  · intro Y hY hQ i
    obtain ⟨b, hb, hbn, -⟩ := hQ (i, .sel) (by simp)
    refine ⟨⟨b, hb, hbn⟩, fun r ⟨hr, hrn⟩ => ?_⟩
    have hrU := (Every.ofKeeps (hY i).1).2.2.1 r hr (blk_iff.mpr hrn)
    exact vfB_sound ((rc_parts hc i).2.2.2.2.1 r hrU (blk_iff.mpr hrn))

end FatTree.Irregular.K20.Sol
