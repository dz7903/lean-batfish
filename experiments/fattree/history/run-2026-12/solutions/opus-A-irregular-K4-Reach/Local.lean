import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Dyn

/-!
# One router's update, for the 4-pod `irregular` fat tree
-/

namespace FatTree.Irregular.K4.Proof

open LeanBatfish LeanBatfish.Model FatTree Reasoning Policy

/-! ## Generic facts -/

/-- A route of distance and metric 0 is in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

theorem states_eq (Y : Fin network.size → RouterState) (k : Nat) (h : k < network.size) :
    network.states Y k = Y ⟨k, h⟩ := by
  unfold Network.states; simp [h]

/-- A router sends the export of each best path it keeps for export. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) = true ∨
      (Rib.ofRoutes ks.main).isActive r = true) {e : Route}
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
    · rcases hkeep with h | h
      · simp only [Bool.and_eq_true] at h
        simp [h, he, bind, Except.bind, pure, Except.pure]
      · simp [h, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem localBest_network {p : BgpProcess} {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ o ∈ localBest p rs, o.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx ⊢
  suffices h : ∀ (l : List Route) (acc : Array Route),
      (x ∈ l ∨ ∃ o ∈ acc, o.network = x.network) →
      ∃ o ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map BgpAttrs.originMechanism).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map BgpAttrs.originMechanism).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        o.network = x.network from h l #[] (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    -- the step keeps a route of each network, and adds one of `a`'s
    have hstep : (∀ o ∈ acc, ∃ o' ∈ (match acc.findIdx? fun (o : Route) => o.network == a.network &&
            (o.bgp.map BgpAttrs.originMechanism).getD .learned ==
              (a.bgp.map BgpAttrs.originMechanism).getD .learned with
          | none => acc.push a
          | some i => if localBest.less p ((a.bgp.map BgpAttrs.originMechanism).getD .learned) a acc[i]!
              then acc.set! i a else acc), o'.network = o.network) ∧
        (∃ o' ∈ (match acc.findIdx? fun (o : Route) => o.network == a.network &&
            (o.bgp.map BgpAttrs.originMechanism).getD .learned ==
              (a.bgp.map BgpAttrs.originMechanism).getD .learned with
          | none => acc.push a
          | some i => if localBest.less p ((a.bgp.map BgpAttrs.originMechanism).getD .learned) a acc[i]!
              then acc.set! i a else acc), o'.network = a.network) := by
      split
      · exact ⟨fun o ho => ⟨o, Array.mem_push_of_mem _ ho, rfl⟩, ⟨a, by simp, rfl⟩⟩
      · rename_i i hi
        obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        have hnet : acc[i].network = a.network := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hpi; exact hpi.1
        split
        · refine ⟨fun o ho => ?_, ⟨a, ?_, rfl⟩⟩
          · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp ho
            show ∃ o' ∈ acc.setIfInBounds i a, o'.network = acc[j].network
            have hj' : j < (acc.setIfInBounds i a).size := by simpa using hj
            refine ⟨(acc.setIfInBounds i a)[j], Array.getElem_mem hj', ?_⟩
            rw [Array.getElem_setIfInBounds hj]
            split
            · rename_i hij; subst hij; exact hnet.symm
            · rfl
          · show a ∈ acc.setIfInBounds i a
            have hi' : i < (acc.setIfInBounds i a).size := by simpa using hlt
            have := Array.getElem_mem hi'
            rw [Array.getElem_setIfInBounds hlt] at this; simpa using this
        · exact ⟨fun o ho => ⟨o, ho, rfl⟩, ⟨acc[i], Array.getElem_mem hlt, hnet⟩⟩
    rcases h with h | ⟨o, ho, hon⟩
    · rcases List.mem_cons.mp h with rfl | h
      · right; exact hstep.2
      · left; exact h
    · right
      obtain ⟨o', ho', hn⟩ := hstep.1 o ho
      exact ⟨o', ho', hn.trans hon⟩
theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) : y.protocol = .bgp ∨ y.protocol = .ibgp := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals (try (subst h; split <;> simp; done))
  all_goals
    first
    | (subst h; simp; done)
    | (rename_i ho _; subst h; rw [process_protocol ho]; split <;> simp)

theorem redistribute_protocol {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {r y : Route} (h : Bgp.redistribute c p pol mech r = .ok (some y)) :
    y.protocol = .bgp := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; rw [process_protocol ho]; rfl
    · cases h

/-- Without announcements, aggregates or input, the BGP candidates are BGP routes. -/
theorem cands_protocol {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain #[] = .ok cands) (hann : r.announcements.size = 0)
    (hagg : p.aggregates.size = 0) :
    ∀ y ∈ cands, y.protocol = .bgp ∨ y.protocol = .ibgp := by
  intro y hy
  rcases bgpCandidates_from h hy with ⟨pol, mech, x, _, hx⟩ | ⟨a, ha, _⟩ | ⟨l, _, k, _, xs, _, x, _, hx⟩ |
      ⟨a, ha, _⟩ | ⟨ys, hys, hy'⟩
  · exact Or.inl (redistribute_protocol hx)
  · rw [Array.size_eq_zero_iff] at hann; rw [hann] at ha; simp at ha
  · exact importRoute_protocol hx
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy'
    rw [Array.size_eq_zero_iff] at hagg; rw [hagg] at ha; simp at ha

/-! ## The network -/

abbrev Sys := network.system

/-- The block invariant. -/
def Keeps (i : Fin network.size) (x : RouterState) : Prop := KeepsBlock blk (U i.val) x

/-- The router's main RIB has its connected routes. -/
def Base (i : Fin network.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ c ∈ network.routers[i].base, c.admin = 0 → c.metric = 0 →
    c.nonRouting = false → c ∈ x.main

/-- The router selects a route for the destination that it passes on. -/
def Good (i : Fin network.size) (x : RouterState) : Prop :=
  ∃ b ∈ x.bgpBest, b.network = dst ∧
    (if i.val = root then (b.protocol = .bgp ∨ b.protocol = .ibgp)
     else (Rib.ofRoutes x.main).isActive b = true)

theorem keeps_states (Y : Fin network.size → RouterState) (hY : ∀ k, Keeps k (Y k)) (k : Nat) :
    KeepsBlock blk (U k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

theorem keeps_update (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ k, Keeps k (Y k)) : Keeps i (Sys.update i Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok i Y #[] (by simp)
  rw [hupd]
  have hidx := index_eq i
  have hc : network.blockRouterCheck blk U menu network.routers[i] = true :=
    Array.all_eq_true'.mp blockCheck_ok _ (Array.getElem_mem _)
  have := step_block (U := U) (menu := menu) hst hc (by rw [hidx]; exact keeps_states Y hY _)
    (by simp) (fun l _ => keeps_states Y hY _) (fun l _ => keeps_states Y hY _)
    (fun l _ => keeps_states Y hY _)
  unfold Keeps; rwa [hidx] at this

theorem keeps_run (ψ : Theory.Schedule network.size) (env : Sys.Env)
    (henv : ∀ t i, Quiet network i (env t i)) :
    ∀ t i, Keeps i (Sys.run ψ env network.init t i) := by
  refine Theory.System.run_invariant_adm Sys (Quiet network) Keeps network.init
    (fun _ => keepsBlock_empty) ?_ ψ env henv
  intro i Y x hx hY
  have : x = #[] := hx
  subst this
  exact keeps_update i Y hY

theorem base_update (i : Fin network.size) (Y : Fin network.size → RouterState) :
    Base i (Sys.update i Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok i Y #[] (by simp)
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun c hc ha hm hnr => ?_⟩
  rw [hmain]
  refine mem_mainRib_zero ?_ hnr ha hm
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))

/-- A next hop that `resolvesB` accepts resolves in a main RIB with the connected routes. -/
theorem resolvedIn_of {i : Fin network.size} {x : RouterState} (hb : Base i x) {z : Route}
    (h : resolvesB network.routers[i] z = true) : resolvedIn (Rib.ofRoutes x.main) z = true := by
  obtain ⟨rs, hrs, hc⟩ := hb
  unfold resolvesB at h
  unfold resolvedIn
  split
  · rename_i nh hnh
    rw [hnh] at h
    simp only [Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · right
      obtain ⟨c, hcm, hc'⟩ := Array.any_eq_true'.mp h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc'
      obtain ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, hnet⟩ := hc'
      have hin := hc c hcm ha hm hnr
      rw [hrs] at hin ⊢
      exact resolvable_mainRib hin hnf c.network.len.isLt hnet
  · rfl

end FatTree.Irregular.K4.Proof
