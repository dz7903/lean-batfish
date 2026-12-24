import LeanBatfishLib
open LeanBatfish LeanBatfish.Model

namespace FatTree.Open.K12

theorem collect_filter {α β : Type} (l : List α) (p : α → Bool) (f : α → EvalM (Array β))
    (h : ∀ a ∈ l, p a = false → f a = .ok #[]) :
    Router.collect l f = Router.collect (l.filter p) f := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ih := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    by_cases hp : p a = true
    · simp only [List.filter_cons, hp, ite_true, Router.collect, ih]
    · have hf := h a (List.mem_cons_self) (by simpa using hp)
      simp only [List.filter_cons, hp, Router.collect, hf]
      simp [bind, Except.bind, pure, Except.pure]
      split <;> simp_all

theorem step_filter (net : Array Router) (r : Router) (X : Nat → RouterState) (input : Input)
    (p : Ip × Route → Bool)
    (h : ∀ a ∈ input, p a = false → ∀ e ∈ r.externalPeers, Bgp.importRoute r.config e.2 a.2 = .ok none) :
    r.step net X input = r.step net X (input.filter p) := by
  simp only [Router.step, Router.bgpStep]
  rw [collect_filter input.toList p]
  · simp only [Array.toList_filter]
  · intro a ha hpa
    obtain ⟨ip, x⟩ := a
    simp only []
    split
    · rfl
    · rename_i e he
      rw [h _ (Array.mem_toList_iff.mp ha) hpa _ (Array.mem_of_find?_eq_some he)]
      rfl

/-- Replacing an element by one of the same network keeps every network. -/
theorem set_keeps_net {acc : Array Route} {i : Nat} {r : Route}
    (hi : ∀ h : i < acc.size, acc[i].network = r.network) {y : Route} (hy : y ∈ acc) :
    ∃ y' ∈ acc.set! i r, y'.network = y.network := by
  simp only [Array.set!_eq_setIfInBounds]
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  by_cases hij : i = j
  · subst hij
    exact ⟨r, Array.mem_setIfInBounds hj, (hi hj).symm⟩
  · refine ⟨acc[j], ?_, rfl⟩
    rw [← Array.getElem_setIfInBounds_ne (a := r) hj hij]
    exact Array.getElem_mem _

/-- `localBest` keeps a route of every network it is given. -/
theorem localBest_network (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  generalize rs.toList = l at hx
  suffices ∀ (l : List Route) (acc : Array Route), (∀ x ∈ l, ∃ y ∈ acc, y.network = x.network) ∨ True →
      ∀ x, (x ∈ l ∨ ∃ y ∈ acc, y.network = x.network) →
      ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
        y.network = x.network from this l #[] (Or.inr trivial) x (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc _ x h; simpa using h
  | cons a as ih =>
    intro acc _ x h
    simp only [List.foldl_cons]
    -- One step keeps the networks of `acc` and adds that of `a`.
    have hstep : ∀ z, (z = a ∨ ∃ y ∈ acc, y.network = z.network) →
        ∃ y ∈ (let mech := (a.bgp.map (·.originMechanism)).getD .learned
          match acc.findIdx? fun o => o.network == a.network &&
              (o.bgp.map (·.originMechanism)).getD .learned == mech with
          | none => acc.push a
          | some i => if localBest.less p mech a acc[i]! then acc.set! i a else acc),
          y.network = z.network := by
      intro z hz
      simp only []
      split
      · rcases hz with rfl | ⟨y, hy, hyz⟩
        · exact ⟨z, Array.mem_push_self, rfl⟩
        · exact ⟨y, Array.mem_push_of_mem _ hy, hyz⟩
      · rename_i i hi
        obtain ⟨hlt, hpi, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
        simp only [Bool.and_eq_true, beq_iff_eq] at hpi
        have hnet : acc[i].network = a.network := hpi.1
        have hw : ∃ y ∈ acc, y.network = z.network := by
          rcases hz with rfl | h
          · exact ⟨acc[i], Array.getElem_mem _, hnet⟩
          · exact h
        obtain ⟨y, hy, hyz⟩ := hw
        split
        · obtain ⟨y', hy', hy'n⟩ := set_keeps_net (fun _ => hnet) hy
          exact ⟨y', hy', hy'n.trans hyz⟩
        · exact ⟨y, hy, hyz⟩
    apply ih _ (Or.inr trivial)
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (hstep _ (Or.inl rfl))
      · exact Or.inl h
    · exact Or.inr (hstep _ (Or.inr h))

open Reasoning Policy in
/-- `exports_mem`, for a best path that is active, or that the router originated itself when it
exports from its BGP RIB. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (k.config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self) ∨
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
    · rcases hkeep with ⟨h1, h2⟩ | hact
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

open Reasoning Policy in
/-- A route imported over a session is a BGP route. -/
theorem importRoute_protocol {c : Configuration} {s : Bgp.Session} {r y : Route}
    (h : Bgp.importRoute c s r = .ok (some y)) : y.protocol = .bgp ∨ y.protocol = .ibgp := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals first
    | (subst h; simp; done)
    | (rename_i ho _; subst h; rw [process_protocol ho]; split <;> simp; done)
    | (rename_i ho; subst h; rw [process_protocol ho]; split <;> simp; done)
