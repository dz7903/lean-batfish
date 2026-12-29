import experiments.fattree.runs.trial.Facts

/-!
# What an update of a router of the fat tree is made of
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree

variable {p : Prefix} {t : Nat}

theorem announced_nh {i : Fin network.size} {x : Input} (hx : Announced network p t i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨n, ap, c, m, o, h⟩ := hx.1 a ha
  rw [h]; rfl

theorem shape (i : Fin network.size) : routerShapeB network.routers[i] = true := by
  have := routerShape
  simp only [Array.all_eq_true'] at this
  exact this _ (Array.getElem_mem _)

theorem resolvesB_of (i : Fin network.size) : resolvesB network.routers[i] = true := by
  have := resolves
  simp only [Array.all_eq_true'] at this
  exact this _ (Array.getElem_mem _)

/-- The BGP process of a router, without multipath and aggregates. -/
theorem bgp_of (i : Fin network.size) :
    ∃ pr, network.routers[i].bgp = some pr ∧ (Bgp.ribSettings pr).multipath = false ∧
      pr.aggregates = #[] := by
  have h := shape i
  simp only [routerShapeB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hb⟩, _⟩ := h
  revert hb
  split
  · rename_i pr hpr
    intro hb
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at hb
    exact ⟨pr, hpr, hb.1, hb.2⟩
  · intro hb; cases hb

/-- **The parts of an update.** The main RIB is selected among the router's configured routes
and its BGP RIB's best paths. -/
theorem update_parts {i : Fin network.size} {Y : network.system.States} {x : Input}
    (hx : ∀ a ∈ x, a.2.nextHopIp?.isSome = true) :
    ∃ st pr, network.system.update i Y x = st ∧ network.routers[i].bgp = some pr ∧
      (Bgp.ribSettings pr).multipath = false ∧
      network.routers[i].bgpStep network.routers (network.states Y)
        (network.states Y network.routers[i].index)
        (Rib.ofRoutes (network.states Y network.routers[i].index).main) x = .ok (st.bgp, st.bgpBest) ∧
      st.main = mainRib (network.routers[i].base ++ st.bgpBest.filter (!·.nonRouting)) := by
  obtain ⟨st, hst, hup⟩ := update_ok network stepCheck i Y x hx
  obtain ⟨pr, hpr, hmp, _⟩ := bgp_of i
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ := step_parts hst
  have h := shape i
  simp only [routerShapeB, Bool.and_eq_true, Option.isNone_iff_eq_none, Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hos, his⟩, hcs⟩, hgr⟩, _⟩, _⟩, _⟩ := h
  have e1 : ospfRes.2.2.2.2 = #[] := by
    simp only [Router.ospfStep, hos, pure, Except.pure, Except.ok.injEq] at hospf
    subst hospf; rfl
  have e2 : isisRes.2.2 = #[] := by
    simp only [Router.isisStep, his, pure, Except.pure, Except.ok.injEq] at hisis
    subst hisis; rfl
  have e3 : stat = #[] := by
    simp only [Router.activeStatics, hcs, Array.toList_empty, Router.collect, pure, Except.pure,
      Except.ok.injEq] at hstat
    exact hstat.symm
  have e4 : gens = #[] := by
    simp only [Router.generated, hgr, Array.isEmpty_empty, if_true, pure, Except.pure,
      Except.ok.injEq] at hgens
    exact hgens.symm
  refine ⟨st, pr, hup, hpr, hmp, hbgp, ?_⟩
  rw [hmain, e1, e2, e3, e4, hpr]
  simp only [exposed, hmp, Bool.not_false, if_true, Array.append_empty]

/-- A routing route of the best key is in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true']
  intro y _
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- The BGP RIB selects one best path per prefix. -/
theorem best_unique {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route} {x y : Route}
    (hx : x ∈ (selectBgp st main old cands).2) (hy : y ∈ (selectBgp st main old cands).2)
    (hn : x.network = y.network) : x = y := by
  obtain ⟨q, _, hq⟩ := (selectBgp_best st main old cands).2 x hx
  obtain ⟨q', _, hq'⟩ := (selectBgp_best st main old cands).2 y hy
  have e1 := (arrivalOrder_network (mem_keepBest (mem_bestPath hq))).2
  have e2 := (arrivalOrder_network (mem_keepBest (mem_bestPath hq'))).2
  have : q = q' := by rw [← e1, ← e2, hn]
  subst this
  rw [hq] at hq'
  exact Option.some.inj hq'

end FatTree.Paths.K4.Trial
