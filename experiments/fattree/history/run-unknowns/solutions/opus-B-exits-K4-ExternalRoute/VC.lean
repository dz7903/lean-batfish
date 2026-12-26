import experiments.fattree.runs.trial.Cands

/-!
# The verification conditions of the CB-graph
-/

namespace FatTree.Exits.K4

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
  LeanBatfish.Policy LeanBatfish.Reasoning

section
variable {p : Prefix} {S : List Nat}

theorem announced_nh {v : Fin network.size} {x : Input} (hadm : Announced network p S [] v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha; obtain ⟨_, _, _, _, _, h⟩ := hadm.1 a ha; rw [h]; rfl

theorem announced_fwd {v : Fin network.size} {x : Input} (hadm : Announced network p S [] v x) :
    ∀ a ∈ x, Fwd a.2 := by
  intro a ha; obtain ⟨_, _, _, _, _, h⟩ := hadm.1 a ha; rw [h]; rfl

theorem states_fwd {Y : network.system.States} (hY : ∀ w, Inv p S w (Y w)) :
    ∀ k, AllFwd (network.states Y k) := by
  intro k
  exact if h : k < network.size then by simpa [Network.states, h] using (hY ⟨k, h⟩).1
    else by simp [Network.states, h, AllFwd, RouterState.routes, Every]

/-- Every candidate for `p` of the BGP RIB is good. -/
theorem cand_good {v : Fin network.size} {Y : network.system.States} {x : Input}
    (hadm : Announced network p S [] v x) (hY : ∀ w, Inv p S w (Y w)) {bp : BgpProcess}
    (hbp : network.routers[v].bgp = some bp) {cands : Array Route}
    (hc : network.routers[v].bgpCandidates network.routers bp (network.states Y)
      (network.states Y network.routers[v].index)
      (Rib.ofRoutes (network.states Y network.routers[v].index).main) x = .ok cands) :
    ∀ y ∈ cands, y.network = p → Good S v y := by
  intro y hy hyp
  have F := rf v
  have hold : network.states Y network.routers[v].index = Y v := by
    rw [F.index]; exact states_val Y v
  rcases bgpCandidates_from hc hy with ⟨pol, mech, x0, hx0, hred⟩ | ⟨a, ha, _⟩ |
    ⟨l, hl, k, hk, xs, hxs, x0, hx0, him⟩ | ⟨a, ha, e, he, him⟩ | ⟨ys, hys, hy'⟩
  · rw [hold] at hx0
    have hnet := redistribute_network hred
    have g := (hY v).2 x0 (Or.inr (Or.inr hx0)) (hnet ▸ hyp)
    have : x0.isBgpRoute = true := by simp [Route.isBgpRoute, g.bgp, g.gen]
    rw [redistribute_bgpRoute this] at hred; cases hred
  · rw [F.ann] at ha; simp at ha
  · exact link_good hl hY hk hxs hx0 him hyp
  · exact wan_good hadm ha he him hyp
  · obtain ⟨bp', hbp', hagg⟩ := F.bgp
    rw [hbp] at hbp'; cases hbp'
    obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy'
    rw [hagg] at ha; simp at ha

theorem inv_update (hp : External p) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) :
    ∀ v Y x, Announced network p S [] v x → (∀ w, Inv p S w (Y w)) →
      Inv p S v (network.system.update v Y x) := by
  intro v Y x hadm hY
  obtain ⟨st, hstep, hup⟩ := update_okK network step_checkK v Y x (announced_nh hadm)
  rw [hup]
  have F := rf v
  refine ⟨step_fwd hstep F.fwd (states_fwd hY) (announced_fwd hadm), ?_⟩
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts hstep
  obtain ⟨bp, hbp, hagg⟩ := F.bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hbp hbgp
  have hcg := cand_good hadm hY hbp hc
  have hbg : ∀ r, (r ∈ st.bgp ∨ r ∈ st.bgpBest) → r.network = p → Good S v r := by
    intro r hr hrp
    have h1 := congrArg Prod.fst hsel
    have h2 := congrArg Prod.snd hsel
    simp only at h1 h2
    rcases hr with hr | hr
    · rw [h1] at hr; exact hcg r (mem_selectBgp (Or.inl hr)) hrp
    · rw [h2] at hr; exact hcg r (mem_selectBgp (Or.inr hr)) hrp
  intro r hr hrp
  rcases hr with hr | hr | hr
  · exact hbg r (Or.inl hr) hrp
  · exact hbg r (Or.inr hr) hrp
  · rw [hmain] at hr
    have hr := mem_mainRib hr
    simp only [Array.mem_append] at hr
    rcases hr with ((((hr | hr) | hr) | hr) | hr) | hr
    · obtain ⟨q, hq, hqc⟩ := F.base r hr
      rw [hrp, hp q hq] at hqc; cases hqc
    · unfold Router.activeStatics at hstat
      rw [F.statics] at hstat
      simp [Router.collect, pure, Except.pure] at hstat
      subst hstat; simp at hr
    · unfold Router.generated at hgens
      rw [F.gens] at hgens
      simp [pure, Except.pure] at hgens
      subst hgens; simp at hr
    · unfold Router.ospfStep at hospf
      rw [F.ospf] at hospf
      simp [pure, Except.pure] at hospf
      subst hospf; simp at hr
    · unfold Router.isisStep at hisis
      rw [F.isis] at hisis
      simp [pure, Except.pure] at hisis
      subst hisis; simp at hr
    · rw [hbp] at hr
      have hr := (Array.mem_filter.mp hr).1
      exact hbg r (mem_exposed hr) hrp

end

end FatTree.Exits.K4
