import experiments.fattree.runs.trial.Transfer

/-!
# The safety invariant

Every route for the prefix `p` that a router holds in its BGP RIB, among its best paths or in its
main RIB is of the class of the router's tier (`Cls`), and every route it holds is usable for
forwarding. Every update keeps it (`inv_update`), so it holds at all times.
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model FatTree LeanBatfish.Reasoning

/-- The hypotheses of the proof, for a network `N`, a prefix `p` and a tenant set `S`. -/
structure Hyp (N : Network) (S : List Nat) (p : Prefix) : Prop where
  hS : S ∈ allS
  hp : External p
  net : netCheckS N S = true
  step : AclOk.Model.stepCheck' N = true

/-- A route for `p` is of the class of tier `t`. -/
def RCls (S : List Nat) (p : Prefix) (t : Nat) (r : Route) : Prop := r.network = p → Cls S t r

/-- The invariant of router `i`. -/
def Inv (N : Network) (S : List Nat) (p : Prefix) (i : Nat) (x : RouterState) : Prop :=
  (∀ r ∈ x.bgp, RCls S p (tierOf N i) r) ∧ (∀ r ∈ x.bgpBest, RCls S p (tierOf N i) r) ∧
  (∀ r ∈ x.main, RCls S p (tierOf N i) r) ∧ AllFwd x

variable {N : Network} {S : List Nat} {p : Prefix}

theorem all_zipIdx {α : Type} {xs : Array α} {P : α × Nat → Bool} (h : xs.zipIdx.all P = true)
    (i : Nat) (hi : i < xs.size) : P (xs[i], i) = true := by
  rw [Array.all_eq_true'] at h
  have hi' : i < xs.zipIdx.size := by simpa using hi
  have := h _ (Array.getElem_mem hi')
  rw [Array.getElem_zipIdx] at this
  simpa using this

theorem rc (h : Hyp N S p) (i : Fin N.size) : routerCheck N S i N.routers[i] = true :=
  all_zipIdx (P := fun (r, i) => routerCheck N S i r) h.net i.val i.isLt

theorem rc' (h : Hyp N S p) {j : Nat} {k : Router} (hk : N.routers[j]? = some k) :
    routerCheck N S j k = true := by
  obtain ⟨hj, hjk⟩ := Array.getElem?_eq_some_iff.mp hk
  have := rc h ⟨j, hj⟩
  have e : N.routers[(⟨j, hj⟩ : Fin N.size)] = k := hjk
  rw [e] at this
  exact this

/-- The parts of the router check. -/
theorem rc_parts {i : Nat} {r : Router} (hc : routerCheck N S i r = true) :
    tierOf N i ≤ 2 ∧ r.index = i ∧ fwdRouterB r = true ∧
    Policy.useOutputAttributesFor r.config = false ∧
    (∃ bp, r.bgp = some bp ∧ bp.aggregates = #[]) ∧
    r.announcements = #[] ∧ r.isis = none ∧ r.conditionalStatics = #[] ∧
    r.vrf.generatedRoutes = #[] ∧
    (∀ b ∈ r.base, ∃ q ∈ fabricBlocks, q.containsPrefix b.network = true) ∧
    (∀ l ∈ r.bgpLinks, linkCheck N S i l = true) ∧
    (tierOf N i = 2 → ∀ e ∈ r.externalPeers, wanCheck S r e = true) ∧
    (tierOf N i ≠ 2 → r.externalPeers = #[]) ∧
    (tierOf N i = 1 → ∃ l ∈ r.bgpLinks, tierOf N l.sender = 2 ∧ crosses N S i l = true) ∧
    (tierOf N i = 0 → ∃ l ∈ r.bgpLinks, tierOf N l.sender = 1 ∧ crosses N S i l = true) := by
  unfold routerCheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    Array.all_eq_true', Array.isEmpty_iff, Option.isNone_iff_eq_none, List.any_eq_true,
    and_assoc] at hc
  obtain ⟨ht, hidx, hfwd, hfmt, hbgp, hann, hisis, hstat, hgen, hbase, hlinks, hext, hlive⟩ := hc
  refine ⟨ht, hidx, hfwd, hfmt, ?_, hann, hisis, hstat, hgen, hbase, hlinks, ?_, ?_, ?_, ?_⟩
  · split at hbgp
    · rename_i bp hbp; exact ⟨bp, hbp, by simpa using hbgp⟩
    · cases hbgp
  · intro h2; simp only [h2, ite_true, Array.all_eq_true'] at hext; exact hext
  · intro h2; simp only [h2, ite_false] at hext; simpa using hext
  · intro h1
    simp only [h1, ite_true, Array.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hlive
    obtain ⟨j, hj, h⟩ := hlive
    exact ⟨_, Array.getElem_mem hj, h⟩
  · intro h0
    simp only [h0, ite_true, Array.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hlive
    simp at hlive
    obtain ⟨j, hj, h⟩ := hlive
    exact ⟨_, Array.getElem_mem hj, h⟩


theorem states_inv (hY : ∀ k : Fin N.size, Inv N S p k (Y k)) (j : Nat) :
    Inv N S p j (N.states Y j) := by
  unfold Network.states
  split
  · rename_i hj; exact hY ⟨j, hj⟩
  · refine ⟨by simp, by simp, by simp, ?_⟩
    intro y hy; simp [RouterState.routes] at hy

theorem announced_nh {i : Fin N.size} {x : Input} (hx : Announced N p S [] i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨net, asp, cs, med, o, heq⟩ := hx.1 a ha
  rw [heq]; rfl

theorem announced_fwd {i : Fin N.size} {x : Input} (hx : Announced N p S [] i x) :
    ∀ a ∈ x, Fwd a.2 := by
  intro a ha
  obtain ⟨net, asp, cs, med, o, heq⟩ := hx.1 a ha
  rw [heq]; rfl

/-- The candidates of a router's BGP RIB for `p` are of its class. -/
theorem cands_cls (h : Hyp N S p) (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Announced N p S [] i x) (hY : ∀ k : Fin N.size, Inv N S p k (Y k)) {bp : BgpProcess}
    (hbp : N.routers[i].bgp = some bp) {cands : Array Route}
    (hcands : N.routers[i].bgpCandidates N.routers bp (N.states Y) (N.states Y N.routers[i].index)
      (Rib.ofRoutes (N.states Y N.routers[i].index).main) x = .ok cands) :
    ∀ y ∈ cands, RCls S p (tierOf N i) y := by
  have hc := rc h i
  obtain ⟨_, hidx, _, hfmt, ⟨bp', hbp', hagg⟩, hann, _, _, _, _, hlinks, hwan, hnowan, _, _⟩ :=
    rc_parts hc
  rw [hbp] at hbp'; cases hbp'
  intro y hy hyp
  rcases bgpCandidates_from hcands hy with
    ⟨pol, mech, x0, hx0, hred⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x1, hx1, himp⟩ |
    ⟨a, ha, e, hfind, himp⟩ | ⟨ys, hys, hyys⟩
  · -- Redistributed: only BGP routes are in the main RIB for `p`.
    have hx0p : x0.network = p := by rw [← redistribute_network hred]; exact hyp
    rw [hidx] at hx0
    have := (states_inv hY i).2.2.1 x0 hx0 hx0p
    have hbgp : x0.isBgpRoute = true := by simp [Route.isBgpRoute, this.bgp, this.gen]
    rw [redistribute_bgpRoute hbgp] at hred; cases hred
  · rw [hann] at ha; simp at ha
  · -- Learned from a neighbor.
    have hx1p : x1.network = p := by rw [← (importRoute_network himp).1]; exact hyp
    have hsend := states_inv hY l.sender (N := N) (S := S) (p := p)
    have hck := rc' h hk
    obtain ⟨_, _, _, hfk, _⟩ := rc_parts hck
    have hlc := hlinks l hl
    have hlc' := hlc
    unfold linkCheck at hlc'
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hlc'
    obtain ⟨⟨⟨⟨⟨⟨_, hadd⟩, _⟩, _⟩, _⟩, hgen⟩, _⟩ := hlc'
    obtain ⟨x0, hx0U, hx0p, hexp⟩ := exports_inBlock (block := fun q => q == p)
      (U := (N.states Y l.sender).bgpBest ++ (N.states Y l.sender).main) hxs
      (fun z hz _ => Array.mem_append_left _ hz) (fun z hz _ => Array.mem_append_right _ hz)
      hadd (fun g hg => by simp at hgen; rw [hgen] at hg; simp at hg) hx1 (by simp [InBlock, hx1p])
    have hx0p' : x0.network = p := by simpa [InBlock] using hx0p
    have hcls : Cls S (tierOf N l.sender) x0 := by
      rcases Array.mem_append.mp hx0U with hm | hm
      · exact hsend.2.1 x0 hm hx0p'
      · exact hsend.2.2.1 x0 hm hx0p'
    have hexp' : Bgp.exportRoute k.config l.session.reverse x0 = .ok (some x1) := by
      rcases hexp with hexp | ⟨hnb, _⟩
      · exact hexp
      · simp [Route.isBgpRoute, hcls.bgp, hcls.gen] at hnb
    obtain ⟨a, pres, hout, o1, ho1, hfalse, htrue⟩ :=
      link_compute (r := N.routers[i]) h.hS h.hp (by simp) hlc hk hfk hfmt hx0p' hcls
    rw [hexp'] at ho1
    cases ho1
    cases a with
    | false =>
      exact absurd himp (hfalse rfl x1 rfl (by rw [himp]; simp) y)
    | true =>
      obtain ⟨e, y', he, himp', _, hcls', _⟩ := htrue rfl
      cases he
      rw [himp] at himp'
      cases himp'
      exact hcls'
  · -- From the WAN.
    have hext : e ∈ N.routers[i].externalPeers := Array.mem_of_find?_eq_some hfind
    by_cases ht : tierOf N i = 2
    · have hw := hwan ht e hext
      obtain ⟨net, asp, cs, med, o, ha2⟩ := hx.1 a ha
      have hnet : net = p := by
        have := (importRoute_network himp).1
        rw [ha2] at this; rw [← hyp, this]; rfl
      subst hnet
      have hin := hx.2.1 a ha (by rw [ha2]; rfl)
      rw [ha2] at hin himp
      obtain ⟨y0, hy0, _, hcls, _, huniq⟩ := wan_compute h.hS h.hp hfmt hw hin
      rw [huniq y himp]
      rw [ht]; exact hcls
    · rw [hnowan ht] at hext; simp at hext
  · obtain ⟨ag, hag, _⟩ := aggregateRoutes_network hys y hyys
    rw [hagg] at hag; simp at hag


/-- **Every update keeps the invariant.** -/
theorem inv_update (h : Hyp N S p) (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Announced N p S [] i x) (hY : ∀ k : Fin N.size, Inv N S p k (Y k)) :
    Inv N S p i (N.system.update i Y x) := by
  obtain ⟨st, hst, hup⟩ := AclOk.Model.update_ok N h.step i Y x (announced_nh hx)
  rw [hup]
  have hc := rc h i
  obtain ⟨_, hidx, hfwd, _, ⟨bp, hbp, _⟩, _, hisis, hstat, hgen, hbase, _⟩ := rc_parts hc
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisisS, hbgp, hstatS, hgensS, _, _, hmain⟩ :=
    step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hbp hbgp
  have hcc := cands_cls h i Y x hx hY hbp hcands
  have hb : ∀ y, (y ∈ st.bgp ∨ y ∈ st.bgpBest) → RCls S p (tierOf N i) y := by
    intro y hy
    apply hcc
    apply mem_selectBgp (st := Bgp.ribSettings bp) (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
      (old := (N.states Y N.routers[i].index).bgp)
    rw [← hsel]; exact hy
  have hfwdN : fwdRouterB N.routers[i] = true := hfwd
  refine ⟨fun y hy => hb y (Or.inl hy), fun y hy => hb y (Or.inr hy), ?_, ?_⟩
  · intro y hy hyp
    rw [hmain] at hy
    have hy := mem_mainRib hy
    have hospf0 : ospfRes.2.2.2.2 = #[] := by
      have ho : N.routers[i].ospf = none := by
        simp only [fwdRouterB, Bool.and_eq_true, Option.isNone_iff_eq_none] at hfwd; exact hfwd.1
      simp only [Router.ospfStep, ho, pure, Except.pure, Except.ok.injEq] at hospf
      rw [← hospf]
    have hisis0 : isisRes.2.2 = #[] := by
      simp only [Router.isisStep, hisis, pure, Except.pure, Except.ok.injEq] at hisisS
      rw [← hisisS]
    have hstat0 : stat = #[] := by
      simp only [Router.activeStatics, hstat] at hstatS
      simp [Router.collect, pure, Except.pure] at hstatS
      exact hstatS
    have hgens0 : gens = #[] := by
      simp only [Router.generated, hgen] at hgensS
      simp [pure, Except.pure] at hgensS
      exact hgensS
    rw [hospf0, hisis0, hstat0, hgens0] at hy
    simp only [Array.append_empty, Array.mem_append, Array.mem_filter, hbp] at hy
    rcases hy with hy | ⟨hy, _⟩
    · exfalso
      obtain ⟨q, hq, hqc⟩ := hbase y hy
      rw [hyp, h.hp q hq] at hqc
      cases hqc
    · exact hb y (mem_exposed hy) hyp
  · exact step_fwd hst hfwdN (fun k => (states_inv hY k).2.2.2) (announced_fwd hx)

end FatTreeProof
