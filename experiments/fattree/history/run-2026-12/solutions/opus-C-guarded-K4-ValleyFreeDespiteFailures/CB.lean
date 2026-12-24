import experiments.fattree.runs.trial.Inv
import experiments.fattree.runs.trial.DeliverLinks
import experiments.fattree.runs.trial.Gen

/-!
# The converged predicates and the verification conditions of the CB-graph

Three predicates per router (`Ix`):

* `conn`: the next hops of its BGP neighbors resolve in its main RIB;
* `orig`: its main RIB has the connected route of the destination (used at `edge0_0`);
* `sel`: it selects a BGP route for the destination, within the BGP part of its interface
  (`Pk _ false`), that it advertises: active in its main RIB, or originated by itself.

The conditions: every router reaches `conn` in any update (`root_conn`); `edge0_0` reaches
`orig` in any update (`root_orig`), and `sel` when it had `orig` (`root_sel`); over each link of
`cbLinks`, the receiver reaches `sel` when the sender has `sel` and the receiver `conn`
(`edge_sel`), the delivery being the solver's condition (`deliverOk`).
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Reasoning Std.Do Std.WP

/-- The indices of the converged predicates. -/
inductive Ix | conn | orig | sel
  deriving DecidableEq, Repr, Hashable, Inhabited

/-- The converged predicates. -/
def Q (v : Fin network.size) : Ix → RouterState → Prop
  | .conn, X => ∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true
  | .orig, X => ∃ x ∈ X.main, x.network = FatTree.dst ∧ Pk .e00 true x
  | .sel, X => ∃ r ∈ X.bgpBest, r.network = FatTree.dst ∧ Pk (role v.val) false r ∧
      ((Rib.ofRoutes X.main).isActive r = true ∨ (r.bgp.map (·.receivedFrom)) = some .self)

theorem dst_inBlock {r : Route} (h : r.network = FatTree.dst) : InBlock block r := by
  simp [InBlock, block, h]

theorem update_eq (v : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, network.routers[v].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y #[] = st :=
  update_ok network stepCheck_ok v Y #[] (by simp)

/-- Every router reaches `conn` in any update. -/
theorem root_conn (v : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) : Q v .conn (network.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y
  have hinv := inv_update v Y #[] rfl hY
  rw [heq] at hinv ⊢
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro l hl
  have hlk := link_facts v l hl
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq] at hlk
  have hb := hlk.2
  rw [getElem!_pos network.routers v.val v.isLt, Array.any_eq_true'] at hb
  obtain ⟨y0, hy0, hb⟩ := hb
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := Prefix.make l.session.remoteIp ⟨31, by decide⟩)
    ⟨y0, Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hy0)))),
      hb.1, hb.2⟩
  have hf : y.nonForwarding = false := (AllFwd.tables hinv.2).1 y (by rw [hmain]; exact hy)
  rw [hmain]
  exact resolvable_mainRib hy hf (by decide) hyn

theorem f_pol12 :
    ((configAt snapshot 12).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").isSome = true := by
  native_decide

/-- `edge0_0` reaches `orig` in any update. -/
theorem root_orig (v : Fin network.size) (hv : v.val = 12) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) : Q v .orig (network.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y
  have hinv := inv_update v Y #[] rfl hY
  rw [heq] at hinv ⊢
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hb := (base12 v hv).2
  rw [Array.any_eq_true'] at hb
  obtain ⟨y0, hy0, hb⟩ := hb
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := FatTree.dst)
    ⟨y0, Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hy0)))),
      hb.1, hb.2⟩
  have hnr := mainRib_nonRouting hy
  rw [← hmain] at hy
  refine ⟨y, hy, hyn, ?_⟩
  have hP := (Every.ofKeepsP hinv.1).1 y hy (dst_inBlock hyn)
  unfold Pi at hP
  rw [hv, role12] at hP
  rcases hb : y.bgp with _ | a
  · simpa [Pk, P, hb] using hP
  · simp only [P, hb] at hP
    rw [hnr] at hP
    exact absurd hP.2.2.2.1 (by decide)

/-- Redistribution at `edge0_0` gives routes within the BGP part of its interface. -/
theorem orig12_fits (v : Fin network.size) (hv : v.val = 12) (p : BgpProcess)
    (hp : network.routers[v].bgp = some p)
    (name : Option String) (mech : OriginMechanism)
    (hnm : (name, mech) ∈ bgpOrigination network.routers[v].config p) (pol : RoutingPolicy)
    (hpol : name.bind network.routers[v].config.routingPolicies.find? = some pol)
    (x : Route) (hx : Pi v.val x) (hxin : InBlock block x) :
    FitsOptP block (Pk .e00 false) (Bgp.redistribute network.routers[v].config p pol mech x) := by
  by_cases hbx : x.isBgpRoute = true
  · rw [redistribute_bgp hbx]
    intro y hy; cases hy
  · obtain ⟨vv, hvv⟩ := v
    simp only at hv
    subst hv
    have hb12 := bgp12 ⟨12, hvv⟩ rfl
    rw [hp] at hb12
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb12
    obtain ⟨hrid, hc, hred, hind⟩ := hb12
    have hcfg := cfg_eq ⟨12, hvv⟩
    simp only [bgpOrigination, f_export ⟨12, _⟩, ↓reduceIte, hred, hind, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hcfg] at hpol ⊢
      simp only [Option.bind_some] at hpol
      have hnet : x.network = FatTree.dst := by simpa [InBlock, block] using hxin
      have hxm : Pk .e00 true x := by
        unfold Pi at hx
        rw [show role 12 = .e00 from rfl] at hx
        rcases hb : x.bgp with _ | a
        · simpa [Pk, P, hb] using hx
        · exfalso
          simp only [P, hb] at hx
          exact hbx (by simp [Route.isBgpRoute, hb, hx.1])
      exact fitsOptP_of_triple (orig_keep p hrid hc pol hpol x hnet hxm)
    · simp at hpol

theorem sender_lt (v : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[v].bgpLinks) :
    l.sender < network.size := by
  have hlk := link_facts v l hl
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq] at hlk
  exact hlk.1.1.1.1

theorem router_of_get? (v : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[v].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) : k = network.routers[l.sender]! := by
  have hs := sender_lt v l hl
  rw [getElem!_pos network.routers l.sender hs]
  rw [router_get? _ hs] at hk
  exact (Option.some.inj hk).symm

/-- `edge0_0` reaches `sel` in any update in which it had `orig`. -/
theorem root_sel (v : Fin network.size) (hv : v.val = 12) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) (hown : Q v .orig (Y v)) : Q v .sel (network.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y
  rw [heq]
  have hidx := index_eq v
  obtain ⟨_, _, stat, gens, _, _, hbgp, _, _, _, _, hmain⟩ := step_parts hst
  have hp0 := f_bgp v
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hp0
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes
      (network.states Y network.routers[v].index).main)
      (network.states Y network.routers[v].index).bgp cands).2 := by
    rw [← hsel]
  rw [hidx, states_eq] at hc hbest
  -- The redistributed route of the destination is a candidate.
  obtain ⟨x0, hx0, hx0n, hx0p⟩ := hown
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp f_pol12
  have hb12 := bgp12 v hv
  rw [hp] at hb12
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb12
  obtain ⟨hrid, hcost, hred, hind⟩ := hb12
  obtain ⟨o, ho, z, rfl, hz⟩ := of_triple_ok (orig_deliver p hrid hcost pol hpol x0 hx0n hx0p)
  have hcfg := cfg_eq v
  rw [hv] at hcfg
  have hnm : (some "~BGP_REDISTRIBUTION_POLICY:default~", OriginMechanism.redistribute) ∈
      bgpOrigination network.routers[v].config p := by
    have he := f_export v
    simp only [Fin.getElem_fin] at he
    simp [bgpOrigination, he, hred]
  have hpol' : (some "~BGP_REDISTRIBUTION_POLICY:default~").bind
      network.routers[v].config.routingPolicies.find? = some pol := by
    rw [hcfg]; exact hpol
  have ho' : Bgp.redistribute network.routers[v].config p pol .redistribute x0 = .ok (some z) := by
    rw [hcfg]; exact ho
  obtain ⟨y, hy, hyn⟩ := bgpCandidates_orig hc hnm hpol' hx0 ho'
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hzn : z.network = FatTree.dst := (redistribute_network ho').trans hx0n
  have hbd : b.network = FatTree.dst := hbn.trans (hyn.trans hzn)
  -- Every candidate is within the BGP part of `edge0_0`'s interface.
  have hcfit := bgpCandidates_fits (block := block) (Q := Pk .e00 false) (Pold := Pi 12) (Pk := Pi)
    (M := fun _ _ => False) hc
    (by have := f_ann v; simp only [Fin.getElem_fin] at this; simp [Array.size_eq_zero_iff.mp this])
    (by have := f_aggr v; simp only [Fin.getElem_fin] at this hp; rw [hp] at this; simpa using this)
    (fun name mech hnm pol hpol x hx hxin => orig12_fits v hv p hp name mech hnm pol hpol x
      (by rw [hv]; exact hx) hxin)
    (fun ip s hs => by have := f_ext v; rw [Array.size_eq_zero_iff.mp this] at hs; simp at hs)
    (fun l hl k hk => by
      have hlk := link_facts v l hl
      simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hlk
      exact hlk.1.1.2)
    (fun l hl k hk => by
      have hlk := link_facts v l hl
      simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hlk
      exact hlk.1.2)
    (fun l hl k hk x hx hxin => by
      rw [router_of_get? v l hl hk]
      have := send_fits v l hl x hx hxin
      rw [hv, role12] at this
      exact this)
    (by have := (Every.ofKeepsP (hY v).1).1; rw [hv] at this; exact this)
    (by simp)
    (fun l hl => by
      have hs := sender_lt v l hl
      have := states_eq Y ⟨l.sender, hs⟩
      simp only at this
      rw [this]; exact (Every.ofKeepsP (hY ⟨l.sender, hs⟩).1).1)
    (fun l hl => by
      have hs := sender_lt v l hl
      have := states_eq Y ⟨l.sender, hs⟩
      simp only at this
      rw [this]; exact (Every.ofKeepsP (hY ⟨l.sender, hs⟩).1).2.2.1)
  have hbk : Pk .e00 false b := hcfit b (mem_selectBgp (Or.inr hb)) (dst_inBlock hbd)
  refine ⟨b, hbest ▸ hb, hbd, by rw [hv, role12]; exact hbk, Or.inr ?_⟩
  simp only [Pk] at hbk
  split at hbk
  · exact hbk.elim
  · rename_i a ha
    simp [ha, hbk.2.2.2.2.2.2]

theorem fin_eq_of_val {a b : Fin network.size} (h : a.val = b.val) : a = b := Fin.ext h

/-- Over a link of `cbLinks`, the receiver reaches `sel` in any update in which the sender has
`sel` and the receiver `conn`. -/
theorem edge_sel (u v : Fin network.size) (huv : (u.val, v.val) ∈ cbLinks)
    (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w)) (hsrc : Q u .sel (Y u))
    (hconn : Q v .conn (Y v)) : Q v .sel (network.system.update v Y #[]) := by
  obtain ⟨r, hr, hrn, hrk, hract⟩ := hsrc
  obtain ⟨hlsome, -, -, hv12⟩ := cbLinks_ok _ huv
  simp only at hlsome hv12
  obtain ⟨l, hlo⟩ := Option.isSome_iff_exists.mp hlsome
  have hl : l ∈ network.routers[v].bgpLinks := by
    have := Array.mem_of_find?_eq_some hlo
    rwa [getElem!_pos network.routers v.val v.isLt] at this
  have hlu : l.sender = u.val := by simpa using Array.find?_some hlo
  -- The solver's condition: the link delivers a route within the receiver's interface.
  have hspec : LinkSpec.mk u.val v.val l.session false (role u.val, role v.val) ∈ deliverSpecs :=
    List.mem_filterMap.mpr ⟨(u.val, v.val), huv, by simp [hlo]⟩
  have hvc := deliverOk _ hspec r (fun p hp => by cases hp; exact hrn) hrk
  simp only [deliverTable, xfer] at hvc
  obtain ⟨e, he, z, hz, hzk, hznh⟩ := through_of_triple hvc
  -- The receiver's update.
  obtain ⟨st, hst, heq⟩ := update_eq v Y
  have hinv := inv_update v Y #[] rfl hY
  rw [heq] at hinv ⊢
  have hidx := index_eq v
  obtain ⟨_, _, stat, gens, _, _, hbgp, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (f_bgp v)
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes
      (network.states Y network.routers[v].index).main)
      (network.states Y network.routers[v].index).bgp cands).2 := by
    rw [← hsel]
  rw [hidx, states_eq] at hc hbest
  have hs : l.sender < network.size := sender_lt v l hl
  have hk : network.routers[l.sender]? = some network.routers[u] := by
    rw [router_get? _ hs]; simp [hlu]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hYX : network.states Y l.sender = Y u := by
    rw [show l.sender = u.val from hlu]; exact states_eq Y u
  have hxs' := hxs
  rw [hYX] at hxs'
  -- The sender sends the export of its route.
  obtain ⟨pu, hpu⟩ := Option.isSome_iff_exists.mp (f_bgp u)
  have hlk := link_facts v l hl
  simp only [linkB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hlk
  have he' : Bgp.exportRoute network.routers[u].config l.session.reverse r = .ok (some e) := by
    rw [cfg_eq u]; exact he
  have hkeep : (network.routers[u].config.exportBgpFromBgpRib &&
      (r.bgp.map (·.receivedFrom)) == some .self) = true ∨
      (Rib.ofRoutes (Y u).main).isActive r = true := by
    rcases hract with h | h
    · exact Or.inr h
    · have hx := f_export u
      simp only [Fin.getElem_fin] at hx
      exact Or.inl (by simp [hx, h])
  have hexs := exports_mem' hxs' hpu hlk.1.1.2 hr hkeep he'
  -- The receiver imports it, and its next hop resolves.
  have hz' : Bgp.importRoute network.routers[v].config l.session e = .ok (some z) := by
    rw [cfg_eq v]; exact hz
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn; rw [hznh]; simp [hconn l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hexs z hz' hres
  have hzn : z.network = FatTree.dst :=
    ((importRoute_network hz).1.trans (exportRoute_network he).1).trans hrn
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hzn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hbd : b.network = FatTree.dst := hbn.trans hyn
  rw [← hbest] at hb
  have hbP : P (role v.val) b := (Every.ofKeepsP hinv.1).2.2.1 b hb (dst_inBlock hbd)
  have hρ := role_ne _ hv12
  refine ⟨b, hb, hbd, by rw [Pk_eq_P _ _ _ hρ]; exact hbP, Or.inl ?_⟩
  -- The selected route is the only one the main RIB is offered for the destination.
  have hbnr : b.nonRouting = false := by
    clear hbest hinv
    cases hrole : role v.val <;> rw [hrole] at hbP hρ <;> simp only [P] at hbP <;>
      first | exact absurd rfl hρ | skip
    all_goals
      split at hbP
      · exact hbP.elim
      · exact hbP.2.2.2.1
  obtain ⟨others, hout, hmain'⟩ := step_main_blockP hst (blockRouterP v) (base_outside v hv12)
    (by rw [hidx, states_eq]; exact (hY v).1)
    (by intro l hl; have := f_ospfLinks v; rw [Array.size_eq_zero_iff.mp this] at hl; simp at hl)
    (by intro l hl; have := f_isisLinks v; rw [Array.size_eq_zero_iff.mp this] at hl; simp at hl)
  have hmp : (Bgp.ribSettings p).multipath = false := by
    have := f_multipath v
    rw [hp] at this
    simpa using this
  rw [hp] at hmain'
  simp only [exposed, hmp, Bool.not_false, ↓reduceIte] at hmain'
  have hbm : b ∈ mainRib (others ++ st.bgpBest.filter (!·.nonRouting)) := by
    refine mem_mainRib_of_only (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩))
      hbnr fun y hy hyn _ => ?_
    rcases Array.mem_append.mp hy with hy | hy
    · exact absurd (dst_inBlock (hyn.trans hbd)) (hout y hy)
    · have hy' := (Array.mem_filter.mp hy).1
      rw [hbest] at hy' hb
      exact best_unique hy' hb hyn
  rw [hmain']
  exact isActive_mainRib hbm

end FatTree.Guarded.K4.Proof
