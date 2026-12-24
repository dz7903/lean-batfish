import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Origin

/-!
# The invariant: every router keeps the block `dst` within its interface

`blockRouter` gives the conditions of `step_blockP` for every router: the links' conditions
come from `links_ok` (the solver, by `link_classes`), the origination of edge0_0 from
`redist_fits`, and the rest from the structural facts of `Facts`.
-/

namespace FatTree.Irregular.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

theorem triple_congr {α : Type} {x : EvalM α} {Q Q' : α → Prop} {E E' : String → Prop}
    (ht : Triple x True Q E) (hQ : ∀ a, Q a → Q' a) (hE : ∀ e, E e → E' e) :
    Triple x True Q' E' := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => hQ a (Triple.iff.mp ht trivial)
  | error m => exact Triple.iff.mpr fun _ => hE m (Triple.iff.mp ht trivial)

theorem iface_bgp {ρ : Role} {x : Route} (h : Iface ρ x) (hb : x.bgp ≠ none) : IsBgp x := by
  cases ρ <;> simp only [Iface] at h
  · rcases h.2 with h' | h'
    · exact absurd h' hb
    · exact h'.1
  all_goals first | exact h.1 | exact h

theorem iface_ne_origin {ρ : Role} {x : Route} (h : Iface ρ x) (hρ : ρ ≠ .origin) : IsBgp x := by
  cases ρ <;> simp only [Iface] at h
  · exact absurd rfl hρ
  all_goals first | exact h.1 | exact h

theorem recv_iface {ρ : Role} {x : Route} (h : Recv ρ x) : Iface ρ x := by
  cases ρ <;> first | exact h.elim | exact h

theorem isBgpRoute_of {x : Route} (h : IsBgp x) : x.isBgpRoute = true := by
  obtain ⟨h1, h2⟩ := h
  simp [Route.isBgpRoute, h1, h2]

theorem originated_iface {y : Route} (h : Originated y) : Iface .origin y :=
  ⟨h.1.2, Or.inr h⟩

theorem roleOf_12 : roleOf 12 = .origin := by decide

theorem role_origin {i : Nat} (h : roleOf i = .origin) : i = 12 := by
  unfold roleOf at h
  split at h; · cases h
  split at h; · split at h <;> cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · assumption
  · cases h

theorem bang (v : Fin network.size) : network.routers[v.val]! = network.routers[v] :=
  getElem!_pos network.routers v.val v.isLt

theorem sender_of {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    l.sender < network.size := by
  have h := Array.all_eq_true'.mp (links_chk v) l hl
  simp only [linkChk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.2

theorem link_chk {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    linkChk v.val network.routers[v] l = true :=
  Array.all_eq_true'.mp (links_chk v) l hl

theorem k_of {l : BgpLink} {k : Router} (hk : network.routers[l.sender]? = some k) :
    k = network.routers[l.sender]! := by
  rw [getElem!_def, hk]

/-- The link of `l` in the table. -/
theorem spec_mem (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    ({ sender := l.sender, receiver := v.val, session := l.session, main := false
       label := ⟨roleOf l.sender, roleOf v.val, delivers l.sender v.val⟩ } : LinkSpec Label) ∈
      table.links := by
  simp only [table, specs, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map]
  refine ⟨v.val, v.isLt, Or.inl ⟨l, ?_, rfl⟩⟩
  rw [bang]
  exact Array.mem_toList_iff.mpr hl

/-- The main-RIB link of `l` in the table, for a link from the origin. -/
theorem spec_main_mem (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (ho : roleOf l.sender = .origin) :
    ({ sender := l.sender, receiver := v.val, session := l.session, main := true
       label := ⟨.origin, roleOf v.val, false⟩ } : LinkSpec Label) ∈ table.links := by
  simp only [table, specs, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_filterMap]
  refine ⟨v.val, v.isLt, Or.inr ⟨l, ?_, by simp [ho]⟩⟩
  rw [bang]
  exact Array.mem_toList_iff.mpr hl

theorem vc (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (x : Route) (hn : x.network = dst)
    (hpre : pre ⟨roleOf l.sender, roleOf v.val, delivers l.sender v.val⟩ x) :
    Triple (transfer network.routers[l.sender]!.config network.routers[v].config l.session x) True
      (post ⟨roleOf l.sender, roleOf v.val, delivers l.sender v.val⟩ l.session.remoteIp)
      (err ⟨roleOf l.sender, roleOf v.val, delivers l.sender v.val⟩) := by
  have h := links_ok _ (spec_mem v hl) x (fun p hp => by
    simp only [table, Option.some.injEq] at hp; rw [← hp]; exact hn) hpre
  simp only [table, xfer, bang] at h
  exact h

theorem vc_main (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (ho : roleOf l.sender = .origin) (x : Route) (hn : x.network = dst) (hx : Iface .origin x) :
    Triple (transferMain network.routers[l.sender]!.config network.routers[v].config l.session x)
      True (post ⟨.origin, roleOf v.val, false⟩ l.session.remoteIp)
      (err ⟨.origin, roleOf v.val, false⟩) := by
  have h := links_ok _ (spec_main_mem v hl ho) x (fun p hp => by
    simp only [table, Option.some.injEq] at hp; rw [← hp]; exact hn) ⟨hx, fun h => by cases h⟩
  simp only [table, xfer, bang] at h
  exact h

theorem post_all {lab : Label} {ip : Ip} {o : Option Route} (h : post lab ip o) :
    ∀ z, o = some z → Recv lab.dst z := by
  unfold post at h
  split at h
  · obtain ⟨z', rfl, hz', _⟩ := h
    intro z hz
    cases hz
    exact hz'
  · exact h

/-- What a router receives over a link fits what it may receive. -/
theorem send (v : Fin network.size) : ∀ l ∈ network.routers[v].bgpLinks, ∀ k,
    network.routers[l.sender]? = some k → ∀ x, P l.sender x → InBlock block x →
    SendFitsP block (Recv (roleOf v.val)) k l.session.reverse network.routers[v].config
      l.session x := by
  intro l hl k hk x hx hin
  have hk' := k_of hk
  have hn : x.network = dst := by simpa [InBlock, block] using hin
  by_cases hb : x.bgp = none
  · refine sendFitsP_of_main (cu := network.routers[l.sender]!.config) (by rw [hk'])
      (triple_bgp_none hb) ?_
    intro _
    by_cases ho : roleOf l.sender = .origin
    · have hx' : Iface .origin x := by simpa [P, ho] using hx
      refine ⟨hx'.1, ?_⟩
      exact triple_congr (vc_main v hl ho x hn hx') (fun _ h => post_all h) (fun _ _ => trivial)
    · exact absurd (iface_ne_origin hx ho).1 (by simp [hb])
  · have hbgp := iface_bgp hx hb
    refine sendFitsP_of_bgp (cu := network.routers[l.sender]!.config) (by rw [hk'])
      (isBgpRoute_of hbgp) ?_
    exact triple_congr (vc v hl x hn ⟨hx, fun _ => hbgp⟩) (fun _ h => post_all h)
      (fun _ _ => trivial)

/-- What edge0_0 redistributes, and nothing else does. -/
theorem origination (v : Fin network.size) : ∀ p, network.routers[v].bgp = some p →
    ∀ name mech, (name, mech) ∈ bgpOrigination network.routers[v].config p →
    ∀ pol, name.bind network.routers[v].config.routingPolicies.find? = some pol →
    ∀ x, P v.val x → InBlock block x → ∀ y,
      Bgp.redistribute network.routers[v].config p pol mech x = .ok (some y) →
        roleOf v.val = .origin ∧ Originated y := by
  intro p hp name mech hnm pol hpol x hx hin y hy
  have hn : x.network = dst := by simpa [InBlock, block] using hin
  by_cases hb : x.bgp = none
  · by_cases ho : roleOf v.val = .origin
    · have h12 := role_origin ho
      have hc := originChk_ok v h12
      simp only [originChk, hp, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
      obtain ⟨⟨⟨_, hexp⟩, hred, hind⟩, _⟩ := hc
      simp only [bgpOrigination, hexp, ↓reduceIte, List.mem_cons, Prod.mk.injEq,
        List.not_mem_nil, or_false] at hnm
      rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hred, config_12 v h12] at hpol
        simp only [Option.bind_some, find_12, Option.some.injEq] at hpol
        subst hpol
        have ht := redist_fits network.routers[v].config (by rw [config_12 v h12]; exact fmt_12)
          p x hn
        exact ⟨ho, of_triple ht hy y rfl⟩
      · rw [hind] at hpol
        cases hpol
    · exact absurd (iface_ne_origin hx ho).1 (by simp [hb])
  · rw [redistribute_bgp (isBgpRoute_of (iface_bgp hx hb))] at hy
    cases hy

theorem keeps_states {Y : Fin network.size → RouterState}
    (hY : ∀ w : Fin network.size, KeepsBlockP block (P w.val) (Y w)) (k : Nat) :
    KeepsBlockP block (P k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlockP_empty

/-- **The conditions of `step_blockP`** for every router. -/
theorem blockRouter (v : Fin network.size) :
    BlockRouterP network block P (fun _ _ _ => False) network.routers[v] := by
  have hidx := index_eq v
  refine ⟨?_, statics_ok v, generated_ok v, ospfLocal_ok v, isisLocal1_ok v, isisLocal2_ok v,
    ?_, ?_, ?_⟩
  · intro y hy hin
    have h := Array.all_eq_true'.mp (base_ok v) y hy
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
      Bool.not_eq_true'] at h
    rcases h with h | ⟨⟨h12, hb⟩, hg⟩
    · exact absurd hin (outside_of_outsideB h)
    · rw [hidx, h12]
      exact ⟨hg, Or.inl hb⟩
  · unfold OspfOwnP
    rw [Option.isNone_iff_eq_none.mp (ospf_none v)]
    trivial
  · unfold IsisOwnP
    rw [Option.isNone_iff_eq_none.mp (isis_none v)]
    trivial
  · refine ⟨ann_ok v, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      have h := aggs_ok v
      rw [hp] at h
      exact h
    · intro p hp name mech hnm pol hpol x hx hin y hy _
      rw [hidx] at hx ⊢
      have hy' := origination v p hp name mech hnm pol hpol x hx hin y hy
      simp only [P, hy'.1]
      exact originated_iface hy'.2
    · intro ip s hs
      have h := ext_empty v
      simp only [Array.isEmpty_iff] at h
      simp only [Fin.getElem_fin] at h hs
      rw [h] at hs
      simp at hs
    · intro l hl k _
      have h := link_chk hl
      simp only [linkChk, Bool.and_eq_true, Bool.not_eq_true'] at h
      exact h.1.1.1.2
    · intro l hl k _
      have h := link_chk hl
      simp only [linkChk, Bool.and_eq_true] at h
      exact h.1.2
    · intro l hl k hk x hx hin
      rw [hidx]
      exact (send v l hl k hk x hx hin).mono fun _ h => recv_iface h

end FatTree.Irregular.K4.Sol
