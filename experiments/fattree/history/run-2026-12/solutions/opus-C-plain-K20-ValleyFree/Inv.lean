import experiments.fattree.runs.trial.Vcs
import experiments.fattree.runs.trial.Facts

/-!
# The invariant: every router keeps `dst` in its interface

`inv_update`: an update keeps every router's routes for `dst` within the interface of its role
(`KeepsBlockP`, from `step_blockP` and the link conditions the solver proved), and its routes
usable for forwarding (`AllFwd`).
-/

namespace FatTree.Plain.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

abbrev n := net.size


/-- The block: the destination. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

theorem inBlock_iff {r : Route} : InBlock blk r ↔ r.network = FatTree.dst := by
  simp [InBlock, blk]

/-- The interface of router `i`. -/
def Pif (i : Nat) : Route → Prop := Iface (roleOf i)

/-- The invariant of router `v`. -/
def Inv (v : Fin n) (X : RouterState) : Prop := KeepsBlockP blk (Pif v.val) X ∧ AllFwd X

theorem states_lt (Y : Fin n → RouterState) {k : Nat} (hk : k < n) :
    net.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

theorem states_fin (Y : Fin n → RouterState) (v : Fin n) : net.states Y v.val = Y v :=
  states_lt Y v.isLt

/-! ## Facts of a router -/

section
variable (v : Fin n)

theorem f_index : net.routers[v].index = v.val := by
  have := (facts_and v).1; simpa [fIndex] using this

theorem f_noIgp : net.routers[v].ospf = none ∧ net.routers[v].isis = none ∧
    net.routers[v].ospfLinks = #[] ∧ net.routers[v].isisLinks = #[] ∧
    net.routers[v].ospfLocal = #[] ∧ net.routers[v].isisLocal1 = #[] ∧
    net.routers[v].isisLocal2 = #[] := by
  have := (facts_and v).2.1; simpa [fNoIgp, Option.isNone_iff_eq_none, Array.isEmpty_iff, and_assoc] using this

theorem f_noExt : net.routers[v].externalPeers = #[] ∧ net.routers[v].announcements = #[] ∧
    net.routers[v].addPathSessions = #[] ∧ net.routers[v].conditionalStatics = #[] ∧
    net.routers[v].vrf.generatedRoutes = #[] := by
  have := (facts_and v).2.2.1; simpa [fNoExt, Array.isEmpty_iff, and_assoc] using this

theorem f_cfg : net.routers[v].config.exportBgpFromBgpRib = true ∧
    Policy.useOutputAttributesFor net.routers[v].config = false := by
  have := (facts_and v).2.2.2.1; simpa [fCfg] using this

theorem f_bgp : ∃ p, net.routers[v].bgp = some p ∧ p.aggregates = #[] ∧
    (Bgp.ribSettings p).multipath = false := by
  have := (facts_and v).2.2.2.2.1
  unfold fBgp at this
  split at this
  · rename_i p hp
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at this
    exact ⟨p, hp, this.1, this.2⟩
  · cases this

theorem f_link {l : BgpLink} (hl : l ∈ net.routers[v].bgpLinks) :
    l.sender < n ∧ l.sender ≠ v.val ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
    (∃ y ∈ net.routers[v].base, y.nonRouting = false ∧
      y.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩) ∧
    (∀ l' ∈ net.routers[v].bgpLinks, l.session.remoteIp = l'.session.remoteIp →
      l.sender = l'.sender) := by
  have := (facts_and v).2.2.2.2.2.1 l hl
  simp only [fLink, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
    Array.isEmpty_iff, Array.any_eq_true', Array.all_eq_true', Bool.or_eq_true, beq_iff_eq] at this
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨y, hy, hy1, hy2⟩⟩, h6⟩ := this
  refine ⟨by show l.sender < net.size; rw [net_eq]; exact h1, h2, h3, h4, ⟨y, hy, hy1, hy2⟩, ?_⟩
  intro l' hl' he
  rcases h6 l' hl' with h | h
  · exact absurd he h
  · exact h

theorem f_base : (∀ y ∈ net.routers[v].base, y.network = FatTree.dst →
      v.val = 300 ∧ y.bgp = none ∧ y.protocol = .connected ∧ y.generated = false ∧
        y.nonRouting = false) ∧
    (v.val = 300 → ∃ y ∈ net.routers[v].base, y.network = FatTree.dst) := by
  have := (facts_and v).2.2.2.2.2.2.1
  simp only [fBase, Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true', Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at this
  obtain ⟨h1, h2⟩ := this
  refine ⟨fun y hy hn => ?_, fun h300 => ?_⟩
  · rcases h1 y hy with h | h
    · exact absurd hn h
    · exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · rcases h2 with h | h
    · exact absurd h300 h
    · exact h

theorem f_role : roleOf v.val = .e00 ↔ v.val = 300 := by
  have := (facts_and v).2.2.2.2.2.2.2
  simp only [fRole] at this
  by_cases h1 : roleOf v.val = .e00 <;> by_cases h2 : v.val = 300 <;> simp_all
end

/-! ## Interfaces -/

theorem iface_isBgp {ρ : Role} (hρ : ρ ≠ .e00) {x : Route} (hx : Iface ρ x) :
    x.isBgpRoute = true ∧ x.bgp.isSome = true := by
  have key : x.generated = false ∧ Bgp.AsPath.containsAs x.asPath originAs = true := by
    cases ρ <;> first | exact absurd rfl hρ | exact ⟨hx.1, hx.2.2.2.2.2.2.2.1⟩
  obtain ⟨hg, hc⟩ := key
  cases hb : x.bgp with
  | none =>
    simp [Route.asPath, hb, Bgp.AsPath.containsAs] at hc
  | some a => simp [Route.isBgpRoute, hb, hg]

theorem iface_learned {ρ : Role} (hρ : ρ ≠ .e00) {x : Route} (hx : Iface ρ x) :
    (x.bgp.getD {}).isTrackableLocal = false ∧ x.nonRouting = false := by
  have key : (x.bgp.getD {}).originMechanism = .learned ∧ x.nonRouting = false := by
    cases ρ <;> first | exact absurd rfl hρ | exact ⟨hx.2.2.2.2.2.1, hx.2.1⟩
  refine ⟨?_, key.2⟩
  simp [BgpAttrs.isTrackableLocal, key.1]

theorem iface_e00_path {x : Route} (hx : Iface .e00 x) : x.asPath = #[] :=
  (AsPath.render_eq_empty_iff _).mp hx.2.1

/-! ## The tables' links -/

theorem mem_links (v : Fin n) {l : BgpLink} (hl : l ∈ net.routers[v].bgpLinks) :
    ({ sender := l.sender, receiver := v.val, session := l.session,
       label := (roleOf l.sender, roleOf v.val) } : LinkSpec Label) ∈ links := by
  unfold links
  rw [← net_eq]
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨v.val, v.isLt, l, ?_, rfl⟩
  rw [getElem!_pos net.routers v.val v.isLt]
  exact Array.mem_toList_iff.mpr hl

theorem cfgOf_eq (u : Fin n) : cfgOf u.val = net.routers[u].config := by
  unfold cfgOf; rw [← net_eq, getElem!_pos net.routers u.val u.isLt]; simp

theorem sender_router {v : Fin n} {l : BgpLink} (hl : l ∈ net.routers[v].bgpLinks) {k : Router}
    (hk : net.routers[l.sender]? = some k) :
    ∃ hu : l.sender < n, k = net.routers[(⟨l.sender, hu⟩ : Fin n)] := by
  have hu := (f_link v hl).1
  refine ⟨hu, ?_⟩
  rw [Array.getElem?_eq_getElem hu] at hk
  exact (Option.some.inj hk).symm

/-- What a neighbor sends of a route of its interface fits the receiver's interface, with the
address it is heard from. -/
theorem send_keep (v : Fin n) {l : BgpLink} (hl : l ∈ net.routers[v].bgpLinks) {k : Router}
    (hk : net.routers[l.sender]? = some k) {x : Route} (hx : Pif l.sender x)
    (hxn : x.network = FatTree.dst) :
    SendFitsP blk (fun z => Iface (roleOf v.val) z ∧
        (z.bgp.getD ({} : BgpAttrs)).receivedFrom = ReceivedFrom.ip l.session.remoteIp)
      k l.session.reverse net.routers[v].config l.session x := by
  obtain ⟨hu, hkeq⟩ := sender_router hl hk
  have hcu : k.config = cfgOf l.sender := by rw [hkeq]; exact (cfgOf_eq _).symm
  have hcv : net.routers[v].config = cfgOf v.val := (cfgOf_eq v).symm
  rw [hcv]
  have hmem := mem_links v hl
  refine sendFitsP_of_main hcu ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      have hmem' : LinkSpec.mk l.sender v.val l.session false
          (roleOf l.sender, roleOf v.val) ∈ keepTable.links := by
        unfold keepTable; exact hmem
      have hvc : keepTable.Vc (LinkSpec.mk l.sender v.val l.session false
          (roleOf l.sender, roleOf v.val)) := keep_vc _ hmem'
      have hpre : keepTable.Pre (roleOf l.sender, roleOf v.val) x := by
        show x.bgp.isSome = true ∧ Iface (roleOf l.sender) x
        exact ⟨by simp [hb], hx⟩
      exact hvc x (by intro p hp; cases hp; exact hxn) hpre
  · intro hnb
    have hg : x.generated = false := by
      unfold Pif at hx
      cases h : roleOf l.sender <;> rw [h] at hx <;> exact hx.1
    refine ⟨hg, ?_⟩
    have hb : x.bgp = none := by
      cases hb : x.bgp with
      | none => rfl
      | some a => simp [Route.isBgpRoute, hb, hg] at hnb
    have he : roleOf l.sender = .e00 := by
      by_cases hne : roleOf l.sender = .e00
      · exact hne
      · exact absurd (iface_isBgp hne hx).1 (by rw [hnb]; simp)
    have h300 : l.sender = 300 := (f_role ⟨l.sender, hu⟩).mp he
    have hmm : LinkSpec.mk l.sender v.val l.session true (roleOf l.sender, roleOf v.val) ∈
        mainLinks := by
      unfold mainLinks
      simp only [List.mem_filterMap]
      exact ⟨_, hmem, by simp [h300]⟩
    have hvc : mainTable.Vc (LinkSpec.mk l.sender v.val l.session true
        (roleOf l.sender, roleOf v.val)) := main_vc _ hmm
    have hpre : mainTable.Pre (roleOf l.sender, roleOf v.val) x := by
      show x.bgp = none ∧ Iface (roleOf l.sender) x
      exact ⟨hb, hx⟩
    have ht : Triple (transferMain (cfgOf l.sender) (cfgOf v.val) l.session x) True
        (fun o => ∀ z, o = some z → Iface (roleOf v.val) z ∧
          (z.bgp.getD {}).receivedFrom = .ip l.session.remoteIp ∧
          z.asPath.length = (roleOf v.val).d) (fun _ => True) :=
      hvc x (by intro p hp; cases hp; exact hxn) hpre
    exact triple_mono ht (fun o h z hz => ⟨(h z hz).1, (h z hz).2.1⟩)

/-! ## edge0_0's redistribution -/

theorem fin300 {v : Fin n} (h : v.val = 300) : network.routers[300]! = net.routers[v] := by
  rw [← net_eq, ← h, getElem!_pos net.routers v.val v.isLt]; rfl

theorem red300' {v : Fin n} (h : v.val = 300) {p : BgpProcess} (hp : net.routers[v].bgp = some p) :
    p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
      p.independentNetworkPolicy = none := by
  have h1 := red300
  rw [fin300 h, hp] at h1
  simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none] at h1
  exact h1

theorem redPolicy' {v : Fin n} (h : v.val = 300) :
    net.routers[v].config.routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" =
      some redPol := by
  rw [← fin300 h]
  exact red_policy

/-! ## The conditions on each router -/


theorem blockRouterP (v : Fin n) :
    BlockRouterP net blk Pif (fun _ _ _ => False) net.routers[v] where
  base := by
    intro y hy hin
    rw [f_index]
    obtain ⟨h300, hb, hp, hg, _⟩ := (f_base v).1 y hy (inBlock_iff.mp hin)
    unfold Pif
    rw [(f_role v).mpr h300]
    refine ⟨hg, ?_, ?_, fun _ => hp, Or.inl hb, ?_⟩
    · simp [Route.asPath, hb, AsPath.render]
    · simp [hb]
    · simp only [Exportable, hb, Option.getD_none]
      exact ⟨by simp [CommunitySet.contains], by simp [CommunitySet.contains]⟩
  statics := by rw [(f_noExt v).2.2.2.1]; simp
  generated := by rw [(f_noExt v).2.2.2.2]; simp
  ospfLocal := by rw [(f_noIgp v).2.2.2.2.1]; simp
  isisLocal1 := by rw [(f_noIgp v).2.2.2.2.2.1]; simp
  isisLocal2 := by rw [(f_noIgp v).2.2.2.2.2.2]; simp
  ospfOwn := by unfold OspfOwnP; rw [(f_noIgp v).1]; trivial
  isisOwn := by unfold IsisOwnP; rw [(f_noIgp v).2.1]; trivial
  bgp := {
    announcements := by rw [(f_noExt v).2.1]; simp
    aggregates := by
      intro p hp
      obtain ⟨p', hp', hagg, _⟩ := f_bgp v
      rw [hp] at hp'; cases hp'; rw [hagg]; simp
    origination := by
      intro p hp name mech hmem pol hpol x hx hin
      rw [f_index] at hx ⊢
      by_cases h300 : v.val = 300
      · obtain ⟨hr, hi⟩ := red300' h300 hp
        have hexp := (f_cfg v).1
        simp only [bgpOrigination, hexp, ↓reduceIte, hr, hi, List.mem_cons, Prod.mk.injEq,
          List.mem_nil_iff, or_false] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [Option.bind_some, redPolicy' h300, Option.some.injEq] at hpol
          subst hpol
          unfold Pif at hx
          rw [(f_role v).mpr h300] at hx
          intro y hy _
          unfold Pif
          rw [(f_role v).mpr h300]
          exact (of_triple (red_fits _ (f_cfg v).2 p x hx (inBlock_iff.mp hin)) hy y rfl).1
        · simp at hpol
      · have hne : roleOf v.val ≠ .e00 := fun h => h300 ((f_role v).mp h)
        have hb := (iface_isBgp hne hx).1
        intro y hy
        rw [redistribute_bgpRoute hb] at hy
        cases hy
    external := by
      intro ip s hs
      rw [(f_noExt v).1] at hs
      simp at hs
    addPaths := fun l hl _ _ => (f_link v hl).2.2.1
    generated := by
      intro l hl _ _
      rw [(f_link v hl).2.2.2.1]; simp
    send := by
      intro l hl k hk x hx hin
      rw [f_index]
      exact (send_keep v hl hk hx (inBlock_iff.mp hin)).mono fun z h => h.1 }

/-! ## The invariant -/

theorem stepCheck_net : net.stepCheck = true := by rw [net_eq]; exact stepCheck_ok

theorem fwd_net (v : Fin n) : fwdRouterB net.routers[v] = true := by
  have h := fwd_ok
  rw [← net_eq] at h
  exact Array.all_eq_true'.mp h _ (Array.getElem_mem _)

theorem allFwd_states (Y : Fin n → RouterState) (hY : ∀ w, AllFwd (Y w)) (k : Nat) :
    AllFwd (net.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · intro y hy
    simp [RouterState.routes] at hy

theorem update_eq (v : Fin n) (Y : Fin n → RouterState) {x : Input} (hx : FatTree.Quiet net v x) :
    ∃ st, net.routers[v].step net.routers (net.states Y) x = .ok st ∧
      net.system.update v Y x = st :=
  update_ok net stepCheck_net v Y x (by intro a ha; rw [hx] at ha; simp at ha)

theorem inv_update (v : Fin n) (Y : Fin n → RouterState) (x : Input) (hx : FatTree.Quiet net v x)
    (hY : ∀ w, Inv w (Y w)) : Inv v (net.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y hx
  rw [heq]
  refine ⟨?_, ?_⟩
  · have h := step_blockP (M := fun _ _ _ => False) hst (blockRouterP v) ?_ ?_ ?_ ?_ ?_
    · rw [f_index] at h; exact h
    · rw [f_index, states_fin]; exact (hY v).1
    · intro a ha; rw [hx] at ha; simp at ha
    · intro l hl; rw [(f_noIgp v).2.2.1] at hl; simp at hl
    · intro l hl; rw [(f_noIgp v).2.2.2.1] at hl; simp at hl
    · intro l hl
      have hu := (f_link v hl).1
      rw [states_lt Y hu]
      exact (hY _).1
  · exact step_fwd hst (fwd_net v) (allFwd_states Y (fun w => (hY w).2))
      (by intro a ha; rw [hx] at ha; simp at ha)

theorem inv_empty (v : Fin n) : Inv v {} :=
  ⟨keepsBlockP_empty, by intro y hy; simp [RouterState.routes] at hy⟩

end FatTree.Plain.K20.Sol
