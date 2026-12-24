import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Origin
import experiments.fattree.runs.trial.Lemmas

/-!
# The proof: the invariant, the converged predicates and the CB-graph
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

attribute [local irreducible] network

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 100000

/-- The routes router `i` may hold for the destination: its interface. -/
def P (i : Nat) : Route → Prop := Iface (roleOf i)

/-- What the WAN may announce in the block: anything. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => True

/-! ## Facts about each router -/

theorem fact {f : Router → Bool} (h : network.routers.all f = true) (v : Fin network.size) :
    f network.routers[v] = true :=
  Array.all_eq_true'.mp h _ (Array.getElem_mem _)

theorem ridx (v : Fin network.size) : network.routers[v].index = v.val := by
  have h := List.all_eq_true.mp index_ok v.val (List.mem_range.mpr v.isLt)
  rw [Array.getElem?_eq_getElem v.isLt] at h
  simpa using h

theorem routers_get (v : Fin network.size) : network.routers[v.val]? = some network.routers[v] :=
  Array.getElem?_eq_getElem v.isLt

theorem role_e00_iff (v : Nat) (hv : v < network.size) : roleOf v = .e00 ↔ v = 108 := by
  have h := List.all_eq_true.mp role_e00 v (List.mem_range.mpr hv)
  cases h1 : (roleOf v == .e00) <;> cases h2 : (v == 108) <;> simp_all

theorem inBlock_iff {r : Route} : InBlock block r ↔ r.network = FatTree.dst := by
  simp [InBlock, block]

/-- The interfaces of the roles other than `edge0_0`: routing BGP routes. -/
theorem iface_bgp {R : Role} (hR : R ≠ .e00) {x : Route} (h : Iface R x) :
    (∃ a, x.bgp = some a) ∧ x.generated = false ∧ x.admin = 20 ∧ x.metric = 0 ∧
      x.nonRouting = false := by
  cases R <;> simp only [Iface, Std] at h
  · exact absurd rfl hR
  all_goals exact ⟨h.2.elim fun a ha => ⟨a, ha.1⟩, h.1.2.2.2, h.1.1, h.1.2.1, h.1.2.2.1⟩

theorem isBgp_of_iface {R : Role} (hR : R ≠ .e00) {x : Route} (h : Iface R x) :
    x.isBgpRoute = true := by
  obtain ⟨⟨a, ha⟩, hg, -⟩ := iface_bgp hR h
  simp [Route.isBgpRoute, ha, hg]

/-! ## The labels of the links -/

theorem pre_of (u : Nat) (Ru Rv : Role) {x : Route} (hx : Iface Ru x) (hb : ∃ a, x.bgp = some a) :
    Pre (lblOf u Ru Rv) x := by
  cases Ru <;> cases Rv <;> (try exact hx) <;> (try exact hb) <;> (try exact ⟨hb, hx⟩)
  all_goals (simp only [lblOf]; split <;> first | exact hx | exact hb)

theorem post_of (u : Nat) (Ru Rv : Role) {ip : Ip} {o : Option Route}
    (h : Post (lblOf u Ru Rv) ip o) : ∀ z, o = some z → Iface Rv z := by
  intro z hz
  subst hz
  cases Ru <;> cases Rv
  all_goals (simp only [lblOf] at h)
  all_goals (try (rename_i g1 g2; by_cases hg : g1 = g2 <;> simp only [hg, ↓reduceIte] at h))
  all_goals (simp only [Post, Gets] at h)
  all_goals first
    | (obtain ⟨z', hz', hi, -⟩ := h; cases hz'; subst_vars; exact hi)
    | cases h

theorem err_of {α : Type} {x : EvalM α} {Q : α → Prop} {E : String → Prop}
    (h : Triple x True Q E) : Triple x True Q (fun _ => True) := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => Triple.iff.mp h trivial
  | error m => exact Triple.iff.mpr fun _ => trivial

/-! ## The links' conditions, from `link_classes` -/

/-- Router `v`. -/
def rt (v : Fin network.size) : Router := network.routers[v]

theorem rt_get (v : Fin network.size) : network.routers[v.val]? = some (rt v) :=
  Array.getElem?_eq_getElem v.isLt

theorem rt_index (v : Fin network.size) : (rt v).index = v.val := ridx v

theorem rt_mem (v : Fin network.size) : rt v ∈ network.routers := Array.getElem_mem _

theorem rfact {f : Router → Bool} (h : network.routers.all f = true) (v : Fin network.size) :
    f (rt v) = true := fact h v

/-- The link of router `v` from `l.sender`, as the table lists it. -/
def specOf (v : Nat) (l : BgpLink) : LinkSpec Lbl :=
  { sender := l.sender, receiver := v, session := l.session,
    label := lblOf l.sender (roleOf l.sender) (roleOf v) }

def specMain (v : Nat) (l : BgpLink) : LinkSpec Lbl :=
  { sender := l.sender, receiver := v, session := l.session, main := true, label := .e00main }

theorem cfgOf_eq {u : Nat} {k : Router} (hk : network.routers[u]? = some k) : cfgOf u = k.config := by
  simp [cfgOf, hk]

/-- The condition of the link from `l.sender` to router `v`, from the solver. -/
theorem link_vc (v : Fin network.size) {l : BgpLink} (hl : l ∈ (rt v).bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route}
    (hx : x.network = FatTree.dst) (hpre : Pre (lblOf l.sender (roleOf l.sender) (roleOf v)) x) :
    Triple (transfer k.config (rt v).config l.session x) True
      (Post (lblOf l.sender (roleOf l.sender) (roleOf v)) l.session.remoteIp)
      (Err (lblOf l.sender (roleOf l.sender) (roleOf v))) := by
  have hmem : specOf (rt v).index l ∈ table.links :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨rt v, Array.mem_toList_iff.mpr (rt_mem v),
      List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩⟩)
  rw [rt_index] at hmem
  have h := keeps _ hmem x (fun p hp => by cases hp; exact hx)
  have hc : cfgOf v.val = (rt v).config := cfgOf_eq (rt_get v)
  simp only [table, specOf, xfer, cfgOf_eq hk, hc] at h
  exact h hpre

/-- The condition of the direct export of `edge0_0`'s main-RIB routes, from the solver. -/
theorem link_vc_main (v : Fin network.size) {l : BgpLink} (hl : l ∈ (rt v).bgpLinks)
    (he : roleOf l.sender = .e00)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route}
    (hx : x.network = FatTree.dst) (hpre : x.bgp = none ∧ Iface .e00 x) :
    Triple (transferMain k.config (rt v).config l.session x) True
      (fun o => ∀ z, o = some z → Iface .a0 z) (fun _ => True) := by
  have hmem : specMain (rt v).index l ∈ table.links := by
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨rt v,
      Array.mem_toList_iff.mpr (rt_mem v), List.mem_map.mpr ⟨l, ?_, rfl⟩⟩)
    exact List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hl, by simp [he]⟩
  rw [rt_index] at hmem
  have h := keeps _ hmem x (fun p hp => by cases hp; exact hx)
  have hc : cfgOf v.val = (rt v).config := cfgOf_eq (rt_get v)
  simp only [table, specMain, xfer, cfgOf_eq hk, hc] at h
  exact h hpre

/-- What a neighbor sends router `v` of a route of its interface fits `Q`, when the posts of
the link's label say so. -/
theorem send_fits (v : Fin network.size) (Q : Route → Prop)
    (hQ : ∀ l ∈ (rt v).bgpLinks, ∀ ip o,
      Post (lblOf l.sender (roleOf l.sender) (roleOf v)) ip o → ∀ z, o = some z → Q z)
    (hQm : roleOf v = .a0 → ∀ z, Iface .a0 z → Q z) :
    ∀ l ∈ (rt v).bgpLinks, ∀ k, network.routers[l.sender]? = some k →
      ∀ x, P l.sender x → InBlock block x →
      SendFitsP block Q k l.session.reverse (rt v).config l.session x := by
  intro l hl k hk x hx hin
  have hxn : x.network = FatTree.dst := inBlock_iff.mp hin
  refine sendFitsP_of_main rfl ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      have ht := link_vc v hl hk hxn (pre_of _ _ _ hx ⟨a, hb⟩)
      exact err_of (triple_mono ht (hQ l hl _))
  · intro hnb
    have he : roleOf l.sender = .e00 := by
      by_cases hne : roleOf l.sender = .e00
      · exact hne
      · have := isBgp_of_iface hne hx
        rw [hnb] at this
        cases this
    have hx' : Iface .e00 x := he ▸ hx
    have hg : x.generated = false := hx'.2.1
    have hb : x.bgp = none := by
      simp only [Route.isBgpRoute, hg, Bool.not_false, Bool.and_true] at hnb
      cases h : x.bgp with
      | none => rfl
      | some _ => rw [h] at hnb; cases hnb
    refine ⟨hg, ?_⟩
    have ha0 : roleOf v = .a0 := by
      have := Array.all_eq_true_iff_forall_mem.mp (rfact f_e00nbr v) l hl
      rw [rt_index] at this
      simpa [he] using this
    exact triple_mono (link_vc_main v hl he hk hxn ⟨hb, hx'⟩) fun o h z hz => hQm ha0 z (h z hz)

theorem rt_108 (v : Fin network.size) (hv : v.val = 108) :
    ∃ h : 108 < network.size, rt v = network.routers[108]'h := by
  obtain ⟨vv, hvv⟩ := v
  simp only at hv
  subst hv
  exact ⟨hvv, rfl⟩

/-- Router `v`'s redistribution into BGP of a route of its interface fits `Q`. -/
theorem origin_fits (v : Fin network.size) (Q : Route → Prop)
    (hQ : roleOf v = .e00 → ∀ z, Iface .e00 z ∧ (∃ a, z.bgp = some a) → Q z) :
    ∀ p, (rt v).bgp = some p → ∀ name mech, (name, mech) ∈ bgpOrigination (rt v).config p →
      ∀ pol, name.bind (rt v).config.routingPolicies.find? = some pol →
      ∀ x, P v x → InBlock block x →
      FitsOptP block Q (Bgp.redistribute (rt v).config p pol mech x) := by
  intro p hp name mech hnm pol hpol x hx hin
  by_cases hb : x.isBgpRoute = true
  · intro y hy; rw [redistribute_bgp hb] at hy; cases hy
  have he : roleOf v = .e00 := by
    by_cases hne : roleOf v = .e00
    · exact hne
    · exact absurd (isBgp_of_iface hne hx) hb
  have hx' : Iface .e00 x := he ▸ hx
  have hg : x.generated = false := hx'.2.1
  have hxb : x.bgp = none := by
    simp only [Route.isBgpRoute, hg, Bool.not_false, Bool.and_true] at hb
    cases h : x.bgp with
    | none => rfl
    | some _ => rw [h] at hb; simp at hb
  obtain ⟨h108, hrt⟩ := rt_108 v ((role_e00_iff v.val v.isLt).mp he)
  have hok := e00_ok
  rw [Array.getElem?_eq_getElem h108] at hok
  simp only [Option.map_some, Option.some.injEq, e00Ok, Bool.and_eq_true] at hok
  rw [hrt] at hp hnm hpol
  rw [hp] at hok
  simp only [beq_iff_eq] at hok
  rw [hok.1] at hnm
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
  rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [Option.bind_some] at hpol
    rw [e00_find h108] at hpol
    cases hpol
    rw [hrt]
    have ht := e00_redist_fits (network.routers[108]'h108).config p x hx' hxb (inBlock_iff.mp hin)
    exact fitsOptP_of_triple (triple_mono ht fun o h z hz => hQ he z (h z hz))
  · simp at hpol

/-- Router `v` imports nothing for the destination from the WAN. -/
theorem ext_fits (v : Fin network.size) (Q : Route → Prop) :
    ∀ ip s, (ip, s) ∈ (rt v).externalPeers → ∀ x, M v ip x → InBlock block x →
      FitsOptP block Q (Bgp.importRoute (rt v).config s x) := by
  intro ip s hs x _ hin y hy
  have h := Array.all_eq_true_iff_forall_mem.mp (rfact f_ext v) (ip, s) hs
  exact absurd hy (import_none_of_rejects h (inBlock_iff.mp hin))

theorem link_fact (v : Fin network.size) {l : BgpLink} (hl : l ∈ (rt v).bgpLinks) {k : Router}
    (hk : network.routers[l.sender]? = some k) :
    l.session.reverse.additionalPaths = false ∧
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true := by
  have h := Array.all_eq_true_iff_forall_mem.mp (rfact f_links v) l hl
  rw [hk] at h
  simpa using h

theorem others_fact (v : Fin network.size) :
    (rt v).conditionalStatics.all (outsideB block ·.network) = true ∧
    (rt v).vrf.generatedRoutes.all (outsideB block ·.network) = true ∧
    (rt v).ospfLocal.all (outsideB block ·.network) = true ∧
    (rt v).isisLocal1.all (outsideB block ·.network) = true ∧
    (rt v).isisLocal2.all (outsideB block ·.network) = true ∧
    (rt v).announcements.all (outsideB block ·.network) = true := by
  have h := rfact f_others v
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem bgp_fact (v : Fin network.size) : ∃ p, (rt v).bgp = some p ∧
    (Bgp.ribSettings p).multipath = false ∧ p.aggregates.all (outsideB block ·.network) = true := by
  have h := rfact f_bgp v
  revert h
  cases (rt v).bgp with
  | none => simp
  | some p => intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨p, rfl, h⟩

/-- **The conditions on each router** for the invariant. -/
theorem block_router (v : Fin network.size) : BlockRouterP network block P M (rt v) := by
  obtain ⟨hs, hg, hol, hi1, hi2, hann⟩ := others_fact v
  have hidx := rt_index v
  refine ⟨?_, hs, hg, hol, hi1, hi2, ?_, ?_, ?_⟩
  · intro y hy hin
    have h := Array.all_eq_true_iff_forall_mem.mp (rfact f_base v) y hy
    simp only [hin, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true', Option.isNone_iff_eq_none] at h
    rw [hidx] at h ⊢
    show Iface (roleOf v) y
    rw [h.1.1.1]
    exact ⟨h.1.1.2, h.1.2, fun a ha => by rw [h.2] at ha; cases ha⟩
  · have h := rfact f_ospf v
    simp only [Option.isNone_iff_eq_none] at h
    simp [OspfOwnP, h]
  · have h := rfact f_isis v
    simp only [Option.isNone_iff_eq_none] at h
    simp [IsisOwnP, h]
  · obtain ⟨p, hp, -, hagg⟩ := bgp_fact v
    refine ⟨hann, fun p' hp' => by rw [hp] at hp'; cases hp'; exact hagg, ?_, ?_,
      fun l hl k hk => (link_fact v hl hk).1, fun l hl k hk => (link_fact v hl hk).2, ?_⟩
    · rw [hidx]
      exact origin_fits v (P v) (fun he z hz => by show Iface (roleOf v) z; rw [he]; exact hz.1)
    · rw [hidx]; exact ext_fits v (P v)
    · rw [hidx]
      refine send_fits v (P v) (fun l _ ip o h => post_of _ _ _ h) ?_
      intro ha z hz
      show Iface (roleOf v) z
      rw [ha]; exact hz

/-! ## The invariant -/

/-- The invariant of router `v`: it keeps the destination in its interface. -/
def Inv (v : Fin network.size) (s : RouterState) : Prop := KeepsBlockP block (P v) s

theorem states_inv {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) :
    ∀ k : Nat, KeepsBlockP block (P k) (network.states Y k) := by
  intro k
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlockP_empty

theorem open_nextHop {v : Fin network.size} {x : Input} (hx : FatTree.Open network v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]
  rfl

theorem update_eq (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Open network v x) :
    ∃ st, (rt v).step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network stepCheck_ok v Y x (open_nextHop hx)

/-- **Updates keep the invariant.** -/
theorem inv_step {v : Fin network.size} {Y : Fin network.size → RouterState} {x : Input}
    {st : RouterState} (hst : (rt v).step network.routers (network.states Y) x = .ok st)
    (hY : ∀ w, Inv w (Y w)) : Inv v st := by
  have := step_blockP hst (block_router v) (by rw [rt_index]; exact states_inv hY v)
    (fun _ _ _ => trivial) (fun l _ => states_inv hY _) (fun l _ => states_inv hY _)
    (fun l _ => states_inv hY _)
  rwa [rt_index] at this

theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Open network v x) (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y x hx
  rw [heq]
  exact inv_step hst hY

/-- A route of the BGP RIB in the block is in the interface. -/
theorem best_iface {v : Fin network.size} {s : RouterState} (h : Inv v s) {b : Route}
    (hb : b ∈ s.bgpBest) (hbn : b.network = FatTree.dst) : Iface (roleOf v) b :=
  (Every.ofKeepsP h).2.2.1 b hb (inBlock_iff.mpr hbn)

/-! ## The main RIB -/

theorem morePreferred_zero (y : Route) {b : Route} (h0 : b.admin = 0) (h1 : b.metric = 0) :
    Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference b) = false := by
  simp [Rib.morePreferred, Rib.mainPreference, h0, h1]

/-- A route of the base with the best distance and metric is in the main RIB. -/
theorem base_main {v : Fin network.size} {Y : Fin network.size → RouterState} {x : Input}
    {st : RouterState} (hst : (rt v).step network.routers (network.states Y) x = .ok st)
    {b : Route} (hb : b ∈ (rt v).base) (hnr : b.nonRouting = false) (h0 : b.admin = 0)
    (h1 : b.metric = 0) : b ∈ st.main := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  rw [hmain]
  refine mem_mainRib_of_min ?_ hnr fun y _ _ _ => morePreferred_zero y h0 h1
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))

/-- A best path for the destination is active, at a router other than `edge0_0`. -/
theorem best_active {v : Fin network.size} {Y : Fin network.size → RouterState} {x : Input}
    {st : RouterState} (hst : (rt v).step network.routers (network.states Y) x = .ok st)
    (hY : ∀ w, Inv w (Y w)) (hrole : roleOf v ≠ .e00) {b : Route} (hb : b ∈ st.bgpBest)
    (hbn : b.network = FatTree.dst) : (Rib.ofRoutes st.main).isActive b = true := by
  have hinv := inv_step hst hY
  have hbase : (rt v).base.all (outsideB block ·.network) = true := by
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro y hy
    have h := Array.all_eq_true_iff_forall_mem.mp (rfact f_base v) y hy
    rw [rt_index] at h
    simp only [outsideB]
    cases hbl : block y.network
    · rfl
    · simp [hbl, hrole] at h
  obtain ⟨others, hout, hmain⟩ := step_main_blockP hst (block_router v) hbase
    (by rw [rt_index]; exact states_inv hY v) (fun l _ => states_inv hY _)
    (fun l _ => states_inv hY _)
  obtain ⟨p, hp, hmp, -⟩ := bgp_fact v
  rw [hp] at hmain
  simp only [exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
  rw [hmain]
  apply isActive_mainRib
  obtain ⟨-, -, -, hm0, hnr⟩ := iface_bgp hrole (best_iface hinv hb hbn)
  have ha0 := (iface_bgp hrole (best_iface hinv hb hbn)).2.2.1
  refine mem_mainRib_of_min (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩))
    hnr ?_
  intro y hy hyn _
  rcases Array.mem_append.mp hy with hy | hy
  · exact absurd (inBlock_iff.mpr (hyn.trans hbn)) (hout y hy)
  · obtain ⟨-, -, hya, hym, -⟩ :=
      iface_bgp hrole (best_iface hinv (Array.mem_filter.mp hy).1 (hyn.trans hbn))
    simp [Rib.morePreferred, Rib.mainPreference, hya, hym, ha0, hm0]

end FatTree.Open.K12.Trial
