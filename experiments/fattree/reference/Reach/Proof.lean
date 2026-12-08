import experiments.fattree.reference.Reach.Defs
import experiments.fattree.reference.Reach.Lemmas
import experiments.fattree.spec.Properties.Reach
import experiments.fattree.spec.Properties.ReachDespiteFailures

/-!
# Reference proofs of reachability, for any fat tree that passes the checks

Not given to agents.

The verification conditions of the CB-graph of `Defs.lean`, each about one router's update,
from the checks; then R (`reach_of_checks`) and RF (`reach_despite_failures_of_checks`) from
`SystemCBGraph`, with the connectivity, and its fault tolerance, decided by disjoint chains.
-/

namespace FatTree.Reference

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

variable (N : Network) (Us : Nat → Array Route)

/-- The invariant: the router's routes for the destination are among `Us i`, and every route
is usable for forwarding. -/
def Inv (i : Fin N.size) (x : RouterState) : Prop := KeepsBlock block (Us i.val) x ∧ AllFwd x

/-- Route `b`, a best path of router `r` in state `x`, is one `r` advertises: it is active in
the main RIB, or it is `r`'s own and `r` advertises from its BGP RIB. -/
def Sendable (r : Router) (x : RouterState) (b : Route) : Prop :=
  (Rib.ofRoutes x.main).isActive b = true ∨
    (b.bgp.map (·.receivedFrom) = some .self ∧ r.config.exportBgpFromBgpRib = true)

/-- The predicates. -/
def Q (i : Fin N.size) : Fact → RouterState → Prop
  | .conn, x => ∀ l ∈ N.routers[i].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true
  | .orig, x => ∃ y ∈ N.routers[i].base, y.network = dst ∧ y ∈ x.main
  | .reach, x => ∃ b ∈ x.bgpBest, b.network = dst ∧ Sendable N.routers[i] x b ∧
      (b.nonRouting = true ∨ 1 ≤ b.admin)

/-- What the proof relies on: the checks on the network and on the origin. -/
structure Checks : Prop where
  net : netOk N Us = true
  origin : ∀ o, origin? N = some o → originOk Us N.routers[o] = true

variable {N Us}

theorem Checks.of (hnet : netOk N Us = true) (horigin : originCheck N Us = true) : Checks N Us := by
  refine ⟨hnet, fun o ho => ?_⟩
  simp only [originCheck, ho] at horigin
  exact horigin

section Steps

theorem Checks.router (hc : Checks N Us) (i : Fin N.size) :
    N.routers[i].index = i.val ∧ fwdRouterB N.routers[i] = true ∧ connOk N.routers[i] = true ∧
      adminOk N.routers[i] = true ∧ (∀ l ∈ N.routers[i].bgpLinks, l.sender ≠ i.val) ∧
      N.blockRouterCheck block Us menu N.routers[i] = true := by
  have h := hc.net
  simp only [netOk, Bool.and_eq_true] at h
  obtain ⟨⟨_, hblock⟩, hall⟩ := h
  have h1 := List.all_eq_true.mp hall i (List.mem_range.mpr i.isLt)
  rw [Array.getElem?_eq_getElem i.isLt] at h1
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', bne_iff_ne, ne_eq] at h1
  obtain ⟨⟨⟨⟨hidx, hfwd⟩, hconn⟩, hadm⟩, hself⟩ := h1
  unfold Network.blockCheck at hblock
  have h2 := List.all_eq_true.mp hblock i (List.mem_range.mpr i.isLt)
  rw [Array.getElem?_eq_getElem i.isLt] at h2
  simp only [Bool.and_eq_true] at h2
  exact ⟨hidx, hfwd, hconn, hadm, hself, h2.2⟩

theorem Checks.stepCheck (hc : Checks N Us) : N.stepCheck = true := by
  have h := hc.net
  simp only [netOk, Bool.and_eq_true] at h
  exact h.1.1

theorem states_fin (Y : N.system.States) (k : Fin N.size) : N.states Y k = Y k :=
  dite_eq_left_of_eq_true (eq_true k.isLt)

theorem inv_empty (k : Nat) : KeepsBlock block (Us k) {} ∧ AllFwd {} :=
  ⟨keepsBlock_empty, by simp [AllFwd, Every, RouterState.routes]⟩

theorem states_inv {Y : N.system.States} (hY : ∀ k, Inv N Us k (Y k)) (k : Nat) :
    KeepsBlock block (Us k) (N.states Y k) ∧ AllFwd (N.states Y k) := by
  by_cases hk : k < N.size
  · rw [show N.states Y k = Y ⟨k, hk⟩ from dite_eq_left_of_eq_true (eq_true hk)]
    exact hY ⟨k, hk⟩
  · rw [show N.states Y k = {} from dite_eq_right_of_eq_false (eq_false hk)]
    exact inv_empty k

/-- An update: the result of the router's step, within the invariant. -/
theorem Checks.step (hc : Checks N Us) (i : Fin N.size) (Y : N.system.States)
    (hY : ∀ k, Inv N Us k (Y k)) :
    ∃ st, N.routers[i].step N.routers (N.states Y) #[] = .ok st ∧
      N.system.update i Y #[] = st ∧ Inv N Us i st := by
  obtain ⟨st, hst, heq⟩ := update_ok N hc.stepCheck i Y #[] (by simp)
  refine ⟨st, hst, heq, ?_⟩
  obtain ⟨hidx, hfwd, _, _, _, hbc⟩ := hc.router i
  have hS := states_inv hY
  refine ⟨?_, step_fwd hst hfwd (fun k => (hS k).2) (by simp)⟩
  have := step_block hst hbc (hS _).1 (by simp) (fun l _ => (hS _).1) (fun l _ => (hS _).1)
    (fun l _ => (hS _).1)
  rwa [hidx] at this

/-- A route of a router's tables for the destination is one of its set. -/
theorem mem_U_of_best {i : Fin N.size} {x : RouterState} (hx : Inv N Us i x) {b : Route}
    (hb : b ∈ x.bgpBest) (hbn : b.network = dst) : b ∈ Us i.val :=
  hx.1.1 b (by simp [hb]) (by simp [InBlock, block, hbn])

end Steps

section VCs

/-- The CB-root `conn`. -/
theorem conn_update (hc : Checks N Us) (i : Fin N.size) (Y : N.system.States)
    (hY : ∀ k, Inv N Us k (Y k)) : Q N i .conn (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq, hinv⟩ := hc.step i Y hY
  rw [heq]
  intro l hl
  obtain ⟨_, _, hconn, _⟩ := hc.router i
  obtain ⟨y0, hy0, hy⟩ := Array.any_eq_true'.mp (Array.all_eq_true'.mp hconn l hl)
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.mem_range] at hy
  obtain ⟨hnr, len, hlen, hnet⟩ := hy
  rw [dite_eq_left_of_eq_true (eq_true hlen), decide_eq_true_eq] at hnet
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hf := hinv.2.tables.1
  rw [hmain] at hf ⊢
  exact resolves_of_offered (by simp only [Fin.getElem_fin] at hy0; simp [hy0]) hnr hlen hnet hf

/-- What the check says of the origin. -/
theorem Checks.originFacts (hc : Checks N Us) {o : Fin N.size} (ho : origin? N = some o) :
    (∃ y ∈ N.routers[o].base, y.network = dst) ∧
    (∀ y ∈ N.routers[o].base, y.network = dst →
      y.admin = 0 ∧ y.metric = 0 ∧ y.nonRouting = false ∧
      ∃ p, N.routers[o].bgp = some p ∧ ∃ name mech, (name, mech) ∈ bgpOrigination N.routers[o].config p ∧
        ∃ pol, name.bind N.routers[o].config.routingPolicies.find? = some pol ∧
          ∃ z, Bgp.redistribute N.routers[o].config p pol mech y = .ok (some z) ∧ z.network = dst) ∧
    N.routers[o].config.exportBgpFromBgpRib = true ∧
    (∀ b ∈ Us N.routers[o].index, b.network = dst →
      b.bgp.map (·.receivedFrom) = some .self ∨ (b.nonRouting = false ∧ b.admin = 0)) := by
  have h := hc.origin o ho
  simp only [originOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hex, hall⟩, hexp⟩, hU⟩ := h
  refine ⟨?_, fun y hy hyn => ?_, hexp, fun b hb hbn => ?_⟩
  · obtain ⟨y, hy, hyn⟩ := Array.any_eq_true'.mp hex
    exact ⟨y, hy, by simpa using hyn⟩
  · have := Array.all_eq_true'.mp hall y hy
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hyn, not_true_eq_false, false_or,
      Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
    obtain ⟨⟨⟨ha, hm⟩, hnr⟩, hp⟩ := this
    refine ⟨ha, hm, hnr, ?_⟩
    split at hp
    · rename_i p hbgp
      obtain ⟨⟨name, mech⟩, hmem, hp⟩ := List.any_eq_true.mp hp
      refine ⟨p, hbgp, name, mech, hmem, ?_⟩
      split at hp
      · rename_i pol hpol
        refine ⟨pol, hpol, ?_⟩
        split at hp
        · rename_i z hz
          exact ⟨z, hz, by simpa using hp⟩
        · cases hp
      · cases hp
    · cases hp
  · have := Array.all_eq_true'.mp hU b hb
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hbn, not_true_eq_false, false_or,
      Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
    exact this

/-- The CB-root `orig`. -/
theorem orig_update (hc : Checks N Us) {o : Fin N.size} (ho : origin? N = some o)
    (Y : N.system.States) (hY : ∀ k, Inv N Us k (Y k)) :
    Q N o .orig (N.system.update o Y #[]) := by
  obtain ⟨st, hst, heq, _⟩ := hc.step o Y hY
  rw [heq]
  obtain ⟨⟨y, hy, hyn⟩, hall, _⟩ := hc.originFacts ho
  obtain ⟨ha, hm, hnr, _⟩ := hall y hy hyn
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨y, hy, hyn, ?_⟩
  rw [hmain]
  exact mem_mainRib_of_zero (by simp only [Fin.getElem_fin] at hy; simp [hy]) hnr ha hm

/-- What a router's candidates are, when it passes `adminOk`: routing routes of positive
distance. -/
theorem candidates_admin {r : Router} {p : BgpProcess} (hp : r.bgp = some p)
    (hadm : adminOk r = true) {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {input : Input} {cands : Array Route}
    (h : r.bgpCandidates N.routers p X old oldMain input = .ok cands) :
    ∀ y ∈ cands, y.nonRouting = false → 1 ≤ y.admin := by
  simp only [adminOk, hp, Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true',
    decide_eq_true_eq] at hadm
  obtain ⟨⟨⟨⟨hk, hann⟩, hagg⟩, hext⟩, hlinks⟩ := hadm
  exact bgpCandidates_admin h hk hann hagg hext hlinks

/-- The CB-root `reach` at the origin. -/
theorem reach_root (hc : Checks N Us) {o : Fin N.size} (ho : origin? N = some o)
    (Y : N.system.States) (hY : ∀ k, Inv N Us k (Y k)) (horig : Q N o .orig (Y o)) :
    Q N o .reach (N.system.update o Y #[]) := by
  obtain ⟨st, hst, heq, hinv⟩ := hc.step o Y hY
  rw [heq]
  obtain ⟨hidx, _, _, hadm, _⟩ := hc.router o
  obtain ⟨_, hall, hexp, hU⟩ := hc.originFacts ho
  obtain ⟨y, hy, hyn, hym⟩ := horig
  obtain ⟨_, _, _, p, hp, name, mech, hmem, pol, hpol, z, hz, hzn⟩ := hall y hy hyn
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hold : N.states Y N.routers[o].index = Y o := by rw [hidx, states_fin]
  obtain ⟨c, hc', hcn⟩ := bgpCandidates_origin hcands hmem hpol (hold ▸ hym) hz
  obtain ⟨b, hb, hbn⟩ : ∃ b ∈ st.bgpBest, b.network = dst := by
    rw [show st.bgpBest = _ from congrArg Prod.snd hsel, ← hzn, ← hcn]
    exact selectBgp_nonempty hc'
  have hbc : b ∈ cands := mem_selectBgp (Or.inr (by rw [← congrArg Prod.snd hsel]; exact hb))
  have hadm' := candidates_admin hp hadm hcands b hbc
  refine ⟨b, hb, hbn, ?_, ?_⟩
  · rcases hU b (by rw [hidx]; exact mem_U_of_best hinv hb hbn) hbn with h | ⟨hnr, ha⟩
    · exact Or.inr ⟨h, hexp⟩
    · have := hadm' hnr; omega
  · cases hnr : b.nonRouting
    · exact Or.inr (hadm' hnr)
    · exact Or.inl rfl

/-- What `edgeOk` says of a link. -/
theorem edgeFacts {u v : Fin N.size} (h : edgeOk N Us u v = true) :
    u ≠ v ∧ destOk Us N.routers[v] = true ∧ ∃ l ∈ N.routers[v].bgpLinks, l.sender = u.val ∧
      (∃ pu, N.routers[u].bgp = some pu) ∧ l.session.reverse.additionalPaths = false ∧
      ∀ b ∈ Us N.routers[u].index, b.network = dst → (b.nonRouting = true ∨ b.admin ≠ 0) →
        ∃ e, Bgp.exportRoute N.routers[u].config l.session.reverse b = .ok (some e) ∧
          ∃ z, Bgp.importRoute N.routers[v].config l.session e = .ok (some z) ∧
            z.nextHop = .ip l.session.remoteIp ∧ z.protocol ≠ .aggregate ∧ z.network = dst := by
  simp only [edgeOk, Bool.and_eq_true, bne_iff_ne, ne_eq, Array.any_eq_true', beq_iff_eq] at h
  obtain ⟨⟨huv, hdest⟩, l, hl, hls, hlink⟩ := h
  refine ⟨huv, hdest, l, hl, hls, ?_⟩
  simp only [linkOk, Bool.and_eq_true, Option.isSome_iff_exists, Bool.not_eq_true',
    Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at hlink
  obtain ⟨⟨hbgp, hap⟩, hall⟩ := hlink
  refine ⟨hbgp, hap, fun b hb hbn hrt => ?_⟩
  have := (hall b hb).resolve_left (by
    rintro (h | ⟨h1, h2⟩)
    · exact h hbn
    · rcases hrt with h | h
      · rw [h1] at h; cases h
      · exact h (by simpa using h2))
  split at this
  · rename_i e he
    split at this
    · rename_i z hz
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
      exact ⟨e, he, z, hz, this.1.1, this.1.2, this.2⟩
    · cases this
  · cases this

/-- What `destOk` says of a router. -/
theorem destFacts {r : Router} (h : destOk Us r = true) :
    r.base.all (outsideB block ·.network) = true ∧
    (∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false) ∧
    ∀ b ∈ Us r.index, b.network = dst → b.nonRouting = false := by
  simp only [destOk, Bool.and_eq_true] at h
  obtain ⟨⟨hbase, hbgp⟩, hU⟩ := h
  refine ⟨hbase, ?_, fun b hb hbn => ?_⟩
  · split at hbgp
    · rename_i p hp
      exact ⟨p, hp, by simpa using hbgp⟩
    · cases hbgp
  · have := Array.all_eq_true'.mp hU b hb
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hbn, not_true_eq_false, false_or,
      Bool.not_eq_true'] at this
    exact this

/-- The CB-edge `reach` over a link `u → v`. -/
theorem reach_edge (hc : Checks N Us) {u v : Fin N.size} (huv : edgeOk N Us u v = true)
    (Y : N.system.States) (hY : ∀ k, Inv N Us k (Y k)) (hsrc : Q N u .reach (Y u))
    (hconn : Q N v .conn (Y v)) : Q N v .reach (N.system.update v Y #[]) := by
  obtain ⟨st, hst, heq, hinv⟩ := hc.step v Y hY
  rw [heq]
  obtain ⟨hidx, _, _, hadm, _, hbc⟩ := hc.router v
  obtain ⟨hidxu, _⟩ := hc.router u
  obtain ⟨_, hdest, l, hl, hls, ⟨pu, hpu⟩, hap, hpass⟩ := edgeFacts huv
  obtain ⟨hbase, ⟨pv, hpv, hmp⟩, hroute⟩ := destFacts hdest
  obtain ⟨r, hr, hrn, hsend, hrt⟩ := hsrc
  obtain ⟨e, he, z, hz, hznh, _, hzn⟩ := hpass r (by rw [hidxu]; exact mem_U_of_best (hY u) hr hrn)
    hrn (by rcases hrt with h | h; exact Or.inl h; exact Or.inr (by omega))
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hpv hbgp
  have hk : N.routers[l.sender]? = some N.routers[u] := by
    rw [hls]; exact Array.getElem?_eq_getElem u.isLt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hsu : N.states Y l.sender = Y u := by rw [hls]; exact states_fin Y u
  have hex := exports_mem' (hsu ▸ hxs) hpu hap hr hsend he
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    rw [hidx, states_fin]
    unfold resolvedIn
    rw [hznh]
    simp [hconn l hl]
  obtain ⟨y, hy, hyz⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hex z hz hres
  have hyn : y.network = dst := (congrArg Prod.fst hyz).trans hzn
  obtain ⟨b, hb, hbn⟩ : ∃ b ∈ st.bgpBest, b.network = dst := by
    rw [show st.bgpBest = _ from congrArg Prod.snd hsel, ← hyn]
    exact selectBgp_nonempty hy
  -- The best path is active: BGP offers the main RIB its only route to the destination.
  have hS := states_inv hY
  obtain ⟨others, hoth, hmain⟩ := step_main_block hst hbc hbase (hS _).1 (fun l _ => (hS _).1)
    (fun l _ => (hS _).1)
  simp only [hpv, exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
  have hbnr : b.nonRouting = false :=
    hroute b (by rw [hidx]; exact mem_U_of_best hinv hb hbn) hbn
  obtain ⟨y', hy', hy'n⟩ : ∃ y' ∈ st.main, y'.network = dst := by
    rw [hmain]
    exact mainRib_nonempty
      ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn, hbnr⟩
  have hy'b : y' ∈ st.bgpBest := by
    rw [hmain] at hy'
    rcases Array.mem_append.mp (mem_mainRib hy') with h | h
    · exact absurd (by simp [InBlock, block, hy'n]) (hoth y' h)
    · exact (Array.mem_filter.mp h).1
  have hact : (Rib.ofRoutes st.main).isActive y' = true := by
    rw [hmain] at hy' ⊢
    exact isActive_mainRib hy'
  have hy'c : y' ∈ cands := mem_selectBgp (Or.inr (by rw [← congrArg Prod.snd hsel]; exact hy'b))
  refine ⟨y', hy'b, hy'n, Or.inl hact, ?_⟩
  cases hnr : y'.nonRouting
  · exact Or.inr (candidates_admin hpv hadm hcands y' hy'c hnr)
  · exact Or.inl rfl

end VCs

/-! ## The CB-graph -/

theorem mem_edges {e : Edge N.size Fact} (he : e ∈ edges N Us) :
    edgeOk N Us e.src e.dst = true ∧ e.prem = .reach ∧ e.own = [.conn] ∧ e.concl = .reach := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap] at he
  obtain ⟨v, u, he⟩ := he
  split at he
  · rename_i h
    simp only [Option.some.injEq] at he
    subst he
    exact ⟨h, rfl, rfl, rfl⟩
  · cases he

/-- The CB-graph of the route to the destination. -/
def graph (hc : Checks N Us) : SystemCBGraph N.system (Quiet N) Fact {} where
  Inv := Inv N Us
  Q := Q N
  roots := roots N
  edges := edges N Us
  edge_ne e he := by
    have := (mem_edges he).1
    simp only [edgeOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
    exact this.1.1
  inv_empty v := inv_empty v.val
  inv_update v Y x hx hY := by
    subst hx
    obtain ⟨st, _, heq, hinv⟩ := hc.step v Y hY
    rw [heq]; exact hinv
  root_update r hr Y x hx hY hown := by
    subst hx
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with ⟨v, rfl⟩ | hr
    · exact conn_update hc v Y hY
    · split at hr
      · rename_i o ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact orig_update hc ho Y hY
        · exact reach_root hc ho Y hY (hown .orig (by simp))
      · cases hr
  edge_update e he Y x hx hY hsrc hown := by
    subst hx
    obtain ⟨hok, hprem, hownl, hconcl⟩ := mem_edges he
    rw [hconcl]
    rw [hprem] at hsrc
    exact reach_edge hc hok Y hY hsrc (hown .conn (by simp [hownl]))

theorem init_inv : ∀ v, Inv N Us v (N.init v) := fun v => inv_empty v.val

/-! ## The properties -/

/-- The edge routers, with `reach`. -/
def edgeTargets (N : Network) : List (Fin N.size × Fact) :=
  ((List.finRange N.size).filter fun i => tier (hostOf N i) == some 0).map (·, .reach)

/-- Every router, with `reach`. -/
def allTargets (N : Network) : List (Fin N.size × Fact) :=
  (List.finRange N.size).map (·, .reach)

/-- The certificates: `k + 1` disjoint chains for each target. -/
def certsOk (N : Network) (Us : Nat → Array Route) (targets : List (Fin N.size × Fact))
    (k : Nat) : Bool :=
  let R := roots N
  let E := edges N Us
  let S := Search.make R E
  targets.all fun f => chainsOk R E k f.1 f.2 (S.findChains (k + 1) f.1 f.2)

/-- All the checks at once, so that one `native_decide` computes the route sets and the
CB-graph once: those of `Checks`, a chain to every router, and `k + 1` disjoint chains to every
edge router. -/
def allChecks (N : Network) (Us : Nat → Array Route) (k : Nat) : Bool :=
  netOk N Us && originCheck N Us &&
    let R := roots N
    let E := edges N Us
    let S := Search.make R E
    (allTargets N).all (fun f => chainsOk R E 0 f.1 f.2 (S.findChains (0 + 1) f.1 f.2)) &&
    (edgeTargets N).all fun f => chainsOk R E k f.1 f.2 (S.findChains (k + 1) f.1 f.2)

theorem of_allChecks {N : Network} {Us : Nat → Array Route} {k : Nat}
    (h : allChecks N Us k = true) :
    Checks N Us ∧ certsOk N Us (allTargets N) 0 = true ∧
      certsOk N Us (edgeTargets N) k = true := by
  simp only [allChecks, Bool.and_eq_true] at h
  exact ⟨Checks.of h.1.1 h.1.2, h.2.1, h.2.2⟩

theorem selects_of_Q {i : Fin N.size} {x : RouterState} (h : Q N i .reach x) :
    ∃ r, Selects x r := by
  obtain ⟨b, hb, hbn, _⟩ := h
  exact ⟨b, hb, hbn⟩

/-- **RF from the checks**: every edge router reaches the destination when any `k` links
fail, if every edge router ends `k + 1` disjoint chains. -/
theorem reach_despite_failures_of_checks (hc : Checks N Us) (k : Nat)
    (hcert : certsOk N Us (edgeTargets N) k = true)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2) (hk : F.length ≤ k) :
    N.system.EventuallyStableExcept (bothWays N F) (Quiet N) N.init
      (ReachDespiteFailures.Requirement N) := by
  refine (graph hc).eventuallyStable_chains init_inv (edgeTargets N) k
    (fun f => (Search.make (roots N) (edges N Us)).findChains (k + 1) f.1 f.2)
    (fun f hf => List.all_eq_true.mp hcert f hf) _ ?_ (bothWays N F) F hk ?_
  · intro Y _ hQ i hi
    exact selects_of_Q (hQ (i, .reach) (by
      simp only [edgeTargets, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      exact ⟨i, by simpa [IsEdge] using hi, rfl⟩))
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    obtain ⟨l, hl, hls⟩ := hF (i, j) hij
    have hne : i ≠ j := fun h => (hc.router i).2.2.2.2.1 l hl (by rw [hls, h])
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
    · exact ⟨Ne.symm hne, (i, j), hij, by simp [sameLink]⟩

/-- **R from the checks**: every router reaches the destination, if every router ends a
chain. -/
theorem reach_of_checks (hc : Checks N Us) (hcert : certsOk N Us (allTargets N) 0 = true) :
    N.system.EventuallyStable (Quiet N) N.init (Reach.Requirement N) := by
  refine (graph hc).eventuallyStable init_inv (allTargets N) (fun f hf => ?_) _ ?_
  · have := connected_of_chainsOk (F := []) (List.all_eq_true.mp hcert f hf) [] (by simp)
      (by simp)
    rw [avoiding_nil, avoiding_nil] at this
    exact this
  · intro Y _ hQ i
    exact selects_of_Q (hQ (i, .reach) (by simp [allTargets]))

end FatTree.Reference
