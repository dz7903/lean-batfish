import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Lemmas
import experiments.fattree.spec.Properties.Reach

/-!
# The CB-graph proof, for any network that passes the checks
-/

namespace FatTree.Guarded.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph LeanBatfish.Reasoning

variable {N : Network} {UA : Array (Array Route)}

/-! ## The checks, unpacked -/

section Checks
variable (hall : allB N UA = true)
include hall

theorem stepCheck_of : N.stepCheck = true := by
  simp only [allB, Bool.and_eq_true] at hall; exact hall.1.1.1.1

theorem routerB_of (v : Fin N.size) : routerB N UA v.val N.routers[v] = true := by
  simp only [allB, Bool.and_eq_true, List.all_eq_true] at hall
  exact hall.1.1.1.2 v (List.mem_finRange v)

theorem origin_lt : origin < N.size := by
  simp only [allB, Bool.and_eq_true] at hall
  have := hall.1.1.2
  split at this
  · assumption
  · cases this

theorem originB_of : originB N UA N.routers[(⟨origin, origin_lt hall⟩ : Fin N.size)] = true := by
  simp only [allB, Bool.and_eq_true] at hall
  have := hall.1.1.2
  split at this
  · exact this
  · cases this

theorem otherB_of (v : Fin N.size) (hv : v.val ≠ origin) : otherB UA N.routers[v] = true := by
  simp only [allB, Bool.and_eq_true, List.all_eq_true] at hall
  have := hall.1.2 v (List.mem_finRange v)
  simpa [hv] using this

theorem chains_of : ∀ f ∈ targets N, ∃ cs, chainsOk (roots N) (edges N UA) 0 f.1 f.2 cs = true := by
  simp only [allB, Bool.and_eq_true] at hall
  have := hall.2
  simp only [chainsB, List.all_eq_true] at this
  exact fun f hf => ⟨_, this f hf⟩

end Checks


section Router
variable (hall : allB N UA = true) (v : Fin N.size)
include hall

theorem index_of : N.routers[v].index = v.val := by
  have := routerB_of hall v
  simp only [routerB, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1.1.1

theorem block_of : N.blockRouterCheck block (UofA UA) menu0 N.routers[v] = true := by
  have := routerB_of hall v
  simp only [routerB, Bool.and_eq_true] at this
  exact this.1.1.1.2

theorem fwd_of : fwdRouterB N.routers[v] = true := by
  have := routerB_of hall v
  simp only [routerB, Bool.and_eq_true] at this
  exact this.1.1.2

theorem conn_of : connB N.routers[v] = true := by
  have := routerB_of hall v
  simp only [routerB, Bool.and_eq_true] at this
  exact this.1.2

theorem bgp_of : ∃ p, N.routers[v].bgp = some p := by
  have := routerB_of hall v
  simp only [routerB, Bool.and_eq_true] at this
  exact Option.isSome_iff_exists.mp this.2

end Router

/-! ## The invariant -/

/-- The invariant: what the router holds for the destination is among `UA`, and every route it
holds is usable for forwarding. -/
def Inv (UA : Array (Array Route)) (v : Nat) (s : RouterState) : Prop :=
  KeepsBlock block (UofA UA v) s ∧ AllFwd s

theorem inv_empty (v : Nat) : Inv UA v {} := by
  refine ⟨keepsBlock_empty, ?_⟩
  simp [AllFwd, RouterState.routes, Every]

theorem states_inv {Y : Fin N.size → RouterState} (hY : ∀ w, Inv UA w.val (Y w)) (k : Nat) :
    Inv UA k (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact inv_empty k

theorem states_self (Y : Fin N.size → RouterState) (v : Fin N.size) :
    N.states Y v.val = Y v := by
  unfold Network.states
  simp

/-- An update in the quiet setting is a successful step. -/
theorem update_step (hall : allB N UA = true) (v : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : FatTree.Quiet N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update v Y x = st := by
  have hx : x = #[] := hx
  subst hx
  exact update_ok N (stepCheck_of hall) v Y #[] (by simp)

/-- A step keeps the invariant. -/
theorem step_inv (hall : allB N UA = true) {v : Fin N.size} {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv UA w.val (Y w)) {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : Inv UA v.val st := by
  have hidx := index_of hall v
  refine ⟨?_, ?_⟩
  · have := step_block (menu := menu0) h (block_of hall v)
      (by rw [hidx]; exact (states_inv hY _).1) (by simp)
      (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
      (fun l _ => (states_inv hY _).1)
    rwa [hidx] at this
  · exact step_fwd h (fwd_of hall v) (fun k => (states_inv hY k).2) (by simp)


/-! ## The converged predicates -/

/-- The converged predicates (`Idx`). -/
def Q (N : Network) (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, s => ∀ l ∈ N.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes s.main) l.session.remoteIp = true
  | .base, s => ∃ y ∈ s.main, y.network = FatTree.dst ∧ y.nonRouting = false
  | .sel, s => ∃ r ∈ s.bgpBest, r.network = FatTree.dst ∧
      (if v.val = origin then r.bgp.map (·.receivedFrom) = some .self ∧ r.nonRouting = true
       else (Rib.ofRoutes s.main).isActive r = true)

/-! ## CB-roots -/

/-- Every update resolves the sessions' remote addresses. -/
theorem conn_step (hall : allB N UA = true) {v : Fin N.size} {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv UA w.val (Y w)) {st : RouterState}
    (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : Q N v .conn st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  have hfwd := (step_inv hall hY h).2.tables.1
  intro l hl
  have hc := conn_of hall v
  simp only [connB, Array.all_eq_true', Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq] at hc
  obtain ⟨c, hcb, hcnr, hcnet⟩ := hc l hl
  obtain ⟨y, hy, hyn⟩ := main_of_base hmain hcb hcnr
  have hy' : y ∈ st.main := hmain ▸ hy
  rw [hmain]
  exact resolvable_mainRib hy (hfwd y hy') c.network.len.isLt (by rw [hyn, ← hcnet])

/-- Every update of `edge0_0` has its connected route for the destination. -/
theorem base_step (hall : allB N UA = true) {Y : Fin N.size → RouterState} {st : RouterState}
    (h : N.routers[(⟨origin, origin_lt hall⟩ : Fin N.size)].step N.routers (N.states Y) #[] =
      .ok st) : Q N ⟨origin, origin_lt hall⟩ .base st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  have hc := originB_of hall
  simp only [originB, Bool.and_eq_true, Array.any_eq_true', Bool.not_eq_true',
    beq_iff_eq] at hc
  obtain ⟨c, hcb, hcnet, hcnr⟩ := hc.1.1.1.1
  obtain ⟨y, hy, hyn⟩ := main_of_base hmain hcb hcnr
  exact ⟨y, hmain ▸ hy, hyn.trans hcnet, mainRib_nonRouting hy⟩


/-- What a router holds for the destination is among its `UA`. -/
theorem mem_U_of_best {v : Nat} {s : RouterState} (hs : Inv UA v s) {b : Route}
    (hb : b ∈ s.bgpBest) (hbn : b.network = FatTree.dst) : b ∈ UofA UA v :=
  hs.1.1 b (by simp [hb]) (by simp [InBlock, block, hbn])

theorem mem_U_of_main {v : Nat} {s : RouterState} (hs : Inv UA v s) {b : Route}
    (hb : b ∈ s.main) (hbn : b.network = FatTree.dst) : b ∈ UofA UA v :=
  hs.1.1 b (by simp [hb]) (by simp [InBlock, block, hbn])

theorem block_dst {x : Route} (h : x.network = FatTree.dst) : block x.network = true := by
  simp [block, h]

/-- The checks on `edge0_0`, unpacked. -/
theorem originB_facts (hall : allB N UA = true) :
    let r := N.routers[(⟨origin, origin_lt hall⟩ : Fin N.size)]
    (∃ c ∈ r.base, c.network = FatTree.dst ∧ c.nonRouting = false) ∧
    r.config.exportBgpFromBgpRib = true ∧ r.announcements = #[] ∧
    ∃ p, r.bgp = some p ∧
    (∀ x ∈ UofA UA origin, x.network = FatTree.dst → x.nonRouting = true →
      x.bgp.map (·.receivedFrom) = some .self) ∧
    (∀ x ∈ UofA UA origin, x.network = FatTree.dst → x.nonRouting = false →
      ∃ nm ∈ bgpOrigination r.config p, ∃ pol,
        nm.1.bind r.config.routingPolicies.find? = some pol ∧
        ∃ z, Bgp.redistribute r.config p pol nm.2 x = .ok (some z)) ∧
    (∀ l ∈ r.bgpLinks, ∃ k, N.routers[l.sender]? = some k ∧
      l.session.reverse.additionalPaths = false ∧
      (∀ g ∈ l.session.reverse.localEnd.peer.generatedRoutes, outsideB block g.network = true) ∧
      ∀ x ∈ UofA UA l.sender, x.network = FatTree.dst →
        noImp r.config l.session (Bgp.exportRoute k.config l.session.reverse x) = true ∧
        (x.isBgpRoute = false → noImp r.config l.session
          (Bgp.exportMainRibRoute k.config l.session.reverse x (genAttr k)) = true)) := by
  intro r
  have hc := originB_of hall
  simp only [originB, Bool.and_eq_true, Array.any_eq_true', Bool.not_eq_true',
    beq_iff_eq, Array.all_eq_true'] at hc
  obtain ⟨⟨⟨⟨hbase, hexp⟩, hann⟩, hbgp⟩, hlinks⟩ := hc
  obtain ⟨p, hp⟩ : ∃ p, r.bgp = some p := by
    cases h : r.bgp with
    | none => simp only [r, h] at hbgp; cases hbgp
    | some p => exact ⟨p, rfl⟩
  simp only [r, hp, Array.all_eq_true'] at hbgp
  refine ⟨hbase, hexp, Array.isEmpty_iff.mp hann, p, hp, ?_, ?_, ?_⟩
  · intro x hx hxn hxnr
    have := hbgp x hx
    simp only [block_dst hxn, hxnr, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      beq_iff_eq, Bool.true_or, Bool.not_false] at this
    exact this.1
  · intro x hx hxn hxnr
    have := hbgp x hx
    simp only [block_dst hxn, hxnr, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      Bool.not_false, Bool.true_or, true_and, List.any_eq_true] at this
    obtain ⟨nm, hnm, hf⟩ := this
    split at hf
    · rename_i pol hpol
      split at hf
      · rename_i z hz
        exact ⟨nm, hnm, pol, hpol, z, hz⟩
      · cases hf
    · cases hf
  · intro l hl
    have := hlinks l hl
    split at this
    · rename_i k hk
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true] at this
      obtain ⟨⟨hadd, hgen⟩, hx⟩ := this
      refine ⟨k, hk, hadd, hgen, fun x hx' hxn => ?_⟩
      rcases hx x hx' with h | h
      · simp [block_dst hxn] at h
      · exact ⟨h.1, fun hb => by have h2 := h.2; simp only [hb] at h2; exact h2.resolve_left (by decide)⟩
    · cases this


theorem aggregates_outside (hall : allB N UA = true) (v : Fin N.size) {p : BgpProcess}
    (hp : N.routers[v].bgp = some p) : ∀ a ∈ p.aggregates, outsideB block a.network = true := by
  have h := block_of hall v
  simp only [Network.blockRouterCheck, bgpBlockB, Bool.and_eq_true, hp] at h
  exact Array.all_eq_true'.mp h.2.1.1.2.1

/-- **The CB-root of `edge0_0`'s route**: with its connected route for the destination in its
main RIB, an update of `edge0_0` selects its own route. -/
theorem sel_origin_step (hall : allB N UA = true) {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv UA w.val (Y w))
    (hbase : Q N ⟨origin, origin_lt hall⟩ .base (Y ⟨origin, origin_lt hall⟩)) {st : RouterState}
    (h : N.routers[(⟨origin, origin_lt hall⟩ : Fin N.size)].step N.routers (N.states Y) #[] =
      .ok st) : Q N ⟨origin, origin_lt hall⟩ .sel st := by
  obtain ⟨_, hexp, hann, p, hp, hself, hredist, hlinks⟩ := originB_facts hall
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hidx : N.routers[(⟨origin, origin_lt hall⟩ : Fin N.size)].index = origin := index_of hall (⟨origin, origin_lt hall⟩ : Fin N.size)
  have hold : N.states Y N.routers[(⟨origin, origin_lt hall⟩ : Fin N.size)].index = Y (⟨origin, origin_lt hall⟩ : Fin N.size) := by rw [hidx]; exact states_self Y (⟨origin, origin_lt hall⟩ : Fin N.size)
  -- The connected route, redistributed, is a candidate.
  obtain ⟨y, hy, hyn, hynr⟩ := hbase
  obtain ⟨nm, hnm, pol, hpol, z, hz⟩ :=
    hredist y (mem_U_of_main (hY (⟨origin, origin_lt hall⟩ : Fin N.size)) hy hyn) hyn hynr
  obtain ⟨c, hcm, hcn⟩ := bgpCandidates_originated hc hnm hpol (by rw [hold]; exact hy) hz
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) _ _ cands).2 :=
    congrArg Prod.snd hres
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[(⟨origin, origin_lt hall⟩ : Fin N.size)].index).main)
    (old := (N.states Y N.routers[(⟨origin, origin_lt hall⟩ : Fin N.size)].index).bgp) hcm
  rw [← hbest] at hb
  have hbn : b.network = FatTree.dst := by
    rw [hbn, hcn, redistribute_network hz, hyn]
  -- The selected route is `edge0_0`'s own: nothing else can be a candidate in the block.
  have hbc : b ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hb))
  have hbnr : b.nonRouting = true := by
    rcases bgpCandidates_from hc hbc with ⟨_, _, _, _, hr⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, hi⟩ |
        ⟨a, ha, _⟩ | ⟨ys, hys, hb'⟩
    · exact redistribute_nonRouting hr
    · rw [hann] at ha; simp at ha
    · exfalso
      obtain ⟨k', hk', hadd, hgen, hno⟩ := hlinks l hl
      have hkk : k = k' := by rw [hk] at hk'; exact Option.some.inj hk'
      subst hkk
      have hxn : x.network = FatTree.dst := by rw [← (importRoute_network hi).1, hbn]
      have hinv := states_inv hY l.sender
      have hbest' : Every (Fits block (UofA UA l.sender)) (N.states Y l.sender).bgpBest :=
        fun r hr => hinv.1.1 r (by simp [hr])
      have hmain' : Every (Fits block (UofA UA l.sender)) (N.states Y l.sender).main :=
        fun r hr => hinv.1.1 r (by simp [hr])
      obtain ⟨x', hx', hx'in, hexp'⟩ :=
        exports_inBlock hxs hbest' hmain' hadd hgen hx (block_dst hxn)
      have hx'n : x'.network = FatTree.dst := by simpa [InBlock, block] using hx'in
      obtain ⟨hno1, hno2⟩ := hno x' hx' hx'n
      rcases hexp' with he | ⟨hb', he⟩
      · rw [he] at hno1
        simp only [noImp] at hno1
        exact noRoute_ok hno1 hi
      · have := hno2 hb'
        unfold genAttr at this
        rw [he] at this
        simp only [noImp] at this
        exact noRoute_ok this hi
    · simp at ha
    · exfalso
      obtain ⟨a, ha, han⟩ := aggregateRoutes_network hys b hb'
      have := outside_of_outsideB (aggregates_outside hall (⟨origin, origin_lt hall⟩ : Fin N.size) hp a ha)
      rw [← han] at this
      exact this (block_dst hbn)
  refine ⟨b, hb, hbn, ?_⟩
  simp only [↓reduceIte]
  exact ⟨hself b (mem_U_of_best (step_inv hall hY h) hb hbn) hbn hbnr, hbnr⟩


/-- The checks on a router other than `edge0_0`, unpacked. -/
theorem otherB_facts (hall : allB N UA = true) (v : Fin N.size) (hv : v.val ≠ origin) :
    (∀ x ∈ UofA UA v.val, x.network = FatTree.dst → x.nonRouting = false) ∧
    N.routers[v].base.all (outsideB block ·.network) = true ∧
    ∃ p, N.routers[v].bgp = some p ∧ (Bgp.ribSettings p).multipath = false := by
  have hc := otherB_of hall v hv
  simp only [otherB, Bool.and_eq_true, Array.all_eq_true', Bool.or_eq_true,
    Bool.not_eq_true'] at hc
  obtain ⟨⟨hU, hbase⟩, hp⟩ := hc
  refine ⟨fun x hx hxn => ?_, Array.all_eq_true'.mpr hbase, ?_⟩
  · rw [index_of hall v] at hU
    rcases hU x hx with h | h
    · rw [block_dst hxn] at h; cases h
    · exact h
  · cases h : N.routers[v].bgp with
    | none => rw [h] at hp; cases hp
    | some p => rw [h] at hp; exact ⟨p, rfl, by simpa using hp⟩

/-- **A CB-edge**: once `u` selects a route that it sends on, and `v` resolves its sessions'
next hops, an update of `v` selects a route for the destination that is active. -/
theorem sel_edge_step (hall : allB N UA = true) {u v : Fin N.size} (hv : v.val ≠ origin)
    {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) (hsender : l.sender = u.val)
    (hlink : linkB UA N.routers[u] N.routers[v] l = true) {Y : Fin N.size → RouterState}
    (hY : ∀ w, Inv UA w.val (Y w)) (hsrc : Q N u .sel (Y u)) (hconn : Q N v .conn (Y v))
    {st : RouterState} (h : N.routers[v].step N.routers (N.states Y) #[] = .ok st) :
    Q N v .sel st := by
  obtain ⟨r, hr, hrn, hkeep⟩ := hsrc
  have hrU := mem_U_of_best (hY u) hr hrn
  -- What `u` sends `v` of its route.
  simp only [linkB, Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true]
    at hlink
  obtain ⟨hadd, hU⟩ := hlink
  have hrU' : r ∈ UofA UA l.sender := by rw [hsender]; exact hrU
  have hm := hU r hrU'
  obtain ⟨y, hey, z, hiz, hnh⟩ : ∃ y, Bgp.exportRoute N.routers[u].config l.session.reverse r =
      .ok (some y) ∧ ∃ z, Bgp.importRoute N.routers[v].config l.session y = .ok (some z) ∧
      z.nextHop = .ip l.session.remoteIp := by
    rcases hm with (hm | hm) | hm
    · rw [block_dst hrn] at hm; cases hm
    · exfalso
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hm
      have hu : u.val = origin := hsender ▸ hm.1
      simp only [hu, ↓reduceIte] at hkeep
      rw [hkeep.2] at hm; cases hm.2
    · split at hm
      · rename_i y hy
        split at hm
        · rename_i z hz
          exact ⟨y, hy, z, hz, by simpa using hm⟩
        · cases hm
      · cases hm
  obtain ⟨pv, hpv⟩ := bgp_of hall v
  obtain ⟨pu, hpu⟩ := bgp_of hall u
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hpv hbgp
  have hk : N.routers[l.sender]? = some N.routers[u] := by
    rw [hsender]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hYu : N.states Y l.sender = Y u := by rw [hsender]; exact states_self Y u
  have hxs' := hxs
  rw [hYu] at hxs'
  have hy : y ∈ xs := by
    refine exports_mem' hxs' hpu hadd hr ?_ hey
    by_cases hu : u.val = origin
    · simp only [hu, ↓reduceIte] at hkeep
      right
      refine ⟨?_, hkeep.1⟩
      have hu' : u = ⟨origin, origin_lt hall⟩ := Fin.ext hu
      subst hu'
      exact (originB_facts hall).2.1
    · simp only [hu, ↓reduceIte] at hkeep
      left; exact hkeep
  have hidx : N.routers[v].index = v.val := index_of hall v
  have hold : N.states Y N.routers[v].index = Y v := by rw [hidx]; exact states_self Y v
  obtain ⟨c, hcm, hck⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs y hy z hiz (by
    simp only [resolvedIn, hnh, hold, Bool.or_eq_true]
    exact Or.inr (hconn l hl))
  have hcn : c.network = FatTree.dst := by
    have := congrArg Prod.fst hck
    simp only [sourceKey] at this
    rw [this, (importRoute_network hiz).1, (exportRoute_network hey).1, hrn]
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings pv) _ _ cands).2 :=
    congrArg Prod.snd hres
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings pv)
    (main := Rib.ofRoutes (N.states Y N.routers[v].index).main)
    (old := (N.states Y N.routers[v].index).bgp) hcm
  rw [← hbest] at hb
  rw [hcn] at hbn
  -- The selected route is the only kind of route for the destination the main RIB is offered.
  obtain ⟨hUv, hbase, pv', hpv', hmulti⟩ := otherB_facts hall v hv
  rw [hpv] at hpv'
  cases hpv'
  have hinv := step_inv hall hY h
  have hbnr : b.nonRouting = false := hUv b (mem_U_of_best hinv hb hbn) hbn
  obtain ⟨others, hothers, hmain⟩ := step_main_block h (block_of hall v) hbase
    (by rw [hidx]; exact (states_inv hY _).1) (fun _ _ => (states_inv hY _).1)
    (fun _ _ => (states_inv hY _).1)
  have hexp : exposed (Bgp.ribSettings pv) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmulti]
  rw [hpv] at hmain
  simp only [hexp] at hmain
  obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn, hbnr⟩
  have hy'b : y' ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib hy') with h' | h'
    · exact absurd (block_dst hy'n) (hothers y' h')
    · exact (Array.mem_filter.mp h').1
  refine ⟨y', hy'b, hy'n, ?_⟩
  simp only [hv, ↓reduceIte]
  rw [hmain]
  exact isActive_mainRib hy'


/-! ## The CB-graph -/

theorem mem_roots {r : Root N.size Idx} (hr : r ∈ roots N) :
    (∃ v, r = { router := v, concl := .conn }) ∨
    (∃ h : origin < N.size, r = { router := ⟨origin, h⟩, concl := .base }) ∨
    (∃ h : origin < N.size, r = { router := ⟨origin, h⟩, own := [.base], concl := .sel }) := by
  simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hr
  rcases hr with ⟨v, rfl⟩ | hr
  · exact Or.inl ⟨v, rfl⟩
  · split at hr
    · rename_i h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact Or.inr (Or.inl ⟨h, rfl⟩)
      · exact Or.inr (Or.inr ⟨h, rfl⟩)
    · simp at hr

theorem mem_edges {e : Edge N.size Idx} (he : e ∈ edges N UA) :
    ∃ v : Fin N.size, ∃ l ∈ N.routers[v].bgpLinks, ∃ h : l.sender < N.size,
      v.val ≠ origin ∧ l.sender ≠ v.val ∧
      linkB UA N.routers[(⟨l.sender, h⟩ : Fin N.size)] N.routers[v] l = true ∧
      e = { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel } := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and] at he
  obtain ⟨v, he⟩ := he
  simp only [edgesOf, List.mem_filterMap, Array.mem_toList_iff] at he
  obtain ⟨l, hl, he⟩ := he
  split at he
  · rename_i h
    split at he
    · rename_i hc
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      simp only [Option.some.injEq] at he
      exact ⟨v, l, hl, h, hc.1.1, hc.1.2, hc.2, he.symm⟩
    · cases he
  · cases he

instance (N : Network) : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)

/-- **The CB-graph.** -/
def graph (hall : allB N UA = true) :
    SystemCBGraph N.system (FatTree.Quiet N) Idx ({} : RouterState) where
  Inv v s := Inv UA v.val s
  Q := Q N
  roots := roots N
  edges := edges N UA
  edge_ne e he := by
    obtain ⟨v, l, _, h, _, hne, _, rfl⟩ := mem_edges he
    intro heq
    exact hne (congrArg Fin.val heq)
  inv_empty v := inv_empty v.val
  inv_update v Y x hx hY := by
    obtain ⟨st, hst, heq⟩ := update_step hall v Y x hx
    rw [heq]
    exact step_inv hall hY hst
  root_update r hr Y x hx hY hown := by
    obtain ⟨st, hst, heq⟩ := update_step hall r.router Y x hx
    rw [heq]
    rcases mem_roots hr with ⟨v, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact conn_step hall hY hst
    · exact base_step hall hst
    · exact sel_origin_step hall hY (hown .base (by simp)) hst
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨v, l, hl, h, hv, _, hlink, rfl⟩ := mem_edges he
    obtain ⟨st, hst, heq⟩ := update_step hall v Y x hx
    rw [heq]
    exact sel_edge_step hall hv hl rfl hlink hY hsrc (hown .conn (by simp)) hst

/-- **Every router reaches the destination**, in any network that passes the checks: by the
CB-graph's soundness theorem. -/
theorem reach_of (hall : allB N UA = true) :
    N.system.EventuallyStable (FatTree.Quiet N) N.init (FatTree.Reach.Requirement N) := by
  refine (graph hall).eventuallyStable (X := N.init) (fun v => inv_empty v.val) (targets N)
    ?_ _ ?_
  · intro f hf
    obtain ⟨cs, hcs⟩ := chains_of hall f hf
    have := connected_of_chainsOk (F := []) hcs [] (Nat.le_refl _) (by simp)
    simp only [avoiding_nil] at this
    exact this
  · intro Y _ hQ i
    obtain ⟨r, hr, hrn, _⟩ := hQ (i, .sel) (by simp [targets])
    exact ⟨r, hr, hrn⟩

end FatTree.Guarded.K20.Trial
