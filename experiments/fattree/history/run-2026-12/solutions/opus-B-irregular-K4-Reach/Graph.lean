import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Lemmas
import experiments.fattree.spec.Properties.Reach

/-!
# The CB-graph of the fat tree for the destination

The invariant of a router: it keeps both blocks (`KeepsBlock`): its routes for the destination
are among `UA`, its routes for the links among `UB`.

Two converged predicates per router:

* `0`, `Conn`: its main RIB resolves its neighbors' addresses, and holds its connected route for
  the destination if it has one. A CB-root for every router: its connected routes give it.
* `1`, `Has`: it selects a BGP route for the destination that it sends (its own, or one active
  in its main RIB). A CB-root for `edge0_0`, which originates the destination from its connected
  route (own predicate `Conn`), and a CB-edge over every link on which every route for the
  destination the sender may hold is exported and imported (own predicate `Conn`, to resolve
  the next hop).
-/

namespace FatTree.Irregular.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph FatTree
open LeanBatfish.Reasoning (aggregateRoutes_network redistribute_network importRoute_network
  exportRoute_network)

abbrev n : Nat := network.size

/-- The invariant. -/
def Inv (v : Fin n) (x : RouterState) : Prop :=
  KeepsBlock blkA (UA v.val) x ∧ KeepsBlock blkB (UB v.val) x

/-- The main RIB resolves the neighbors' addresses and holds the connected route for the
destination. -/
def Conn (v : Fin n) (x : RouterState) : Prop :=
  (∀ ip ∈ NH network.routers[v], Bgp.resolvable (Rib.ofRoutes x.main) ip = true) ∧
  (∀ c ∈ network.routers[v].base, blkA c.network = true → c ∈ x.main)

/-- The router selects a route for the destination that it sends. -/
def Has (v : Fin n) (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = dst ∧
    ((network.routers[v].config.exportBgpFromBgpRib = true ∧
        (r.bgp.map (·.receivedFrom)) = some .self) ∨
      (Rib.ofRoutes x.main).isActive r = true) ∧
    sel v.val r = true

def Q (v : Fin n) (i : Nat) (x : RouterState) : Prop :=
  if i = 0 then Conn v x else Has v x

def originF : Fin n := ⟨origin, origin_lt⟩

def roots : List (Root n Nat) :=
  (List.finRange n).map (fun v => { router := v, own := [], concl := 0 }) ++
    [{ router := originF, own := [0], concl := 1 }]

/-- Router `v` learns over a link from `u` on which every route can be sent. -/
def edgeOk (u v : Fin n) : Bool :=
  v.val != origin && network.routers[v].bgpLinks.any fun l =>
    l.sender == u.val && linkOk network.routers[v] l

def edges : List (Edge n Nat) :=
  (List.finRange n).flatMap fun v => (List.finRange n).filterMap fun u =>
    if u != v && edgeOk u v then some { src := u, prem := 1, dst := v, own := [0], concl := 1 }
    else none


theorem all_connected :
    (List.finRange n).all (fun v => connected roots edges v 1) = true := by native_decide

/-! ## The checks, router by router -/

theorem fin_all {p : Fin n → Bool} (h : (List.finRange n).all p = true) (v : Fin n) :
    p v = true :=
  List.all_eq_true.mp h v (List.mem_finRange v)

theorem idx_all : (List.finRange n).all (fun v => network.routers[v].index == v.val) = true := by
  native_decide

theorem ok_all : (List.finRange n).all (fun v => routerOk network.routers[v]) = true := by
  native_decide

theorem learner_all : (List.finRange n).all (fun v => learnerOk network.routers[v]) = true := by
  native_decide

theorem origin_ok' : originOk network.routers[originF] = true := by native_decide

theorem hidx (v : Fin n) : network.routers[v].index = v.val := by
  simpa using fin_all idx_all v

theorem states_fin (Y : Fin n → RouterState) (v : Fin n) : network.states Y v.val = Y v := by
  simp [Network.states]

theorem states_idx (Y : Fin n → RouterState) (v : Fin n) :
    network.states Y network.routers[v].index = Y v := by
  rw [hidx]; exact states_fin Y v

theorem states_inv {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blkA (UA k) (network.states Y k) ∧ KeepsBlock blkB (UB k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY ⟨k, by assumption⟩
  · exact ⟨keepsBlock_empty, keepsBlock_empty⟩

/-- What `routerOk` gives. -/
structure RouterFacts (r : Router) : Prop where
  blockA : network.blockRouterCheck blkA UA menu0 r = true
  blockB : network.blockRouterCheck blkB UB menu0 r = true
  bgp : ∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false
  fromRib : r.config.exportBgpFromBgpRib = true
  links : ∀ l ∈ r.bgpLinks, l.session.reverse.additionalPaths = false ∧
    (∀ g ∈ l.session.reverse.localEnd.peer.generatedRoutes, outsideB blkA g.network = true) ∧
    (network.routers[l.sender]?.map (·.bgp.isSome)).getD false = true
  nh : ∀ ip ∈ NH r, ∃ c ∈ r.base, c.nonRouting = false ∧ blkB c.network = true ∧
    c.network = Prefix.make ip c.network.len
  fwd : ∀ y ∈ UB r.index, blkB y.network = true → y.nonForwarding = false
  conn : ∀ c ∈ r.base, blkA c.network = true → c.nonRouting = false ∧
    ∀ y ∈ UA r.index, blkA y.network = true → y.nonRouting = false → y = c

theorem routerFacts {r : Router} (h : routerOk r = true) : RouterFacts r := by
  simp only [routerOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, hbgp⟩, hrib⟩, hlinks⟩, hnh⟩, hfwd⟩, hconn⟩ := h
  refine ⟨hA, hB, ?_, hrib, ?_, ?_, ?_, ?_⟩
  · revert hbgp
    cases r.bgp with
    | none => simp
    | some p => intro h; exact ⟨p, rfl, by simpa using h⟩
  · intro l hl
    have := (Array.all_eq_true'.mp hlinks) l hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  · intro ip hip
    have := (Array.all_eq_true'.mp hnh) ip hip
    obtain ⟨c, hc, h⟩ := Array.any_eq_true'.mp this
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact ⟨c, hc, h.1.1, h.1.2, h.2⟩
  · intro y hy hb
    have := (Array.all_eq_true'.mp hfwd) y hy
    simpa [hb] using this
  · intro c hc hb
    have := (Array.all_eq_true'.mp hconn) c hc
    simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
      Array.all_eq_true'] at this
    refine ⟨this.1, fun y hy hyb hyr => ?_⟩
    have := this.2 y hy
    simpa [hyb, hyr] using this

theorem facts (v : Fin n) : RouterFacts network.routers[v] := routerFacts (fin_all ok_all v)

/-! ## Updates -/

theorem update_step (v : Fin n) (Y : Fin n → RouterState) {x : Input} (hx : Quiet network v x) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network step_check v Y x (by intro a ha; rw [hx] at ha; simp at ha)

theorem step_keeps {v : Fin n} {Y : Fin n → RouterState} {x : Input} (hx : Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st) : Inv v st := by
  have hin : ∀ (blk : Prefix → Bool) (a : Ip × Route), a ∈ x → InBlock blk a.2 →
      a.2 ∈ menu0 network.routers[v].index a.1 := by
    intro _ a ha; rw [hx] at ha; simp at ha
  have hA := step_block hst (facts v).blockA (states_inv hY _).1 (hin blkA)
    (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
  have hB := step_block hst (facts v).blockB (states_inv hY _).2 (hin blkB)
    (fun l _ => (states_inv hY _).2) (fun l _ => (states_inv hY _).2) (fun l _ => (states_inv hY _).2)
  rw [hidx] at hA hB
  exact ⟨hA, hB⟩

theorem inv_update (v : Fin n) (Y : Fin n → RouterState) (x : Input) (hx : Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step v Y hx
  rw [heq]
  exact step_keeps hx hY hst

/-! ## `Conn`: a CB-root for every router -/

theorem conn_update (v : Fin n) (Y : Fin n → RouterState) (x : Input) (hx : Quiet network v x)
    (hY : ∀ w, Inv w (Y w)) : Conn v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step v Y hx
  rw [heq]
  have hk := step_keeps hx hY hst
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain0⟩ := step_parts hst
  obtain ⟨rs, hmain, hbase⟩ : ∃ rs, st.main = mainRib rs ∧ ∀ c ∈ network.routers[v].base, c ∈ rs :=
    ⟨_, hmain0, fun c hc => by simp only [Array.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))⟩
  have F := facts v
  constructor
  · intro ip hip
    obtain ⟨c, hc, hnr, hcB, hcn⟩ := F.nh ip hip
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := c.network)
      ⟨c, hbase c hc, rfl, hnr⟩
    have hyU : y ∈ UB network.routers[v].index := by
      rw [hidx]
      refine (Every.ofKeeps hk.2).1 y (hmain ▸ hy) ?_
      show blkB y.network = true; rw [hyn]; exact hcB
    have hf := F.fwd y hyU (by rw [hyn]; exact hcB)
    rw [hmain]
    exact resolvable_mainRib hy hf c.network.len.isLt (by rw [hyn]; exact hcn)
  · intro c hc hcA
    have ⟨hnr, honly⟩ := F.conn c hc hcA
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (p := c.network)
      ⟨c, hbase c hc, rfl, hnr⟩
    have hyA : blkA y.network = true := by rw [hyn]; exact hcA
    have hyU : y ∈ UA network.routers[v].index := by
      rw [hidx]
      exact (Every.ofKeeps hk.1).1 y (hmain ▸ hy) hyA
    have := honly y hyU hyA (mainRib_nonRouting hy)
    rw [hmain, ← this]
    exact hy


/-! ## `Has` at the origin: a CB-root -/

/-- What `originOk` gives. -/
structure OriginFacts (r : Router) : Prop where
  orig : ∃ p, r.bgp = some p ∧ p.aggregates = #[] ∧ ∃ c ∈ r.base, blkA c.network = true ∧
    ∃ name mech, (name, mech) ∈ bgpOrigination r.config p ∧ ∃ pol,
      name.bind r.config.routingPolicies.find? = some pol ∧
      ∃ y, Bgp.redistribute r.config p pol mech c = .ok (some y)
  ann : r.announcements = #[]
  self : ∀ y ∈ UA r.index, blkA y.network = true → y.nonRouting = true →
    (y.bgp.map (·.receivedFrom)) = some .self
  links : ∀ l ∈ r.bgpLinks, ∃ k, network.routers[l.sender]? = some k ∧
    inU blkA (UA l.sender) (sendFitsB blkA #[] k l.session.reverse r.config l.session) = true

theorem originFacts {r : Router} (h : originOk r = true) : OriginFacts r := by
  simp only [originOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hbgp, hann⟩, hself⟩, hlinks⟩ := h
  refine ⟨?_, by simpa using hann, ?_, ?_⟩
  · revert hbgp
    cases r.bgp with
    | none => simp
    | some p =>
      intro h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hagg, hany⟩ := h
      obtain ⟨c, hc, h⟩ := Array.any_eq_true'.mp hany
      simp only [Bool.and_eq_true] at h
      obtain ⟨hcA, h⟩ := h
      obtain ⟨⟨name, mech⟩, hnm, h⟩ := List.any_eq_true.mp h
      refine ⟨p, rfl, by simpa using hagg, c, hc, hcA, name, mech, hnm, ?_⟩
      revert h
      cases name.bind r.config.routingPolicies.find? with
      | none => simp
      | some pol =>
        intro h
        refine ⟨pol, rfl, ?_⟩
        dsimp only at h
        split at h
        · rename_i hy; exact ⟨_, hy⟩
        · simp at h
  · intro y hy hyA hyr
    have := (Array.all_eq_true'.mp hself) y hy
    simpa [hyA, hyr] using this
  · intro l hl
    have := (Array.all_eq_true'.mp hlinks) l hl
    revert this
    cases network.routers[l.sender]? with
    | none => simp
    | some k => intro h; exact ⟨k, rfl, h⟩

/-- A router's best paths are the selection among its candidates. -/
theorem best_eq {v : Fin n} {Y : Fin n → RouterState} {x : Input} {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st)
    {p : BgpProcess} (hp : network.routers[v].bgp = some p) :
    ∃ cands, network.routers[v].bgpCandidates network.routers p (network.states Y)
        (network.states Y network.routers[v].index)
        (Rib.ofRoutes (network.states Y network.routers[v].index).main) x = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p)
        (Rib.ofRoutes (network.states Y network.routers[v].index).main)
        (network.states Y network.routers[v].index).bgp cands).2 := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨cands, hc, congrArg Prod.snd heq⟩

/-- The origin's candidates for the destination are its own, non-routing, routes. -/
theorem origin_nonRouting {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) {x : Input}
    (hx : Quiet network originF x) {p : BgpProcess} (_hp : network.routers[originF].bgp = some p)
    (hagg : p.aggregates = #[]) {old : RouterState} {oldMain : Rib} {cands : Array Route}
    (hc : network.routers[originF].bgpCandidates network.routers p (network.states Y) old oldMain x
      = .ok cands) {b : Route} (hb : b ∈ cands) (hbn : b.network = dst) : b.nonRouting = true := by
  have O := originFacts origin_ok'
  have F := facts originF
  rcases bgpCandidates_from hc hb with ⟨pol, mech, y, _, hy⟩ | ⟨a, ha, _⟩ |
      ⟨l, hl, k, hk, xs, hxs, y, hy, hi⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hb'⟩
  · exact redistribute_nonRouting hy
  · rw [O.ann] at ha; simp at ha
  · exfalso
    obtain ⟨k', hk', hU⟩ := O.links l hl
    rw [hk] at hk'
    cases hk'
    have := received_fits hxs (states_inv hY l.sender).1 (F.links l hl).1 (F.links l hl).2.1 hU hy hi
    have := this (show blkA b.network = true by simp [blkA, hbn])
    simp at this
  · rw [hx] at ha; simp at ha
  · exfalso
    obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys b hb'
    rw [hagg] at ha; simp at ha

theorem origin_update (Y : Fin n → RouterState) (x : Input) (hx : Quiet network originF x)
    (hY : ∀ w, Inv w (Y w)) (hown : Conn originF (Y originF)) :
    Has originF (network.system.update originF Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step originF Y hx
  rw [heq]
  have hk := step_keeps hx hY hst
  have O := originFacts origin_ok'
  have F := facts originF
  obtain ⟨p, hp, hagg, c, hc, hcA, name, mech, hnm, pol, hpol, y, hy⟩ := O.orig
  obtain ⟨cands, hcands, hbest⟩ := best_eq hst hp
  have hcm : c ∈ (network.states Y network.routers[originF].index).main := by
    rw [states_idx]; exact hown.2 c hc hcA
  obtain ⟨z, hz, hzn⟩ := bgpCandidates_originated hcands hnm hpol hcm hy
  have hcn : c.network = dst := by simpa [blkA] using hcA
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[originF].index).main)
    (old := (network.states Y network.routers[originF].index).bgp) hz
  have hbn' : b.network = dst := by rw [hbn, hzn, redistribute_network hy, hcn]
  have hnr := origin_nonRouting hY hx hp hagg hcands (mem_selectBgp (Or.inr hb)) hbn'
  rw [← hbest] at hb
  have hbU : b ∈ UA network.routers[originF].index := by
    rw [hidx]
    exact (Every.ofKeeps hk.1).2.2.1 b hb (show blkA b.network = true by simp [blkA, hbn'])
  have hself := O.self b hbU (by simp [blkA, hbn']) hnr
  exact ⟨b, hb, hbn', Or.inl ⟨F.fromRib, hself⟩, by simp [sel, hnr]⟩


/-! ## `Has` over a link: the CB-edges -/

theorem learner_facts {v : Fin n} (hv : v.val ≠ origin) :
    network.routers[v].base.all (outsideB blkA ·.network) = true ∧
    ∀ y ∈ UA v.val, blkA y.network = true → y.nonRouting = false := by
  have h := fin_all learner_all v
  simp only [learnerOk, hidx, Bool.or_eq_true, beq_iff_eq, hv, false_or, Bool.and_eq_true,
    Array.all_eq_true'] at h
  refine ⟨Array.all_eq_true'.mpr h.1, fun y hy hyA => ?_⟩
  have := h.2 y hy
  simpa [hyA] using this

theorem edge_update (u v : Fin n) (he : edgeOk u v = true) (Y : Fin n → RouterState) (x : Input)
    (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w)) (hprem : Has u (Y u))
    (hown : Conn v (Y v)) : Has v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step v Y hx
  rw [heq]
  have hk := step_keeps hx hY hst
  have F := facts v
  simp only [edgeOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at he
  obtain ⟨hv, hl⟩ := he
  obtain ⟨l, hl, hll⟩ := Array.any_eq_true'.mp hl
  simp only [Bool.and_eq_true, beq_iff_eq] at hll
  obtain ⟨hlu, hlink⟩ := hll
  obtain ⟨p, hp, hmp⟩ := F.bgp
  obtain ⟨cands, hcands, hbest⟩ := best_eq hst hp
  -- The sender's best path, and what it becomes over the link.
  obtain ⟨r0, hr0, hr0n, hkeep, hsel⟩ := hprem
  have hr0A : blkA r0.network = true := by simp [blkA, hr0n]
  have hr0U : r0 ∈ UA u.val := (Every.ofKeeps (hY u).1).2.2.1 r0 hr0 hr0A
  have hku : network.routers[l.sender]? = some network.routers[u] := by
    rw [hlu]; simp
  unfold linkOk at hlink
  rw [hku] at hlink
  simp only [] at hlink
  have hr := (Array.all_eq_true'.mp hlink) r0 (hlu ▸ hr0U)
  simp only [hr0A, hlu ▸ hsel, Bool.not_true, Bool.false_or] at hr
  split at hr
  case h_2 => simp at hr
  rename_i e hexp
  split at hr
  case h_2 => simp at hr
  rename_i z himp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hku
  have hpu : ∃ pu, network.routers[u].bgp = some pu := by
    have := (F.links l hl).2.2
    rw [hku] at this
    simp only [Option.map_some, Option.getD_some, Option.isSome_iff_exists] at this
    exact this
  obtain ⟨pu, hpu⟩ := hpu
  have hsu : network.states Y l.sender = Y u := by rw [hlu]; exact states_fin Y u
  have hemem : e ∈ xs := by
    refine exports_mem_keep hxs hpu (F.links l hl).1 (hsu ▸ hr0) ?_ hexp
    rw [hsu]
    exact hkeep
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[v].index).main) z = true := by
    rw [states_idx]
    unfold resolvedIn
    split
    · rename_i nh hnh
      rw [hnh] at hr
      simp only [Array.contains_iff_mem] at hr
      simp [hown.1 nh hr]
    · rfl
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hku xs hxs e hemem z himp hres
  have hyn : y.network = dst := by
    have h1 : y.network = z.network := congrArg Prod.fst hyk
    rw [h1]
    rw [(importRoute_network himp).1, (exportRoute_network hexp).1, hr0n]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[v].index).main)
    (old := (network.states Y network.routers[v].index).bgp) hy
  have hbn' : b.network = dst := hbn.trans hyn
  have hbsel := hb
  rw [← hbest] at hb
  have hbA : blkA b.network = true := by simp [blkA, hbn']
  have hbU : b ∈ UA v.val := (Every.ofKeeps hk.1).2.2.1 b hb hbA
  obtain ⟨hbase, hlearn⟩ := learner_facts hv
  have hbnr := hlearn b hbU hbA
  -- The best path is active in the main RIB: it is the only routing route offered for the
  -- destination.
  have hold := (states_inv hY network.routers[v].index).1
  obtain ⟨others, hout, hmain⟩ := step_main_block hst F.blockA hbase hold
    (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
  rw [hp] at hmain
  simp only [exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
  have hbm : b ∈ mainRib (others ++ st.bgpBest.filter (!·.nonRouting)) := by
    refine mem_mainRib_of_only (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩))
      hbnr fun y hy hyn _ => ?_
    rcases Array.mem_append.mp hy with hy | hy
    · exact absurd (show blkA y.network = true by rw [hyn]; exact hbA) (hout y hy)
    · rw [hbest] at hy hb
      exact selectBgp_best_unique (Array.mem_filter.mp hy).1 hb hyn
  refine ⟨b, hb, hbn', Or.inr ?_, by simp [sel, hv]⟩
  rw [hmain]
  exact isActive_mainRib hbm


/-! ## The CB-graph -/

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

/-- The CB-graph of the fat tree for the destination. -/
def graph : SystemCBGraph network.system (Quiet network) Nat ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    simp only [edges, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at he
    obtain ⟨v, u, h⟩ := he
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      exact hc.1
    · cases h
  inv_empty _ := ⟨keepsBlock_empty, keepsBlock_empty⟩
  inv_update v Y x hx hY := inv_update v Y x hx hY
  root_update r hr Y x hx hY hown := by
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · show Q v 0 _
      simp only [Q, ↓reduceIte]
      exact conn_update v Y x hx hY
    · show Q originF 1 _
      simp only [Q, Nat.one_ne_zero, ↓reduceIte]
      have := hown 0 (by simp)
      simp only [Q, ↓reduceIte] at this
      exact origin_update Y x hx hY this
  edge_update e he Y x hx hY hprem hown := by
    simp only [edges, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at he
    obtain ⟨v, u, h⟩ := he
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hc
      show Q v 1 _
      simp only [Q, Nat.one_ne_zero, ↓reduceIte] at hprem ⊢
      have := hown 0 (by simp)
      simp only [Q, ↓reduceIte] at this
      exact edge_update u v hc.2 Y x hx hY hprem this
    · cases h

/-- Every router's `Has` is connected to the roots. -/
theorem has_connected : ∀ f ∈ (List.finRange n).map (fun v => (v, 1)),
    Connected graph.roots graph.edges f.1 f.2 := by
  intro f hf
  simp only [List.mem_map, List.mem_finRange, true_and] at hf
  obtain ⟨v, rfl⟩ := hf
  exact Connected.of_connected (fin_all all_connected v)

end FatTree.Irregular.K4.Proof
