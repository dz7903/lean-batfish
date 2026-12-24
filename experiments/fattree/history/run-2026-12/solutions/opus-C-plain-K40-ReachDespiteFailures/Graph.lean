import experiments.fattree.runs.trial.Iface
import experiments.fattree.runs.trial.Nets
import experiments.fattree.spec.Properties.ReachDespiteFailures

/-!
# The CB-graph of a fat tree under the policy `plain`, for the destination `dst`

For any network `N` built from a snapshot `s` whose structure passes the checks of `Facts` (by
computation, on the topology and the configurations) and whose links satisfy the verification
conditions of `table N s` (by the SMT solver, `link_classes`), this file builds a CB-graph of
`N.system` (`graph`) and concludes that every edge router selects a route for `dst` when any
`k` links fail, given more than `k` link-disjoint chains to each edge router (`reach`).

* The invariant of router `v` is `KeepsBlockP` with the interface of its role (`Iface`).
* The converged predicates (`Q`): `conn`, the next hops of `v`'s sessions resolve in its main
  RIB; `orig`, the origin's main RIB holds its connected route for `dst`; `sel`, `v` selects a
  route for `dst`, and its BGP routes for `dst` (main RIB and best paths) are shortest
  (`Short`).
* The CB-roots: `conn` at every router; `orig` at the origin, and `sel` at the origin given
  `orig`. The CB-edges: `sel` over every link that goes one step away from the origin, given
  the receiver's `conn`.
-/

namespace FatTree.PlainProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory LeanBatfish.Policy Std.WP
  LeanBatfish.Theory.IndexedCBGraph

/-- The block: the destination. -/
def block (p : Prefix) : Bool := p == dst

/-- The role of the router at position `k`. -/
def roleAt (N : Network) (k : Nat) : Role := roleOfHost (N.routers[k]!.config.hostname)

/-- The interfaces. -/
def P (N : Network) (k : Nat) : Route → Prop := Iface (roleAt N k)

/-! ## Structural facts, checked by computation -/

/-- A connected route of the router's own that resolves `ip`. -/
def connFor (r : Router) (ip : Ip) : Bool :=
  r.base.any fun c => !c.nonRouting && !c.nonForwarding && c.admin == 0 && c.metric == 0 &&
    (List.range 33).any fun len => if h : len < 33 then c.network == Prefix.make ip ⟨len, h⟩ else false

/-- The checks on one router. -/
def routerB (N : Network) (r : Router) : Bool :=
  r.conditionalStatics.all (outsideB block ·.network) &&
  r.vrf.generatedRoutes.all (outsideB block ·.network) &&
  r.ospfLocal.all (outsideB block ·.network) &&
  r.isisLocal1.all (outsideB block ·.network) &&
  r.isisLocal2.all (outsideB block ·.network) &&
  r.ospf.isNone && r.isis.isNone && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.announcements.isEmpty && r.externalPeers.isEmpty &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.base.all (fun y => y.bgp.isNone && !y.generated &&
    (outsideB block y.network || roleOfHost r.config.hostname == .origin)) &&
  r.bgpLinks.all (fun l => decide (l.sender < N.size) && l.sender != r.index &&
    !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty && connFor r l.session.remoteIp &&
    r.bgpLinks.all (fun l' => l'.sender == l.sender || l'.session.remoteIp != l.session.remoteIp))

/-- The origin's connected route for `dst`. -/
def originB (r : Router) : Bool :=
  r.base.any fun c => c.network == dst && c.protocol == .connected && c.bgp.isNone &&
    !c.generated && !c.nonRouting && c.admin == 0 && c.metric == 0

/-- The structural facts the proof needs, all checked by computation. -/
structure Facts (N : Network) (s : Snapshot) : Prop where
  index : ∀ i : Fin N.size, N.routers[i].index = i.val
  cfg : ∀ i : Fin N.size, N.routers[i].config = configAt s i
  step : N.stepCheck = true
  routers : ∀ i : Fin N.size, routerB N N.routers[i] = true
  origin : ∀ i : Fin N.size, roleAt N i = .origin → originB N.routers[i] = true

/-! ## The CB-graph -/

/-- The indices of the converged predicates: numbers, so that the computations on the CB-graph
(`chainsOk`, `findChains`) compare and hash them with compiled code. -/
abbrev Idx := Nat
/-- The next hops of the router's sessions resolve. -/
abbrev iConn : Idx := 0
/-- The origin's main RIB holds its connected route for `dst`. -/
abbrev iOrig : Idx := 1
/-- The router selects a route for `dst`, and its BGP routes for it are shortest. -/
abbrev iSel : Idx := 2

def Inv (N : Network) (v : Fin N.size) (x : RouterState) : Prop := KeepsBlockP block (P N v) x

def Q (N : Network) (v : Fin N.size) : Idx → RouterState → Prop
  | 0, x => ∀ l ∈ N.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true
  | 1, x => ∃ y ∈ x.main, y.network = dst ∧ y.protocol = .connected ∧ y.bgp = none ∧
      y.generated = false ∧ y.nonRouting = false
  | 2, x => (∃ r ∈ x.bgpBest, r.network = dst ∧ r.bgp.isSome = true) ∧
      ∀ r ∈ x.main ++ x.bgpBest, r.network = dst → r.isBgpRoute = true → Short (roleAt N v) r
  | _, _ => True

def roots (N : Network) : List (Root N.size Idx) :=
  (List.finRange N.size).flatMap fun (v : Fin N.size) =>
    [{ router := v, concl := iConn }] ++
    if roleAt N v == .origin then
      [{ router := v, concl := iOrig }, { router := v, own := [iOrig], concl := iSel }]
    else []

def edges (N : Network) : List (Edge N.size Idx) :=
  (List.finRange N.size).flatMap fun (v : Fin N.size) =>
    N.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < N.size then
        if (roleAt N v).dist == (roleAt N l.sender).dist + 1 then
          some { src := ⟨l.sender, h⟩, prem := iSel, dst := v, own := [iConn], concl := iSel }
        else none
      else none


/-- The conditions on the origin's redistribution, triples about `Bgp.redistribute` on its
configuration: it keeps the origin's interface, and it originates a route for `dst` from the
connected route. -/
structure OriginVc (N : Network) : Prop where
  keep : ∀ v : Fin N.size, roleAt N v = .origin → ∀ p, N.routers[v].bgp = some p →
    ∀ name mech, (name, mech) ∈ bgpOrigination N.routers[v].config p →
    ∀ pol, name.bind N.routers[v].config.routingPolicies.find? = some pol →
    ∀ x, Iface .origin x → x.network = dst →
    FitsOptP block (fun z => Iface .origin z ∧ z.bgp.isSome = true)
      (Bgp.redistribute N.routers[v].config p pol mech x)
  make : ∀ v : Fin N.size, roleAt N v = .origin → ∀ p, N.routers[v].bgp = some p →
    ∃ name mech, (name, mech) ∈ bgpOrigination N.routers[v].config p ∧
    ∃ pol, name.bind N.routers[v].config.routingPolicies.find? = some pol ∧
    ∀ y : Route, y.network = dst → y.protocol = .connected → y.bgp = none → y.generated = false →
      y.nonRouting = false →
      ∃ z, Bgp.redistribute N.routers[v].config p pol mech y = .ok (some z) ∧ z.network = dst


instance (N : Network) (i : Fin N.size) : Decidable (IsEdge N i) :=
  inferInstanceAs (Decidable (tier _ = _))

theorem linkFacts {N : Network} {s : Snapshot} (hf : Facts N s) (v : Fin N.size) {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) :
    l.sender < N.size ∧ l.sender ≠ v.val ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.advertiseInactive = true ∧
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty = true ∧
    connFor N.routers[v] l.session.remoteIp = true ∧
    ∀ l' ∈ N.routers[v].bgpLinks, l'.sender = l.sender ∨ l'.session.remoteIp ≠ l.session.remoteIp := by
  have hr := hf.routers v
  simp only [routerB, Bool.and_eq_true, Array.all_eq_true'] at hr
  have h := hr.2 l hl
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.not_eq_true',
    Array.all_eq_true', Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, ?_, h3, h4, h5, h6, fun l' hl' => h7 l' hl'⟩
  rw [← hf.index v]; exact h2
section
variable {N : Network} {s : Snapshot}


theorem roleAt_fin (N : Network) (v : Fin N.size) :
    roleAt N v = roleOfHost N.routers[v].config.hostname := by
  simp [roleAt]

theorem states_fin (N : Network) (Y : N.system.States) (v : Fin N.size) :
    N.states Y v.val = Y v := by
  exact dif_pos v.isLt

theorem inv_states {N : Network} {Y : Fin N.size → RouterState} (hY : ∀ w, Inv N w (Y w)) (k : Nat) :
    KeepsBlockP block (P N k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlockP_empty

theorem update_step {N : Network} {s : Snapshot} (hf : Facts N s) (v : Fin N.size)
    (Y : N.system.States) (x : Input) (hx : Quiet N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st ∧ N.system.update v Y x = st :=
  update_ok N hf.step v Y x (by intro a ha; simp only [Quiet] at hx; subst hx; simp at ha)


/-- The spec of the link `l` of router `v`, with a kind. -/
def specOf (N : Network) (v : Fin N.size) (l : BgpLink) (k : Kind) (main : Bool := false) :
    LinkSpec Label :=
  { sender := l.sender, receiver := N.routers[v].index, session := l.session, main := main,
    label := (k, roleAt N l.sender, roleAt N v) }
theorem mem_linkSpecs {N : Network} (v : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) :
    specOf N v l .keep ∈ linkSpecs N ∧
    (roleAt N l.sender = .origin → specOf N v l .keepMain true ∈ linkSpecs N) ∧
    ((roleAt N v).dist = (roleAt N l.sender).dist + 1 →
      specOf N v l .through ∈ linkSpecs N ∧ specOf N v l .deliver ∈ linkSpecs N) := by
  have hv := roleAt_fin N v
  refine ⟨?_, fun ho => ?_, fun hd => ⟨?_, ?_⟩⟩ <;> unfold linkSpecs <;>
    refine List.mem_flatMap.mpr ⟨N.routers[v], Array.getElem_mem_toList _,
      List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, ?_⟩⟩
  · simp [specOf, roleAt]
  · simp only [roleAt] at ho; simp [specOf, roleAt, ho]
  · rw [hv] at hd; simp only [roleAt] at hd; simp [specOf, roleAt]; exact hd
  · rw [hv] at hd; simp only [roleAt] at hd; simp [specOf, roleAt]; exact hd

theorem vc_keep {N : Network} {s : Snapshot}
    (hkeep : ∀ l ∈ (table N s notThrough).links, (table N s notThrough).Vc l)
    {spec : LinkSpec Label} (hs : spec ∈ linkSpecs N) (hk : spec.label.1 ≠ .through) :
    (table N s notThrough).Vc spec :=
  hkeep spec (List.mem_filter.mpr ⟨hs, by simp [notThrough, hk]⟩)

theorem vc_through {N : Network} {s : Snapshot}
    (hthrough : ∀ l ∈ (table N s throughOnly).links, (table N s throughOnly).Vc l)
    {spec : LinkSpec Label} (hs : spec ∈ linkSpecs N) (hk : spec.label.1 = .through) :
    (table N s throughOnly).Vc spec :=
  hthrough spec (List.mem_filter.mpr ⟨hs, by simp [throughOnly, hk]⟩)

/-- What a router sends over a link fits the receiver's interface. -/
theorem sendFits {N : Network} {s : Snapshot} (hf : Facts N s)
    (hkeep : ∀ l ∈ (table N s notThrough).links, (table N s notThrough).Vc l)
    (v : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) {k : Router}
    (hk : N.routers[l.sender]? = some k) (x : Route) (hx : P N l.sender x) (hin : InBlock block x) :
    SendFitsP block (fun z => Iface (roleAt N v) z ∧ z.bgp.map (·.receivedFrom) = some (.ip l.session.remoteIp))
      k l.session.reverse N.routers[v].config l.session x := by
  obtain ⟨hlt, -⟩ := linkFacts hf v hl
  have hkc : k.config = configAt s l.sender := by
    have : N.routers[l.sender] = k := by simpa [hlt] using hk
    rw [← this]; exact hf.cfg ⟨l.sender, hlt⟩
  rw [hf.cfg v]
  obtain ⟨hb, hm, -⟩ := mem_linkSpecs v hl
  have hnet : ∀ p, (table N s notThrough).net = some p → x.network = p := by
    intro p hp; simp only [table, Option.some.injEq] at hp; subst hp
    simpa [InBlock, block] using hin
  have hvc := vc_keep hkeep hb (by simp [specOf])
  have hvc' := hvc x hnet
  simp only [table, xfer, specOf, hf.index v] at hvc'
  refine sendFitsP_of_main hkc ?_ ?_
  · -- BGP routes
    unfold P at hx
    generalize roleAt N l.sender = ru at hx hvc' hm
    cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      cases ru <;> simp only [Pre, Post, Err] at hvc' <;> first
        | exact hvc' hx
        | exact hvc' ⟨hx.1, a, hb, hx.2 a hb⟩
  · intro hnb
    unfold P at hx
    generalize hru : roleAt N l.sender = ru at hx hm
    cases ru
    case origin =>
      have hb : x.bgp = none := by
        cases hb : x.bgp with
        | none => rfl
        | some a => simp [Route.isBgpRoute, hb, hx.1] at hnb
      refine ⟨hx.1, ?_⟩
      have := vc_keep hkeep (hm rfl) (by simp [specOf]) x hnet
      simp only [table, xfer, specOf, hf.index v, Pre, Post, Err] at this
      exact triple_mono (this ⟨hb, hx.1⟩) fun o h z hz => ⟨(h z hz).1, (h z hz).2.2⟩
    all_goals
      obtain ⟨_, hg, a, ha, _⟩ := hx
      simp [Route.isBgpRoute, ha, hg] at hnb
theorem Iface.isBgp {ρ : Role} (hρ : ρ ≠ .origin) {x : Route} (hx : Iface ρ x) :
    x.isBgpRoute = true := by
  cases ρ
  · exact absurd rfl hρ
  all_goals
    obtain ⟨_, hg, a, ha, _⟩ := hx
    simp [Route.isBgpRoute, ha, hg]

theorem P_index {N : Network} {s : Snapshot} (hf : Facts N s) (v : Fin N.size) :
    P N N.routers[v].index = Iface (roleOfHost N.routers[v].config.hostname) := by
  rw [hf.index v]; unfold P; rw [roleAt_fin]

/-- The conditions of `step_blockP` at every router. -/
theorem blockRouter {N : Network} {s : Snapshot} (hf : Facts N s)
    (hkeep : ∀ l ∈ (table N s notThrough).links, (table N s notThrough).Vc l)
    (ho : OriginVc N) (v : Fin N.size) :
    BlockRouterP N block (P N) (fun _ _ _ => False) N.routers[v] := by
  have hr := hf.routers v
  simp only [routerB, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hst, hgen⟩, hol⟩, hi1⟩, hi2⟩, hospf⟩, hisis⟩, -⟩, -⟩, hann⟩, hext⟩, hbgp⟩,
    hbase⟩, -⟩ := hr
  have hPv := P_index hf v
  simp only [Fin.getElem_fin] at *
  refine ⟨?_, hst, hgen, hol, hi1, hi2, ?_, ?_, ?_⟩
  · intro y hy hin
    rw [hPv]
    simp only [Array.all_eq_true'] at hbase
    have := hbase y hy
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true', Bool.or_eq_true,
      beq_iff_eq] at this
    obtain ⟨⟨hb, hg⟩, ho'⟩ := this
    rcases ho' with ho' | ho'
    · simp [outsideB, InBlock] at ho' hin; rw [hin] at ho'; cases ho'
    · rw [ho']; exact ⟨hg, fun a ha => by rw [hb] at ha; cases ha⟩
  · unfold OspfOwnP; simp only [Option.isNone_iff_eq_none] at hospf; simp [hospf]
  · unfold IsisOwnP; simp only [Option.isNone_iff_eq_none] at hisis; simp [hisis]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Array.isEmpty_iff] at hann; simp [hann]
    · intro p hp; rw [hp] at hbgp
      simp only [Bool.and_eq_true, Array.isEmpty_iff] at hbgp; simp [hbgp.1]
    · intro p hp name mech hmem pol hpol x hx hin
      rw [hPv] at hx ⊢
      by_cases hor : roleOfHost N.routers[(v : Nat)].config.hostname = .origin
      · rw [hor] at hx ⊢
        have := ho.keep v (by rw [roleAt_fin]; simpa using hor) p (by simpa using hp) name mech
          (by simpa using hmem) pol (by simpa using hpol) x hx (by simpa [InBlock, block] using hin)
        intro y hy hin'; exact (this y hy hin').1
      · rw [redistribute_bgp (Iface.isBgp hor hx)]
        intro y hy; cases hy
    · intro ip s' hmem; simp only [Array.isEmpty_iff] at hext; simp [hext] at hmem
    · intro l hl k _; exact (linkFacts hf v hl).2.2.1
    · intro l hl k _
      have := (linkFacts hf v hl).2.2.2.2.1
      simp only [Array.isEmpty_iff] at this; simp [this]
    · intro l hl k hk x hx hin
      refine SendFitsP.mono (sendFits hf hkeep v hl hk x hx hin) fun z hz => ?_
      have := hz.1; rw [roleAt_fin] at this; rw [hPv]; simpa using this

theorem inv_update (hf : Facts N s) (hkeep : ∀ l ∈ (table N s notThrough).links, (table N s notThrough).Vc l)
    (ho : OriginVc N) (v : Fin N.size) (Y : N.system.States) (x : Input) (hx : Quiet N v x)
    (hY : ∀ w, Inv N w (Y w)) : Inv N v (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step hf v Y x hx
  rw [heq]
  have hi := hf.index v
  have := step_blockP hst (blockRouter hf hkeep ho v) (by rw [hi]; exact inv_states hY v)
    (by simp only [Quiet] at hx; subst hx; simp) (fun l _ => inv_states hY _)
    (fun l _ => inv_states hY _) (fun l _ => inv_states hY _)
  rw [hi] at this; exact this


/-- A routing route of the best distance and metric is in the main RIB. -/
theorem mem_mainRib_of_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- What the main RIB holds after an update: the base routes are offered to it. -/
theorem main_of_update {N : Network} {s : Snapshot} (hf : Facts N s) (v : Fin N.size)
    (Y : N.system.States) (x : Input) (hx : Quiet N v x) :
    ∃ rest, (N.system.update v Y x).main = mainRib (N.routers[v].base ++ rest) := by
  obtain ⟨st, hst, heq⟩ := update_step hf v Y x hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  rw [heq, hmain, hf.index v] at *
  simp only [Array.append_assoc, states_fin] at hmain ⊢
  exact ⟨_, rfl⟩

theorem root_conn (hf : Facts N s) (v : Fin N.size) (Y : N.system.States) (x : Input)
    (hx : Quiet N v x) : Q N v iConn (N.system.update v Y x) := by
  intro l hl
  obtain ⟨rest, hmain⟩ := main_of_update hf v Y x hx
  rw [hmain]
  have hc := (linkFacts hf v hl).2.2.2.2.2.1
  simp only [connFor, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    List.any_eq_true, List.mem_range] at hc
  obtain ⟨c, hc, ⟨⟨⟨⟨hnr, hnf⟩, ha⟩, hm⟩, len, hlen, hnet⟩⟩ := hc
  rw [dif_pos (by omega)] at hnet
  simp only [beq_iff_eq] at hnet
  exact resolvable_mainRib (mem_mainRib_of_zero (Array.mem_append_left _ hc) hnr ha hm) hnf
    (by omega) hnet

theorem root_orig (hf : Facts N s) (v : Fin N.size) (hv : roleAt N v = .origin)
    (Y : N.system.States) (x : Input) (hx : Quiet N v x) :
    Q N v iOrig (N.system.update v Y x) := by
  obtain ⟨rest, hmain⟩ := main_of_update hf v Y x hx
  show ∃ y ∈ (N.system.update v Y x).main, _
  rw [hmain]
  have hc := hf.origin v hv
  simp only [originB, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    Option.isNone_iff_eq_none] at hc
  obtain ⟨c, hc, ⟨⟨⟨⟨⟨⟨hn, hp⟩, hb⟩, hg⟩, hnr⟩, ha⟩, hm⟩⟩ := hc
  exact ⟨c, mem_mainRib_of_zero (Array.mem_append_left _ hc) hnr ha hm, hn, hp, hb, hg, hnr⟩
/-- The BGP RIB after an update is the selection among the candidates. -/
theorem cands_of_update {N : Network} {s : Snapshot} (hf : Facts N s) (v : Fin N.size)
    (Y : N.system.States) (x : Input) (hx : Quiet N v x) :
    ∃ p cands, N.routers[v].bgp = some p ∧
      N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) x =
        .ok cands ∧
      ((N.system.update v Y x).bgp, (N.system.update v Y x).bgpBest) =
        selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands ∧
      ∃ rest, (N.system.update v Y x).main = mainRib (rest ++ (exposed (Bgp.ribSettings p)
        (N.system.update v Y x).bgp (N.system.update v Y x).bgpBest).filter (!·.nonRouting)) := by
  obtain ⟨st, hst, heq⟩ := update_step hf v Y x hx
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, hmain⟩ := step_parts hst
  rw [hf.index v, states_fin] at hbgp
  have hr := hf.routers v
  simp only [routerB, Bool.and_eq_true] at hr
  have hb := hr.1.1.2
  cases hp : N.routers[v].bgp with
  | none => rw [hp] at hb; cases hb
  | some p =>
    obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
    subst heq
    refine ⟨p, cands, rfl, hc, hsel, ?_⟩
    rw [hmain, hp]
    exact ⟨_, rfl⟩

/-- The candidates of an update fit `Q'`, when redistribution and what neighbors send of `Pk`
do, and the neighbors' tables fit `Pk`. -/
theorem cands_fit {N : Network} {s : Snapshot} (hf : Facts N s) {v : Fin N.size}
    {Y : N.system.States} {x : Input} (hx : Quiet N v x) (hY : ∀ w, Inv N w (Y w))
    {p : BgpProcess} (hp : N.routers[v].bgp = some p) {cands : Array Route}
    (hc : N.routers[v].bgpCandidates N.routers p (N.states Y) (Y v) (Rib.ofRoutes (Y v).main) x =
      .ok cands)
    (Q' : Route → Prop) (Pk : Nat → Route → Prop)
    (horigin : ∀ name mech, (name, mech) ∈ bgpOrigination N.routers[v].config p →
      ∀ pol, name.bind N.routers[v].config.routingPolicies.find? = some pol →
      ∀ x, P N v x → InBlock block x →
        FitsOptP block Q' (Bgp.redistribute N.routers[v].config p pol mech x))
    (hsend : ∀ l ∈ N.routers[v].bgpLinks, ∀ k, N.routers[l.sender]? = some k →
      ∀ x, Pk l.sender x → InBlock block x →
      SendFitsP block Q' k l.session.reverse N.routers[v].config l.session x)
    (hmainPk : ∀ l ∈ N.routers[v].bgpLinks, Every (FitsP block (Pk l.sender)) (N.states Y l.sender).main)
    (hbestPk : ∀ l ∈ N.routers[v].bgpLinks,
      Every (FitsP block (Pk l.sender)) (N.states Y l.sender).bgpBest) :
    Every (FitsP block Q') cands := by
  have hr := hf.routers v
  simp only [routerB, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hann⟩, hext⟩, hbgp⟩, -⟩, -⟩ := hr
  rw [hp] at hbgp
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at hbgp hann hext
  refine bgpCandidates_fits (M := fun _ _ => False) hc (by simp only [Fin.getElem_fin] at hann; simp [hann]) (by simp [hbgp.1])
    horigin (fun _ _ _ _ h _ => h.elim) (fun l hl _ _ => (linkFacts hf v hl).2.2.1)
    (fun l hl _ _ => by have := (linkFacts hf v hl).2.2.2.2.1; simp only [Array.isEmpty_iff] at this; simp [this])
    hsend ?_ (by simp only [Quiet] at hx; subst hx; simp) hmainPk hbestPk
  have := (Every.ofKeepsP (hY v)).1
  exact this

theorem root_sel (hf : Facts N s)
    (hkeep : ∀ l ∈ (table N s notThrough).links, (table N s notThrough).Vc l) (ho : OriginVc N) (v : Fin N.size) (hv : roleAt N v = .origin)
    (Y : N.system.States) (x : Input) (hx : Quiet N v x) (hY : ∀ w, Inv N w (Y w))
    (hown : Q N v iOrig (Y v)) : Q N v iSel (N.system.update v Y x) := by
  obtain ⟨p, cands, hp, hc, hsel, -⟩ := cands_of_update hf v Y x hx
  have hfit := cands_fit hf hx hY hp hc (fun z => Iface .origin z ∧ z.bgp.isSome = true) (P N)
    (fun name mech hmem pol hpol x hx hin => ho.keep v hv p hp name mech hmem pol hpol x
      (by unfold P at hx; rw [hv] at hx; exact hx) (by simpa [InBlock, block] using hin))
    (fun l hl k hk x hx hin => SendFitsP.mono (sendFits hf hkeep v hl hk x hx hin) fun z hz =>
      ⟨by rw [hv] at hz; exact hz.1, by cases h : z.bgp <;> simp_all⟩)
    (fun l _ => (Every.ofKeepsP (inv_states hY l.sender)).1)
    (fun l _ => (Every.ofKeepsP (inv_states hY l.sender)).2.2.1)
  refine ⟨?_, fun r _ _ _ => by rw [hv]; trivial⟩
  obtain ⟨y, hy, hyn, hyp, hyb, hyg, hynr⟩ := hown
  obtain ⟨name, mech, hmem, pol, hpol, hred⟩ := ho.make v hv p hp
  obtain ⟨z, hz, hzn⟩ := hred y hyn hyp hyb hyg hynr
  unfold Router.bgpCandidates at hc
  obtain ⟨originated, horig, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  subst hc
  have hmem' := hmem
  unfold bgpOrigination at hmem'
  obtain ⟨zs, hzs0⟩ := collect_each horig hmem'
  have hzs := hzs0
  simp only [hpol] at hzs
  have hy' : y ∈ (Y v).main.toList := Array.mem_toList_iff.mpr hy
  have hzz : z ∈ zs := collect_mem hzs hy' (zs := #[z])
    (by simp only [Fin.getElem_fin] at hz; simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  have hzo : z ∈ originated := collect_mem horig hmem' hzs0 hzz
  obtain ⟨y1, hy1, hy1n⟩ := localBest_nets p hzo
  obtain ⟨y2, hy2, hy2n⟩ := evictSameSource_nets
    (Array.mem_append_left _ (Array.mem_append_left _ hy1) :
      y1 ∈ localBest p originated ++ _ ++ _)
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy2
  have : (N.system.update v Y x).bgpBest = _ := congrArg Prod.snd hsel
  rw [this]
  have hbn' : b.network = dst := by rw [hbn, hy2n, hy1n, hzn]
  exact ⟨b, hb, hbn', (hfit b (mem_selectBgp (Or.inr hb)) (by simp [InBlock, block, hbn'])).2⟩

/-- A router sends, over a session without add-path that advertises inactive routes, the export
of each of its best paths. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) (hadv : s.advertiseInactive = true) {r : Route}
    (hr : r ∈ ks.bgpBest) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · simp [hadv, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

theorem dom_vc : ∀ ρ : Role, ρ ≠ .origin → Dominates (Iface ρ) (Short ρ) := by
  intro ρ hρ
  cases ρ
  · exact absurd rfl hρ
  all_goals dominates_vc [Iface, Short, AttrOk, Role.dist, Role.shape]

theorem edge_sel (hf : Facts N s) (hkeep : ∀ l ∈ (table N s notThrough).links, (table N s notThrough).Vc l)
    (hthrough : ∀ l ∈ (table N s throughOnly).links, (table N s throughOnly).Vc l)
    (ho : OriginVc N) (u v : Fin N.size) (l : BgpLink) (hl : l ∈ N.routers[v].bgpLinks)
    (hlu : l.sender = u.val) (hd : (roleAt N v).dist = (roleAt N u).dist + 1)
    (Y : N.system.States) (x : Input) (hx : Quiet N v x) (hY : ∀ w, Inv N w (Y w))
    (hu : Q N u iSel (Y u)) (hconn : Q N v iConn (Y v)) : Q N v iSel (N.system.update v Y x) := by
  obtain ⟨p, cands, hp, hc, hsel, -⟩ := cands_of_update hf v Y x hx
  have hvo : roleAt N v ≠ .origin := by
    intro h; rw [h] at hd; simp [Role.dist] at hd
  obtain ⟨hlt, -, hadd, hadv, -, -, hdist⟩ := linkFacts hf v hl
  have hd' : (roleAt N v).dist = (roleAt N l.sender).dist + 1 := by rw [hlu]; exact hd
  obtain ⟨-, -, hthr⟩ := mem_linkSpecs v hl
  obtain ⟨hsthr, hsdel⟩ := hthr hd'
  have hnetU : ∀ p, (table N s notThrough).net = some p → ∀ r : Route, r.network = dst →
      r.network = p := by
    intro p hp r hr; simp only [table, Option.some.injEq] at hp; rw [← hp]; exact hr
  -- The candidates: in the interface, and shortest if they come from `u`.
  let ip := l.session.remoteIp
  let Q' : Route → Prop := fun z => Iface (roleAt N v) z ∧
    (z.bgp.map (·.receivedFrom) = some (.ip ip) → Short (roleAt N v) z)
  let Pk : Nat → Route → Prop := fun k z => P N k z ∧
    (k = u.val → z.isBgpRoute = true → Short (roleAt N u) z)
  have hfit : Every (FitsP block Q') cands := by
    refine cands_fit hf hx hY hp hc Q' Pk ?_ ?_ ?_ ?_
    · intro name mech _ pol _ y hy _
      rw [redistribute_bgp (Iface.isBgp hvo hy)]
      intro z hz; cases hz
    · intro l' hl' k hk y hy hin
      by_cases hs : l'.sender = u.val
      · -- the deliver condition of the link
        obtain ⟨hlt', -⟩ := linkFacts hf v hl'
        have hkc : k.config = configAt s l'.sender := by
          have : N.routers[l'.sender] = k := by simpa [hlt'] using hk
          rw [← this]; exact hf.cfg ⟨l'.sender, hlt'⟩
        have hd'' : (roleAt N v).dist = (roleAt N l'.sender).dist + 1 := by rw [hs]; exact hd
        obtain ⟨-, -, hthr'⟩ := mem_linkSpecs v hl'
        have hdel := vc_keep hkeep (hthr' hd'').2 (by simp [specOf])
        have hnet : ∀ p, (table N s notThrough).net = some p → y.network = p :=
          fun p hp => hnetU p hp y (by simpa [InBlock, block] using hin)
        have hdel' := hdel y hnet
        simp only [table, xfer, specOf, hf.index v] at hdel'
        rw [hf.cfg v]
        obtain ⟨hyP, hyS⟩ := hy
        unfold P at hyP
        rw [hs] at hyS
        refine sendFitsP_of_main hkc ?_ ?_
        · cases hb : y.bgp with
          | none => exact triple_bgp_none hb
          | some a =>
            have t : Triple (transfer (configAt s l'.sender) (configAt s v) l'.session y) True
                (Post (.deliver, roleAt N l'.sender, roleAt N v) l'.session.remoteIp)
                (Err (.deliver, roleAt N l'.sender, roleAt N v)) := by
              generalize hru : roleAt N l'.sender = ru at hyP hdel' ⊢
              rw [hs] at hru; rw [hru] at hyS
              cases ru <;> simp only [Pre] at hdel' <;> first
                | exact hdel' ⟨hyP.1, a, hb, hyP.2 a hb⟩
                | exact hdel' ⟨hyP, hyS rfl (Iface.isBgp (by simp) hyP)⟩
            simp only [Post, Err] at t
            exact triple_mono t fun o h z hz => ⟨(h z hz).1, fun _ => (h z hz).2.1⟩
        · intro hnb
          generalize hru : roleAt N l'.sender = ru at hyP
          cases ru
          case origin =>
            have hb : y.bgp = none := by
              cases hb : y.bgp with
              | none => rfl
              | some a => simp [Route.isBgpRoute, hb, hyP.1] at hnb
            refine ⟨hyP.1, ?_⟩
            have hm := (mem_linkSpecs v hl').2.1 hru
            have := vc_keep hkeep hm (by simp [specOf]) y hnet
            simp only [table, xfer, specOf, hf.index v, hru, Pre, Post, Err] at this
            exact triple_mono (this ⟨hb, hyP.1⟩) fun o h z hz =>
              ⟨(h z hz).1, fun _ => (h z hz).2.1⟩
          all_goals
            obtain ⟨_, hg, a, ha, _⟩ := hyP
            simp [Route.isBgpRoute, ha, hg] at hnb
      · refine SendFitsP.mono (sendFits hf hkeep v hl' hk y hy.1 hin) fun z hz => ⟨hz.1, fun h => ?_⟩
        rw [hz.2] at h
        simp only [Option.some.injEq, ReceivedFrom.ip.injEq] at h
        rcases hdist l' hl' with h' | h'
        · exact absurd (h'.trans hlu) hs
        · exact absurd h h'
    · intro l' _ y hy hin
      refine ⟨(Every.ofKeepsP (inv_states hY l'.sender)).1 y hy hin, fun hs hb => ?_⟩
      have hy' : y ∈ (Y u).main := by
        have : N.states Y l'.sender = Y u := by rw [hs]; exact states_fin N Y u
        rw [this] at hy; exact hy
      exact hu.2 y (Array.mem_append_left _ hy') (by simpa [InBlock, block] using hin) hb
    · intro l' _ y hy hin
      refine ⟨(Every.ofKeepsP (inv_states hY l'.sender)).2.2.1 y hy hin, fun hs hb => ?_⟩
      have hy' : y ∈ (Y u).bgpBest := by
        have : N.states Y l'.sender = Y u := by rw [hs]; exact states_fin N Y u
        rw [this] at hy; exact hy
      exact hu.2 y (Array.mem_append_right _ hy') (by simpa [InBlock, block] using hin) hb
  -- The route `u` selected gets through.
  obtain ⟨r, hr, hrn, hrb⟩ := hu.1
  have hrP : P N u r := (Every.ofKeepsP (hY u)).2.2.1 r hr (by simp [InBlock, block, hrn])
  have hrS : r.isBgpRoute = true → Short (roleAt N u) r :=
    hu.2 r (Array.mem_append_right _ hr) hrn
  have hk : N.routers[l.sender]? = some N.routers[l.sender] := by simp [hlt]
  have hkc : N.routers[l.sender].config = configAt s l.sender := hf.cfg ⟨l.sender, hlt⟩
  have hpre : Pre (.through, roleAt N u, roleAt N v) r ∧ Pre (.deliver, roleAt N u, roleAt N v) r := by
    unfold P at hrP
    generalize roleAt N u = ru at hrP hrS
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hrb
    cases ru <;> simp only [Pre] <;> first
      | exact ⟨⟨hrP.1, a, ha, hrP.2 a ha⟩, ⟨hrP.1, a, ha, hrP.2 a ha⟩⟩
      | exact ⟨⟨hrP, hrS (Iface.isBgp (by simp) hrP)⟩, ⟨hrP, hrS (Iface.isBgp (by simp) hrP)⟩⟩
  have hthrough' := vc_through hthrough hsthr (by simp [specOf]) r (by
    intro p hp; simp only [table, Option.some.injEq] at hp; rw [← hp]; exact hrn)
  simp only [table, xfer, specOf, hf.index v, ← hlu] at hthrough'
  have hdeliver' := vc_keep hkeep hsdel (by simp [specOf]) r (hnetU · · r hrn)
  simp only [table, xfer, specOf, hf.index v, ← hlu] at hdeliver'
  have ht1 := hthrough' (by rw [hlu]; exact hpre.1)
  have ht2 := hdeliver' (by rw [hlu]; exact hpre.2)
  simp only [Post, Err] at ht1 ht2
  obtain ⟨o, ho', z, rfl⟩ := of_triple_ok ht1
  have hzQ := of_triple ht2 ho' z rfl
  obtain ⟨e, he, hz⟩ := ok_of_transfer ho'
  -- `u` sends it, and `v` takes it.
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hpu := hf.routers u
  simp only [routerB, Bool.and_eq_true] at hpu
  have hbu := hpu.1.1.2
  cases hpu' : N.routers[u].bgp with
  | none => rw [hpu'] at hbu; cases hbu
  | some pu =>
  have hpu'' : N.routers[l.sender].bgp = some pu := by
    have : N.routers[l.sender] = N.routers[u] := by simp [hlu]
    rw [this]; exact hpu'
  have hsu : N.states Y l.sender = Y u := by rw [hlu]; exact states_fin N Y u
  have hemem : e ∈ xs := exports_mem' hxs hpu'' hadd hadv (by rw [hsu]; exact hr)
    (by rw [hkc]; exact he)
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    rw [hzQ.2.2.1]
    simp [hconn l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hemem z
    (by rw [hf.cfg v]; exact hz) hres
  -- `y` comes from `u` too, so it is shortest.
  have hyn : y.network = dst := by
    have := congrArg Prod.fst hyk; simp only [sourceKey] at this; rw [this]
    exact (Reasoning.importRoute_network hz).1.trans ((Reasoning.exportRoute_network he).1.trans hrn)
  have hyQ := hfit y hy (by simp [InBlock, block, hyn])
  have hyS : Short (roleAt N v) y := hyQ.2 (by
    have := congrArg (·.2.1) hyk; simp only [sourceKey] at this; rw [this]; exact hzQ.2.2.2)
  -- Shortest candidates win.
  have hbest : ∀ b ∈ (N.system.update v Y x).bgpBest, b.network = dst → Short (roleAt N v) b := by
    have : (N.system.update v Y x).bgpBest = _ := congrArg Prod.snd hsel
    rw [this]
    refine selectBgp_dominant_of (C := Iface (roleAt N v)) (fun c hc hcn => (hfit c hc
      (by simp [InBlock, block, hcn])).1) (fun c hc => ?_) ⟨y, hy, hyn, hyS⟩ (dom_vc _ hvo)
    generalize roleAt N v = ρ at hc hvo
    cases ρ
    · exact absurd rfl hvo
    all_goals
      obtain ⟨_, _, a, ha, h⟩ := hc
      simp [ha, BgpAttrs.isTrackableLocal, h.2.2.2.2.1]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hb' : b ∈ (N.system.update v Y x).bgpBest := by
    have : (N.system.update v Y x).bgpBest = _ := congrArg Prod.snd hsel
    rw [this]; exact hb
  have hbn' : b.network = dst := hbn.trans hyn
  refine ⟨⟨b, hb', hbn', ?_⟩, ?_⟩
  · have := hbest b hb' hbn'
    generalize roleAt N v = ρ at this hvo
    cases ρ
    · exact absurd rfl hvo
    all_goals obtain ⟨a, ha, -⟩ := this; simp [ha]
  · -- the main RIB holds, for `dst`, only best paths
    intro m hm hmn _
    rcases Array.mem_append.mp hm with hm | hm
    · obtain ⟨st, hst, heq⟩ := update_step hf v Y x hx
      have hr := hf.routers v
      simp only [routerB, Bool.and_eq_true] at hr
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hol⟩, hil⟩, -⟩, -⟩, hbgp⟩, hbase⟩, -⟩ := hr
      have hbase' : N.routers[v].base.all (outsideB block ·.network) = true := by
        simp only [Array.all_eq_true', Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbase ⊢
        intro i hi
        rcases (hbase i hi).2 with h | h
        · exact h
        · exact absurd (by rw [roleAt_fin]; exact h) hvo
      obtain ⟨others, hoth, hmain⟩ := step_main_blockP hst (blockRouter hf hkeep ho v) hbase'
        (by rw [hf.index v, states_fin]; exact hY v)
        (by intro l hl; simp only [Fin.getElem_fin, Array.isEmpty_iff] at hol hl; simp [hol] at hl)
        (by intro l hl; simp only [Fin.getElem_fin, Array.isEmpty_iff] at hil hl; simp [hil] at hl)
      rw [heq] at hm
      rw [hmain] at hm
      have := mem_mainRib hm
      rcases Array.mem_append.mp this with h | h
      · exact absurd (by simp [InBlock, block, hmn]) (hoth m h)
      · have h := (Array.mem_filter.mp h).1
        rw [hp] at hbgp h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbgp
        simp only [exposed, hbgp.2, Bool.not_false, ↓reduceIte] at h
        exact hbest m (by rw [heq]; exact h) hmn
    · exact hbest m hm hmn

/-- **The CB-graph.** -/
def graph (hf : Facts N s) (hkeep : ∀ l ∈ (table N s notThrough).links, (table N s notThrough).Vc l)
    (hthrough : ∀ l ∈ (table N s throughOnly).links, (table N s throughOnly).Vc l)
    (ho : OriginVc N) : SystemCBGraph N.system (Quiet N) Idx ({} : RouterState) where
  Inv := Inv N
  Q := Q N
  roots := roots N
  edges := edges N
  edge_ne := by
    intro e he
    simp only [edges, List.mem_flatMap, List.mem_filterMap] at he
    obtain ⟨v, _, l, hl, he⟩ := he
    split at he
    · split at he
      · cases he
        intro h
        exact (linkFacts hf v (Array.mem_toList_iff.mp hl)).2.1 (congrArg Fin.val h)
      · cases he
    · cases he
  inv_empty v := keepsBlockP_empty
  inv_update := inv_update hf hkeep ho
  root_update r hr Y x hx hY hown := by
    simp only [roots, List.mem_flatMap, List.mem_append, List.mem_singleton] at hr
    obtain ⟨v, _, hr⟩ := hr
    rcases hr with rfl | hr
    · exact root_conn hf v Y x hx
    · split at hr
      · rename_i hv
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact root_orig hf v (by simpa using hv) Y x hx
        · exact root_sel hf hkeep ho v (by simpa using hv) Y x hx hY (hown iOrig (by simp))
      · cases hr
  edge_update e he Y x hx hY hsrc hown := by
    simp only [edges, List.mem_flatMap, List.mem_filterMap] at he
    obtain ⟨v, _, l, hl, he⟩ := he
    split at he
    · rename_i hs
      split at he
      · rename_i hd
        cases he
        exact edge_sel hf hkeep hthrough ho ⟨l.sender, hs⟩ v l (Array.mem_toList_iff.mp hl) rfl
          (by simpa using hd) Y x hx hY hsrc (hown iConn (by simp))
      · cases he
    · cases he

/-- The edge routers, with the predicate `sel`. -/
def targets (N : Network) : List (Fin N.size × Idx) :=
  ((List.finRange N.size).filter fun i => decide (IsEdge N i)).map (·, iSel)

/-- **Every edge router reaches the destination when up to `k` links fail**, given more than
`k` link-disjoint chains to each. -/
theorem reach (hf : Facts N s)
    (hkeep : ∀ l ∈ (table N s notThrough).links, (table N s notThrough).Vc l)
    (hthrough : ∀ l ∈ (table N s throughOnly).links, (table N s throughOnly).Vc l)
    (ho : OriginVc N) (k : Nat) (cert : Fin N.size × Idx → List Chain)
    (hcert : ∀ f ∈ targets N, chainsOk (roots N) (edges N) k f.1 f.2 (cert f) = true)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2) (hk : F.length ≤ k) :
    N.system.EventuallyStableExcept (bothWays N F) (Quiet N) N.init
      (ReachDespiteFailures.Requirement N) := by
  refine (graph hf hkeep hthrough ho).eventuallyStable_chains (X := N.init)
    (fun v => keepsBlockP_empty) (targets N) k
    cert hcert _ ?_ (bothWays N F) F hk ?_
  · intro Y _ hQ i hi
    have := hQ (i, iSel) (by simp [targets, hi])
    obtain ⟨r, hr, hn, -⟩ := this.1
    exact ⟨r, hr, hn⟩
  · intro x hx
    simp only [bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    have hne : i ≠ j := by
      obtain ⟨l, hl, hs⟩ := hF _ hij
      intro h
      exact (linkFacts hf i hl).2.1 (by rw [hs, h])
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
    · exact ⟨Ne.symm hne, (i, j), hij, by simp [sameLink]⟩

end


/-! ## The structural facts by computation -/

/-- The checks of `Facts` on each router, as a Boolean. -/
def factsB (N : Network) (s : Snapshot) : Bool :=
  (List.finRange N.size).all fun i =>
    N.routers[i].index == i.val && decide (i.val < s.configs.size) &&
    uniqueHost s (s.configs[i.val]!.hostname) &&
    N.routers[i].config.hostname == s.configs[i.val]!.hostname &&
    routerB N N.routers[i] && (roleAt N i != .origin || originB N.routers[i])

theorem facts_of_check {s : Snapshot} (h : factsB (Network.ofSnapshot s) s = true)
    (hstep : (Network.ofSnapshot s).stepCheck = true) : Facts (Network.ofSnapshot s) s := by
  have hi : ∀ i : Fin (Network.ofSnapshot s).size, _ := fun i =>
    List.all_eq_true.mp h i (List.mem_finRange i)
  refine ⟨fun i => ?_, fun i => ?_, hstep, fun i => ?_, fun i hio => ?_⟩
  · have := hi i; simp only [Bool.and_eq_true, beq_iff_eq] at this; exact this.1.1.1.1.1
  · have := hi i
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    obtain ⟨⟨⟨⟨⟨-, hj⟩, hu⟩, hn⟩, -⟩, -⟩ := this
    rw [configAt_eq, getElem!_pos s.configs i.val hj]
    rw [getElem!_pos s.configs i.val hj] at hu hn
    exact config_eq_of_hostname s (config_mem_of_ofSnapshot s i) hj hu hn
  · have := hi i; simp only [Bool.and_eq_true] at this; exact this.1.2
  · have := hi i
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    exact this.2.resolve_left (by simpa using hio)


/-! ## The origin's redistribution -/

/-- The redistribution policies of the origin: `name0`, and no policy for `network`
statements. -/
def originPolB (N : Network) (o : Nat) (name0 : String) : Bool :=
  (List.finRange N.size).all fun v =>
    (roleAt N v != .origin || v.val == o) &&
    (v.val != o || match N.routers[v].bgp with
      | some p => p.redistributionPolicy == some name0 && p.independentNetworkPolicy.isNone
      | none => false)

theorem originVc_of {N : Network} {s : Snapshot} (hf : Facts N s) (o : Nat) (name0 : String)
    (hpol : originPolB N o name0 = true)
    (hkeep : ∀ p mech pol x, (configAt s o).routingPolicies.find? name0 = some pol →
      Iface .origin x → x.network = dst →
      FitsOptP block (fun z => Iface .origin z ∧ z.bgp.isSome = true)
        (Bgp.redistribute (configAt s o) p pol mech x))
    (hmake : ∃ pol, (configAt s o).routingPolicies.find? name0 = some pol ∧
      ∀ p (y : Route), y.network = dst → y.protocol = .connected → y.bgp = none →
        y.generated = false → y.nonRouting = false →
        ∃ z, Bgp.redistribute (configAt s o) p pol .redistribute y = .ok (some z) ∧
          z.network = dst) :
    OriginVc N := by
  have hv : ∀ v : Fin N.size, roleAt N v = .origin → v.val = o ∧ ∃ p, N.routers[v].bgp = some p ∧
      p.redistributionPolicy = some name0 ∧ p.independentNetworkPolicy = none := by
    intro v hv
    have := List.all_eq_true.mp hpol v (List.mem_finRange v)
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    have hvo : v.val = o := this.1.resolve_left (by simpa using hv)
    refine ⟨hvo, ?_⟩
    have h2 := this.2.resolve_left (by simpa using hvo)
    revert h2
    cases hp : N.routers[v].bgp with
    | none => intro h; simp only [Fin.getElem_fin] at hp; simp [hp] at h
    | some p =>
      intro h
      simp only [Fin.getElem_fin] at hp; simp only [hp, Bool.and_eq_true, beq_iff_eq,
        Option.isNone_iff_eq_none] at h
      exact ⟨p, by simpa using hp, h.1, h.2⟩
  constructor
  · intro v hvr p hp name mech hmem pol hfind x hx hn
    obtain ⟨hvo, p', hp', hr, hi⟩ := hv v hvr
    rw [hp] at hp'; cases hp'
    have hc := hf.cfg v
    rw [hc, hvo] at hfind ⊢
    unfold bgpOrigination at hmem
    have hname : name = some name0 := by
      split at hmem
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
        rcases hmem with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact hr
        · rw [hi] at hfind; cases hfind
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
        rw [hmem.1]; exact hr
    subst hname
    exact hkeep p mech pol x hfind hx hn
  · intro v hvr p hp
    obtain ⟨hvo, p', hp', hr, hi⟩ := hv v hvr
    rw [hp] at hp'; cases hp'
    obtain ⟨pol, hfind, hmk⟩ := hmake
    refine ⟨some name0, .redistribute, ?_, pol, ?_, ?_⟩
    · unfold bgpOrigination; split <;> simp [hr]
    · rw [hf.cfg v, hvo]; exact hfind
    · rw [hf.cfg v, hvo]; exact hmk p

end FatTree.PlainProof
