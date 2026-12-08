import experiments.fattree.«reference-c».Proof
import LeanBatfishLib.Smt.Literal
import LeanBatfishLib.Smt.Instances
import LeanBatfishLib.Smt.Vc
import LeanBatfishLib.Smt.Regexes
import LeanBatfishLib.Smt.Staged.ClassesTactic

/-!
# The checks of `Proof.lean` from the verification conditions of the links

`Proof.lean` proves R and RF from `Checks`: facts about the network, and facts about every route
of the routers' interfaces. This file proves `Checks` for any fat tree from three things:

* **The interfaces**, by role (`Role`, `Shape`): the origin holds its connected route to the
  destination and the BGP route it redistributes from it (`Origin`); a router of any other role
  holds BGP routes for the destination whose AS path matches the role's regex and which carry
  the community `DOWN` (65000:1) or not, as the role says (`Learned`).
* **The table of the links** (`fatTable`, a `LinkTable`): every BGP session of every router,
  labelled with the roles of its two routers. On every link, whatever the sender's interface
  sends fits the receiver's interface; on the links between certain roles (`thr`), every route
  of the sender's interface gets through, with the sender's address as next hop. Those links
  are the CB-edges (`edgesOf`). The conditions of all the links are proved at once by
  `link_classes`: one verification condition per class of links for the SMT solver, and one
  check by computation that every link is of a class.
* **Boolean checks** (`tableCheck`), decided by `native_decide`: those of `Proof.lean`, the
  conditions of `step_blockP` that do not mention routes, that the roles tell the origin from
  the other routers, and the bridge from the network to the snapshot: each router's
  configuration is the snapshot's of the same index (by unique hostnames).
-/

namespace FatTree.ReferenceC

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-! ## Interfaces -/

/-- The community `65000:1`, which routes get when they go down a tier. -/
def down : Community := .standard 4259840001

/-- No community that keeps a route from being sent on. -/
def Advertisable (cs : CommunitySet) : Prop :=
  cs.contains Bgp.noAdvertise = false ∧ cs.contains Bgp.noExport = false

/-- The origin's connected route to the destination. -/
def OriginConnected (r : Route) : Prop :=
  r.network = dst ∧ r.bgp = none ∧ r.generated = false ∧ r.admin = 0 ∧ r.nonRouting = false

/-- The BGP route the origin redistributes from its connected route: the empty AS path,
originated here, never sent down. -/
def OriginBgp (r : Route) : Prop :=
  r.network = dst ∧ r.generated = false ∧ ∃ a, r.bgp = some a ∧
    a.asPath.render = "" ∧ a.receivedFrom = .self ∧
    a.communities.contains down = false ∧ Advertisable a.communities

/-- The routes the origin holds for its own subnet. -/
def Origin (r : Route) : Prop := OriginConnected r ∨ OriginBgp r

/-- A BGP route for the destination that is not generated, goes into the main RIB, has an AS
path that `re` finds, and carries `DOWN` exactly when `d`. -/
def Learned (re : Regex) (d : Bool) (r : Route) : Prop :=
  r.network = dst ∧ r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧
    Regex.find re a.asPath.render = true ∧ a.communities.contains down = d ∧
    Advertisable a.communities

/-- The interfaces: `Origin` at the origin `o`, `Learned (re i) (d i)` at every other router. -/
def ifaceP (o : Nat) (re : Nat → Regex) (d : Nat → Bool) (i : Nat) : Route → Prop :=
  if i = o then Origin else Learned (re i) (d i)

section Iface
variable {o : Nat} {re : Nat → Regex} {d : Nat → Bool}

theorem ifaceP_origin : ifaceP o re d o = Origin := by simp [ifaceP]

theorem ifaceP_learned {i : Nat} (h : i ≠ o) : ifaceP o re d i = Learned (re i) (d i) := by
  simp [ifaceP, h]

theorem learned_facts {i : Nat} (h : i ≠ o) {x : Route} (hx : ifaceP o re d i x) :
    x.isBgpRoute = true ∧ x.nonRouting = false ∧ x.network = dst := by
  rw [ifaceP_learned h] at hx
  exact ⟨isBgp_of hx.2.1 hx.2.2.2, hx.2.2.1, hx.1⟩

end Iface

/-! ## Verification conditions of a link -/

/-- Whatever router `u` (configuration `cu`) sends of a route of `Pu` over session `s` (seen
from the receiver, configuration `cv`) is in `Pv`. -/
def VcInv (Pu Pv : Route → Prop) (cu cv : Configuration) (s : Bgp.Session) : Prop :=
  ∀ r, Pu r → ⦃True⦄ transfer cu cv s r ⦃fun o => ∀ z, o = some z → Pv z; fun _ => True⦄

/-- Every route of `Pu` gets through, into `Pv`, with the sender's address as next hop. -/
def VcThrough (Pu Pv : Route → Prop) (cu cv : Configuration) (s : Bgp.Session) : Prop :=
  ∀ r, Pu r → ⦃True⦄ transfer cu cv s r
    ⦃fun o => ∃ z, o = some z ∧ Pv z ∧ z.nextHop = .ip s.remoteIp ∧ z.protocol ≠ .aggregate;
      fun _ => False⦄

/-- What the sender would export of a route of `Pu` directly from its main RIB is in `Pv`.
Cisco routers never export this way, but `SendFitsP` asks it of every route that is not a BGP
route. -/
def VcMain (Pu Pv : Route → Prop) (cu cv : Configuration) (s : Bgp.Session) : Prop :=
  ∀ r, Pu r → ⦃True⦄ transferMain cu cv s r ⦃fun o => ∀ z, o = some z → Pv z; fun _ => True⦄

/-! ## The conditions of a link -/

section LinkOk
variable (P : Nat → Route → Prop) (cfg : Nat → Configuration)

/-- The conditions on link `l` of router `v`: whatever the sender's interface sends fits `v`'s;
if `through`, every route of the sender's interface that is no connected route gets through,
with the sender's address as next hop. -/
structure LinkOk (v : Nat) (l : BgpLink) (through : Bool) : Prop where
  send : ∀ k : Router, k.config = cfg l.sender → ∀ x, P l.sender x →
    SendFitsP block (P v) k l.session.reverse (cfg v) l.session x
  reach : through = true → ∀ b, P l.sender b → b.network = dst →
    (b.nonRouting = true ∨ b.admin ≠ 0) →
    ∃ e, Bgp.exportRoute (cfg l.sender) l.session.reverse b = .ok (some e) ∧
      ∃ z, Bgp.importRoute (cfg v) l.session e = .ok (some z) ∧
        z.nextHop = .ip l.session.remoteIp ∧ z.protocol ≠ .aggregate ∧ z.network = dst

end LinkOk

/-! ## The links from the verification conditions -/

section Links
variable {o : Nat} {re : Nat → Regex} {d : Nat → Bool} {cfg : Nat → Configuration}

/-- A link that need not carry the route. -/
theorem LinkOk.ofInv (u v : Nat) {s : Bgp.Session} {cu cv : Configuration}
    (hu : cu = cfg u) (hv : cv = cfg v)
    (h : VcInv (ifaceP o re d u) (ifaceP o re d v) cu cv s) (hu0 : u ≠ o := by decide) :
    LinkOk (ifaceP o re d) cfg v ⟨u, s⟩ false where
  send k hk x hx := by
    subst hu hv
    exact sendFitsP_of_bgp hk (learned_facts hu0 hx).1 (h x hx)
  reach h := by cases h

/-- A CB-edge from a router other than the origin. -/
theorem LinkOk.ofThrough (u v : Nat) {s : Bgp.Session} {cu cv : Configuration}
    (hu : cu = cfg u) (hv : cv = cfg v)
    (h : VcThrough (ifaceP o re d u) (ifaceP o re d v) cu cv s) (hu0 : u ≠ o := by decide)
    (hv0 : v ≠ o := by decide) :
    LinkOk (ifaceP o re d) cfg v ⟨u, s⟩ true where
  send k hk x hx := by
    subst hu hv
    exact sendFitsP_of_bgp hk (learned_facts hu0 hx).1 (triple_weaken (h x hx) fun _ h => h.1)
  reach _ b hb _ _ := by
    subst hu hv
    obtain ⟨e, he, z, hz, hPz, hnh, hpr⟩ := through_of_triple (h b hb)
    exact ⟨e, he, z, hz, hnh, hpr, (learned_facts hv0 hPz).2.2⟩

/-- A CB-edge from the origin: its BGP route gets through, and what it would export of its
connected route from its main RIB fits. -/
theorem LinkOk.ofOrigin (v : Nat) {s : Bgp.Session} {cu cv : Configuration}
    (hu : cu = cfg o) (hv : cv = cfg v)
    (hb : VcThrough OriginBgp (ifaceP o re d v) cu cv s)
    (hm : VcMain OriginConnected (ifaceP o re d v) cu cv s) (hv0 : v ≠ o := by decide) :
    LinkOk (ifaceP o re d) cfg v ⟨o, s⟩ true where
  send k hk x hx := by
    subst hu hv
    change ifaceP o re d o x at hx
    rw [ifaceP_origin] at hx
    rcases hx with hc | hx
    · exact sendFitsP_of_main hk (triple_bgp_none hc.2.1) (fun _ => ⟨hc.2.2.1, hm x hc⟩)
    · exact sendFitsP_of_bgp hk (isBgp_of hx.2.1 hx.2.2) (triple_weaken (hb x hx) fun _ h => h.1)
  reach _ b hb' _ hrt := by
    subst hu hv
    change ifaceP o re d o b at hb'
    rw [ifaceP_origin] at hb'
    rcases hb' with hc | hb'
    · exfalso
      rcases hrt with h | h
      · rw [hc.2.2.2.2] at h; cases h
      · exact h hc.2.2.2.1
    · obtain ⟨e, he, z, hz, hPz, hnh, hpr⟩ := through_of_triple (hb b hb')
      exact ⟨e, he, z, hz, hnh, hpr, (learned_facts hv0 hPz).2.2⟩

end Links

/-! ## Roles and the table of the links -/

/-- The roles of a fat tree's routers for the destination: the origin `edge0_0`; the
aggregation routers and the other edge routers of its pod; the cores; the aggregation and the
edge routers of the other pods. -/
inductive Role where
  | origin | aggr0 | edge0 | core | aggrOther | edgeOther
  deriving DecidableEq, Repr, Lean.ToExpr

/-- Whether the routes of a role carry `DOWN`: those that went down a tier. -/
def Role.down : Role → Bool
  | .origin | .aggr0 | .core => false
  | .edge0 | .aggrOther | .edgeOther => true

/-- The links every route gets through: from the origin up to its aggregation routers, from
them to the cores and down to the other edge routers of the pod, from the cores down to the
aggregation routers of the other pods, and from those to their edge routers. -/
def thr : Role → Role → Bool
  | .origin, .aggr0 | .aggr0, .core | .aggr0, .edge0 | .core, .aggrOther
  | .aggrOther, .edgeOther => true
  | _, _ => false

/-- What a proof gives for one fat tree: the origin's index, each router's role, and the AS
paths of each role's routes. -/
structure Shape where
  o : Nat
  role : Nat → Role
  re : Role → Regex

/-- The interface of a role. -/
def ifaceR (re : Role → Regex) : Role → Route → Prop
  | .origin => Origin
  | r => Learned (re r) r.down

/-- The interfaces of the routers. -/
def Shape.P (sh : Shape) : Nat → Route → Prop :=
  ifaceP sh.o (fun i => sh.re (sh.role i)) (fun i => (sh.role i).down)

/-- The label of a link: the roles of the sender and the receiver, whether every route gets
through, and whether the condition is about the origin's connected route, exported from its
main RIB. -/
structure Label where
  src : Role
  dst : Role
  through : Bool
  main : Bool
  deriving DecidableEq, Repr, Lean.ToExpr

/-- A route gets through, into `P`, with the sender's address `ip` as next hop. -/
def Through (P : Route → Prop) (ip : Ip) (o : Option Route) : Prop :=
  ∃ z, o = some z ∧ P z ∧ z.nextHop = .ip ip ∧ z.protocol ≠ .aggregate

/-- Whatever gets through is in `P`. -/
def Within (P : Route → Prop) (o : Option Route) : Prop := ∀ z, o = some z → P z

/-- The sessions of router `v`. -/
def linksAt (N : Network) (v : Nat) : List BgpLink :=
  match N.routers[v]? with
  | some r => r.bgpLinks.toList
  | none => []

/-- The links of the network with their labels. A link from the origin comes twice: for its
BGP route, and for its connected route exported from the main RIB. -/
def linksOf (N : Network) (sh : Shape) : List (LinkSpec Label) :=
  (List.range N.size).flatMap fun v =>
    (linksAt N v).flatMap fun l =>
      let ru := sh.role l.sender
      let rv := sh.role v
      { sender := l.sender, receiver := v, session := l.session
        label := ⟨ru, rv, thr ru rv, false⟩ } ::
      (if ru = .origin then
        [{ sender := l.sender, receiver := v, session := l.session, main := true
           label := ⟨ru, rv, false, true⟩ }]
      else [])

/-- The table of the links of a fat tree: the route is one of the sender's interface (of the
origin, its BGP route or its connected route), and what the receiver gets is in its interface,
after getting through where the label says so. -/
def fatTable (N : Network) (s : Snapshot) (sh : Shape) : LinkTable Label where
  net := some dst
  cfg := fun u => configAt s u
  links := linksOf N sh
  Pre := fun l =>
    if l.main then OriginConnected
    else match l.src with
      | .origin => OriginBgp
      | r => Learned (sh.re r) r.down
  Post := fun l ip =>
    if l.through then Through (ifaceR sh.re l.dst) ip else Within (ifaceR sh.re l.dst)
  Err := fun l _ => if l.through then False else True

/-- The CB-edges: the links every route gets through, as (sender, receiver). -/
def edgesOf (N : Network) (sh : Shape) : List (Nat × Nat) :=
  (List.range N.size).flatMap fun v =>
    (linksAt N v).filterMap fun l =>
      if thr (sh.role l.sender) (sh.role v) then some (l.sender, v) else none

theorem linksAt_of {N : Network} {v : Nat} (hv : v < N.size) :
    linksAt N v = N.routers[v].bgpLinks.toList := by
  simp [linksAt, Array.getElem?_eq_getElem hv]

theorem mem_linksOf {N : Network} {sh : Shape} {v : Nat} (hv : v < N.size) {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) :
    ({ sender := l.sender, receiver := v, session := l.session
       label := ⟨sh.role l.sender, sh.role v, thr (sh.role l.sender) (sh.role v), false⟩ } :
      LinkSpec Label) ∈ linksOf N sh := by
  refine List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, List.mem_flatMap.mpr ⟨l, ?_, ?_⟩⟩
  · rw [linksAt_of hv]; exact Array.mem_toList_iff.mpr hl
  · exact List.mem_cons_self

theorem mem_linksOf_main {N : Network} {sh : Shape} {v : Nat} (hv : v < N.size) {l : BgpLink}
    (hl : l ∈ N.routers[v].bgpLinks) (ho : sh.role l.sender = .origin) :
    ({ sender := l.sender, receiver := v, session := l.session, main := true
       label := ⟨sh.role l.sender, sh.role v, false, true⟩ } : LinkSpec Label) ∈ linksOf N sh := by
  refine List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, List.mem_flatMap.mpr ⟨l, ?_, ?_⟩⟩
  · rw [linksAt_of hv]; exact Array.mem_toList_iff.mpr hl
  · simp [ho]

theorem mem_edgesOf {N : Network} {sh : Shape} {u v : Nat} (h : (u, v) ∈ edgesOf N sh) :
    ∃ hv : v < N.size, ∃ l ∈ N.routers[v].bgpLinks, l.sender = u ∧
      thr (sh.role u) (sh.role v) = true := by
  obtain ⟨w, hw, h⟩ := List.mem_flatMap.mp h
  have hw := List.mem_range.mp hw
  obtain ⟨l, hl, h⟩ := List.mem_filterMap.mp h
  rw [linksAt_of hw] at hl
  split at h
  · rename_i ht
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hw, l, Array.mem_toList_iff.mp hl, rfl, ht⟩
  · cases h

/-! ## The verification conditions of a link from the table's -/

section FromTable
variable {N : Network} {s : Snapshot} {sh : Shape}

theorem net_of_some {r : Route} (h : r.network = dst) :
    ∀ p, (fatTable N s sh).net = some p → r.network = p := by
  intro p hp
  cases hp
  exact h

/-- A link that need not carry the route, from a router other than the origin. -/
theorem vcInv_of_table {u v : Nat} {ses : Bgp.Session} {ru rv : Role} (hru : ru ≠ .origin)
    (h : (fatTable N s sh).Vc { sender := u, receiver := v, session := ses
                                label := ⟨ru, rv, false, false⟩ }) :
    VcInv (Learned (sh.re ru) ru.down) (ifaceR sh.re rv) s.configs[u]! s.configs[v]! ses := by
  intro r hr
  have := h r (net_of_some hr.1) (by cases ru <;> first | exact absurd rfl hru | exact hr)
  exact this

/-- A CB-edge from a router other than the origin. -/
theorem vcThrough_of_table {u v : Nat} {ses : Bgp.Session} {ru rv : Role} (hru : ru ≠ .origin)
    (h : (fatTable N s sh).Vc { sender := u, receiver := v, session := ses
                                label := ⟨ru, rv, true, false⟩ }) :
    VcThrough (Learned (sh.re ru) ru.down) (ifaceR sh.re rv) s.configs[u]! s.configs[v]! ses := by
  intro r hr
  have := h r (net_of_some hr.1) (by cases ru <;> first | exact absurd rfl hru | exact hr)
  exact this

/-- A CB-edge from the origin: its BGP route. -/
theorem vcThrough_of_table_origin {u v : Nat} {ses : Bgp.Session} {rv : Role}
    (h : (fatTable N s sh).Vc { sender := u, receiver := v, session := ses
                                label := ⟨.origin, rv, true, false⟩ }) :
    VcThrough OriginBgp (ifaceR sh.re rv) s.configs[u]! s.configs[v]! ses := by
  intro r hr
  exact h r (net_of_some hr.1) hr

/-- A link from the origin: its connected route, from the main RIB. -/
theorem vcMain_of_table_origin {u v : Nat} {ses : Bgp.Session} {rv : Role}
    (h : (fatTable N s sh).Vc { sender := u, receiver := v, session := ses, main := true
                                label := ⟨.origin, rv, false, true⟩ }) :
    VcMain OriginConnected (ifaceR sh.re rv) s.configs[u]! s.configs[v]! ses := by
  intro r hr
  exact h r (net_of_some hr.1) hr

end FromTable

/-! ## The Boolean checks -/

/-- The base routes of the origin in the block are its connected route. -/
def originBaseOk (r : Router) : Bool :=
  r.base.all fun y => outsideB block y.network ||
    (y.bgp.isNone && !y.generated && y.admin == 0 && !y.nonRouting)

/-- The checks on router `v`: those of `step_blockP` that do not mention routes; `destOk`
everywhere but at the origin, whose base routes are checked instead; the roles tell the origin
from the other routers, here and at the senders of its links; no CB-edge into the origin, and
every link from the origin is one; and its configuration is the snapshot's `v`-th, which has a
unique hostname. -/
def routerCheck (s : Snapshot) (sh : Shape) (v : Nat) (r : Router) : Bool :=
  blockOk r && (if v = sh.o then originBaseOk r else destOk r) &&
  (decide (sh.role v = .origin) == decide (v = sh.o)) &&
  (r.bgpLinks.all fun l =>
    (decide (sh.role l.sender = .origin) == decide (l.sender = sh.o)) &&
    (v != sh.o || !thr (sh.role l.sender) (sh.role v)) &&
    (l.sender != sh.o || thr (sh.role l.sender) (sh.role v))) &&
  (match s.configs[v]? with
    | some c => uniqueHost s c.hostname && r.config.hostname == c.hostname
    | none => false)

/-- All the checks that do not mention routes, but the certificates. -/
def tableCheck (N : Network) (s : Snapshot) (sh : Shape) : Bool :=
  netOk N && originCheck N && (origin? N).map (·.val) == some sh.o &&
  (List.range N.size).all fun v => match N.routers[v]? with
    | some r => routerCheck s sh v r
    | none => true

/-! ## `Checks` from the table -/

section Checks
variable {N : Network} {s : Snapshot} {sh : Shape}

theorem tableCheck_net (h : tableCheck N s sh = true) :
    netOk N = true ∧ originCheck N = true ∧ (origin? N).map (·.val) = some sh.o := by
  simp only [tableCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem tableCheck_router (h : tableCheck N s sh = true) {v : Nat} (hv : v < N.size) :
    routerCheck s sh v N.routers[v] = true := by
  simp only [tableCheck, Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.2 v (List.mem_range.mpr hv)
  rwa [Array.getElem?_eq_getElem hv] at this

theorem routerCheck_facts {v : Nat} {r : Router} (h : routerCheck s sh v r = true) :
    blockOk r = true ∧ (v = sh.o → originBaseOk r = true) ∧ (v ≠ sh.o → destOk r = true) ∧
      (sh.role v = .origin ↔ v = sh.o) ∧
      (∀ l ∈ r.bgpLinks, (sh.role l.sender = .origin ↔ l.sender = sh.o) ∧
        (v = sh.o → thr (sh.role l.sender) (sh.role v) = false) ∧
        (l.sender = sh.o → thr (sh.role l.sender) (sh.role v) = true)) ∧
      (∃ hv : v < s.configs.size,
        uniqueHost s s.configs[v].hostname = true ∧ r.config.hostname = s.configs[v].hostname) := by
  simp only [routerCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hb, hif⟩, hrole⟩, hlinks⟩, hc⟩ := h
  have hc' : ∃ hv : v < s.configs.size,
      uniqueHost s s.configs[v].hostname = true ∧ r.config.hostname = s.configs[v].hostname := by
    split at hc
    · rename_i c hcv
      obtain ⟨hv, rfl⟩ := Array.getElem?_eq_some_iff.mp hcv
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hv, hc⟩
    · cases hc
  refine ⟨hb, fun hvo => ?_, fun hvo => ?_, by simpa using hrole, fun l hl => ?_, hc'⟩
  · simpa only [hvo, ↓reduceIte] using hif
  · simpa only [hvo, ↓reduceIte] using hif
  · have := Array.all_eq_true'.mp hlinks l hl
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
      Bool.not_eq_true'] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    refine ⟨by simpa using h1, fun hvo => ?_, fun hlo => ?_⟩
    · rcases h2 with h2 | h2
      · exact absurd hvo h2
      · exact h2
    · rcases h3 with h3 | h3
      · exact absurd hlo h3
      · exact h3

/-- The configuration of each router is the snapshot's of the same index. -/
theorem config_eq_of_check (hmem : ∀ i : Fin N.size, N.routers[i].config ∈ s.configs)
    (h : tableCheck N s sh = true) {u : Nat} (hu : u < N.size) :
    N.routers[u].config = s.configs[u]! := by
  obtain ⟨_, _, _, _, _, ⟨hj, huniq, hname⟩⟩ := routerCheck_facts (tableCheck_router h hu)
  rw [getElem!_pos s.configs u hj]
  exact config_eq_of_hostname s (hmem ⟨u, hu⟩) hj huniq hname

theorem cfg_of_get (hmem : ∀ i : Fin N.size, N.routers[i].config ∈ s.configs)
    (h : tableCheck N s sh = true) {u : Nat} {k : Router} (hk : N.routers[u]? = some k) :
    k.config = s.configs[u]! := by
  obtain ⟨hu, rfl⟩ := Array.getElem?_eq_some_iff.mp hk
  exact config_eq_of_check hmem h hu

/-- The interface of a router by its role, when the roles tell the origin from the others. -/
theorem P_eq_ifaceR {i : Nat} (hrole : sh.role i = .origin ↔ i = sh.o) :
    sh.P i = ifaceR sh.re (sh.role i) := by
  by_cases hio : i = sh.o
  · have := hrole.mpr hio
    subst hio
    simp only [Shape.P, ifaceP_origin, this, ifaceR]
  · have hne : sh.role i ≠ .origin := fun h => hio (hrole.mp h)
    simp only [Shape.P, ifaceP_learned hio]
    cases hr : sh.role i <;> first | exact absurd hr hne | rfl

/-- The conditions on a link of router `v`, from the table's verification conditions. -/
theorem linkOk_of_links (h : tableCheck N s sh = true)
    (hlinks : ∀ l ∈ (fatTable N s sh).links, (fatTable N s sh).Vc l)
    {v : Nat} (hv : v < N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) :
    LinkOk sh.P (fun u => s.configs[u]!) v l (thr (sh.role l.sender) (sh.role v)) := by
  obtain ⟨_, _, _, hrv, hlk, _⟩ := routerCheck_facts (tableCheck_router h hv)
  obtain ⟨hru, hno, hfrom⟩ := hlk l hl
  have hspec := hlinks _ (mem_linksOf (sh := sh) hv hl)
  obtain ⟨u, ses⟩ := l
  simp only at hru hno hfrom hspec ⊢
  by_cases huo : u = sh.o
  · -- from the origin
    have hthr := hfrom huo
    have hvo : v ≠ sh.o := fun hvo => by rw [hno hvo] at hthr; cases hthr
    have hro := hru.mpr huo
    have hmain := hlinks _ (mem_linksOf_main (sh := sh) hv hl hro)
    simp only at hmain
    rw [hthr, hro] at hspec
    rw [hro] at hmain
    rw [hthr]
    subst huo
    have := LinkOk.ofOrigin (o := sh.o) (re := fun i => sh.re (sh.role i))
      (d := fun i => (sh.role i).down) (cfg := fun u => s.configs[u]!) v (s := ses) rfl rfl
      (by
        have h1 := vcThrough_of_table_origin hspec
        rwa [← P_eq_ifaceR hrv] at h1)
      (by
        have h1 := vcMain_of_table_origin hmain
        rwa [← P_eq_ifaceR hrv] at h1) hvo
    exact this
  · have hrne : sh.role u ≠ .origin := fun hr => huo (hru.mp hr)
    cases hthr : thr (sh.role u) (sh.role v) with
    | true =>
      have hvo : v ≠ sh.o := fun hvo => by rw [hno hvo] at hthr; cases hthr
      rw [hthr] at hspec
      have h1 := vcThrough_of_table hrne hspec
      rw [← P_eq_ifaceR hrv] at h1
      have hPu : sh.P u = Learned (sh.re (sh.role u)) (sh.role u).down := by
        simp only [Shape.P, ifaceP_learned huo]
      rw [← hPu] at h1
      exact LinkOk.ofThrough (o := sh.o) (re := fun i => sh.re (sh.role i))
        (d := fun i => (sh.role i).down) (cfg := fun u => s.configs[u]!) u v rfl rfl h1 huo hvo
    | false =>
      rw [hthr] at hspec
      have h1 := vcInv_of_table hrne hspec
      rw [← P_eq_ifaceR hrv] at h1
      have hPu : sh.P u = Learned (sh.re (sh.role u)) (sh.role u).down := by
        simp only [Shape.P, ifaceP_learned huo]
      rw [← hPu] at h1
      exact LinkOk.ofInv (o := sh.o) (re := fun i => sh.re (sh.role i))
        (d := fun i => (sh.role i).down) (cfg := fun u => s.configs[u]!) u v rfl rfl h1 huo

/-- What `netOk` says of a router's BGP process. -/
theorem bgp_some_of (hnet : netOk N = true) (u : Fin N.size) : ∃ p, N.routers[u].bgp = some p := by
  have := (router_of_netOk hnet u).2.2.2.1
  simp only [adminOk, Bool.and_eq_true] at this
  obtain ⟨⟨⟨⟨_, _⟩, hb⟩, _⟩, _⟩ := this
  revert hb
  cases N.routers[u].bgp with
  | none => intro hb; cases hb
  | some p => exact fun _ => ⟨p, rfl⟩

/-- A redistribution that gives routes of `OriginBgp` gives routes of `Origin`. -/
theorem fitsOptP_origin {e : EvalM (Option Route)} (h : FitsOptP block OriginBgp e) :
    FitsOptP block Origin e :=
  fun y hy hin => Or.inr (h y hy hin)

/-- **`Checks` from the table**: the Boolean checks, the verification conditions of the links,
and the redistribution at the origin, stated on its configuration and BGP process written out as
terms (`cfgO`, `procO`), so that a proof for one network never has to reduce the network. -/
theorem checks_of_links (hmem : ∀ i : Fin N.size, N.routers[i].config ∈ s.configs)
    (h : tableCheck N s sh = true)
    (hlinks : ∀ l ∈ (fatTable N s sh).links, (fatTable N s sh).Vc l)
    {cfgO : Configuration} {procO : BgpProcess} (hcfgO : cfgO = s.configs[sh.o]!)
    (hprocO : N.routers[sh.o]!.bgp = some procO)
    (hredist : ∀ name mech, (name, mech) ∈ bgpOrigination cfgO procO →
      ∀ pol, name.bind cfgO.routingPolicies.find? = some pol →
      ∀ x, OriginConnected x → FitsOptP block OriginBgp (Bgp.redistribute cfgO procO pol mech x)) :
    Checks N sh.P (edgesOf N sh) := by
  obtain ⟨hnet, hocheck, hoidx⟩ := tableCheck_net h
  refine ⟨hnet, ?_, ?_, ?_⟩
  · -- the origin
    intro o' ho'
    rw [ho'] at hoidx
    simp only [Option.map_some, Option.some.injEq] at hoidx
    simp only [originCheck, ho'] at hocheck
    refine ⟨hocheck, fun b hb _ => ?_⟩
    rw [hoidx] at hb
    change ifaceP sh.o _ _ sh.o b at hb
    rw [ifaceP_origin] at hb
    rcases hb with ⟨-, hb, -, ha, hn⟩ | ⟨-, -, a, ha, -, hr, -⟩
    · exact Or.inr ⟨hn, ha⟩
    · left; simp [ha, hr]
  · -- the conditions of `step_blockP` at each router
    intro ⟨i, hi⟩
    obtain ⟨hidx, _, _, _, _⟩ := router_of_netOk hnet ⟨i, hi⟩
    obtain ⟨hblock, horig, hdest, _, _, _⟩ := routerCheck_facts (tableCheck_router h hi)
    have hcfg : N.routers[(⟨i, hi⟩ : Fin N.size)].config = s.configs[i]! :=
      config_eq_of_check hmem h hi
    simp only at hidx
    refine blockRouterP_of hidx hblock ?_ ?_ ?_
    · -- base routes
      by_cases hio : i = sh.o
      · subst hio
        intro y hy hin
        have := Array.all_eq_true'.mp (horig rfl) y hy
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
          Option.isNone_iff_eq_none] at this
        have hn : y.network = dst := by simpa [InBlock, block] using hin
        change ifaceP sh.o _ _ sh.o y
        rw [ifaceP_origin]
        rcases this with hout | ⟨⟨⟨hb, hg⟩, ha⟩, hnr⟩
        · exact absurd hin (outside_of_outsideB hout)
        · exact Or.inl ⟨hn, hb, hg, ha, hnr⟩
      · exact base_outside (destFacts (hdest hio)).1
    · -- redistribution
      by_cases hio : i = sh.o
      · subst hio
        intro p hp name mech hm pol hpol x hx hin
        rw [hcfg] at hm hpol ⊢
        change ifaceP sh.o _ _ sh.o x at hx
        change FitsOptP block (ifaceP sh.o _ _ sh.o) _
        rw [ifaceP_origin] at hx ⊢
        rcases hx with hc | hb
        · have hpo : some p = some procO := by
            rw [← hp, ← hprocO]
            exact congrArg Router.bgp (getElem!_pos N.routers sh.o hi).symm
          cases hpo
          rw [← hcfgO] at hm hpol ⊢
          exact fitsOptP_origin (hredist name mech hm pol hpol x hc)
        · intro y hy
          rw [redistribute_bgp (isBgp_of hb.2.1 hb.2.2)] at hy
          cases hy
      · exact orig_of_bgp fun x hx => (learned_facts hio hx).1
    · -- what the neighbors send
      intro l hl k hk x hx _
      have hok := linkOk_of_links h hlinks hi hl
      rw [hcfg]
      exact hok.send k (cfg_of_get hmem h hk) x hx
  · -- the CB-edges
    intro ⟨u, j⟩ huv hu hv
    simp only at hu hv ⊢
    obtain ⟨_, l, hl, hsnd, hthr⟩ := mem_edgesOf huv
    subst hsnd
    obtain ⟨_, _, hdest, _, hlk, _⟩ := routerCheck_facts (tableCheck_router h hv)
    have hjo : j ≠ sh.o := fun hjo => by
      rw [(hlk l hl).2.1 hjo] at hthr; cases hthr
    have hok := linkOk_of_links h hlinks hv hl
    rw [hthr] at hok
    have hself := (router_of_netOk hnet ⟨j, hv⟩).2.2.2.2 l hl
    have hblk := (routerCheck_facts (tableCheck_router h hv)).1
    simp only [blockOk, Bool.and_eq_true] at hblk
    have hap := Array.all_eq_true'.mp hblk.2 l hl
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hap
    refine ⟨fun heq => hself (Fin.val_eq_of_eq heq), hdest hjo,
      fun b hb _ => (learned_facts hjo hb).2.1, l, hl, rfl, bgp_some_of hnet ⟨_, hu⟩,
      hap.1, ?_⟩
    intro b hb hbn hrt
    have hcu := config_eq_of_check hmem h hu
    have hcv := config_eq_of_check hmem h hv
    simp only [Fin.getElem_fin]
    rw [hcu, hcv]
    exact hok.reach rfl b hb hbn hrt

end Checks

/-- What `link_classes` unfolds in the conditions of a fat tree's table, besides the table and
the proof's own definitions: the interfaces and the conditions of the links. -/
macro "fat_links " name:ident " : " tbl:ident " unfolding " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" :
    command =>
  `(link_classes $name : $tbl unfolding [$ls,*, FatTree.ReferenceC.fatTable,
    FatTree.ReferenceC.ifaceR, FatTree.ReferenceC.Through, FatTree.ReferenceC.Within,
    FatTree.ReferenceC.Origin, FatTree.ReferenceC.OriginBgp, FatTree.ReferenceC.OriginConnected,
    FatTree.ReferenceC.Learned, FatTree.ReferenceC.Advertisable, FatTree.ReferenceC.down,
    FatTree.ReferenceC.Role.down])

/-! ## The tactic for the verification conditions -/

/-- Prove a triple about a route `r` that satisfies an interface: take the route and its BGP
attributes apart, unfold the interfaces `defs` in the hypothesis and the postcondition, keep
the attributes the interface fixes as equations substituted away, and run `route_vc` with the
functions `unfolds` (by default `transfer`). -/
syntax "iface_vc" " [" Lean.Parser.Tactic.simpLemma,* "]"
  (" unfolding" " [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| iface_vc [$ds,*]) =>
    `(tactic| iface_vc [$ds,*] unfolding [LeanBatfish.Smt.transfer])
  | `(tactic| iface_vc [$ds,*] unfolding [$us,*]) => `(tactic| (
      intro r h
      obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := r
      rcases bgp with _ | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
      all_goals simp only [$ds,*, FatTree.ReferenceC.Learned, FatTree.ReferenceC.Advertisable,
        FatTree.ReferenceC.down, Option.some.injEq, exists_eq_left', reduceCtorEq, false_and,
        and_false, exists_false, eq_self_iff_true, true_and, and_true] at h ⊢
      all_goals split_ands_at_hyps
      all_goals subst_vars
      all_goals route_vc [$us,*]))

end FatTree.ReferenceC
