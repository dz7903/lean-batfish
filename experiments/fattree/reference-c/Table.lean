import experiments.fattree.«reference-c».Proof
import LeanBatfishLib.Smt.Literal
import LeanBatfishLib.Smt.Instances
import LeanBatfishLib.Smt.Vc
import LeanBatfishLib.Smt.Regexes
import LeanBatfishLib.Smt.Staged.ClassesTactic

/-!
# The checks of `Proof.lean` from the verification conditions of the links

`Proof.lean` proves the properties from `Checks`: facts about the network, and facts about
every route of the routers' interfaces. This file proves `Checks` for any fat tree, under any
policy, from what a proof gives for its network (`Shape`):

* **The roles** of the routers for the destination (`Role`): the origin `edge0_0`, the
  aggregation routers and the other edge routers of its pod, the cores, the aggregation and
  the edge routers of the other pods.
* **The interfaces**, by role (`Shape.I`): the origin holds its connected route to the
  destination and the BGP route it redistributes from it (`Origin`); a router of any other role
  holds learned BGP routes for the destination (`Learned`) whose attributes the proof
  describes. `Tagged` and `Ranked` are the two descriptions the reference proofs use.
* **The good routes**, by role (`Shape.G`): the routes a router ends up selecting.
* **The CB-edges**: the links between certain roles (`thr`), the same under every policy.

and from three kinds of facts:

* **The table of the links** (`fatTable`, a `LinkTable`): every BGP session of every router,
  labelled with the roles of its two routers. On every link, whatever the sender's interface
  sends fits the receiver's interface and is marked as received from the sender's address; on
  a CB-edge, every good route of the sender gets through to a good route of the receiver, with
  the sender's address as next hop. The conditions of all the links are proved at once by
  `link_classes`: one verification condition per class of links for the SMT solver, and one
  check by computation that every link is of a class.
* **Selection**: at each role, a good route beats every other route of the interface
  (`Dominates`), also for the solver.
* **Boolean checks** (`tableCheck`), decided by `native_decide`: those of `Proof.lean`, the
  conditions of `step_blockP` that do not mention routes, that the roles tell the origin from
  the other routers, that every session with a peer outside the network rejects the
  destination (`rejectsNet`), and the bridge from the network to the snapshot: each router's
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
    a.asPath.render = "" ∧ a.asPath.length = 0 ∧ a.receivedFrom = .self ∧
    a.communities.contains down = false ∧ Advertisable a.communities

/-- The routes the origin holds for its own subnet. -/
def Origin (r : Route) : Prop := OriginConnected r ∨ OriginBgp r

/-- A learned BGP route for the destination that goes into the main RIB, with attributes
`I`. -/
def Learned (I : BgpAttrs → Route → Prop) (r : Route) : Prop :=
  r.network = dst ∧ r.generated = false ∧ r.nonRouting = false ∧ ∃ a, r.bgp = some a ∧
    a.originMechanism = .learned ∧ I a r

/-- A route whose attributes are `G`. -/
def Good (G : BgpAttrs → Route → Prop) (r : Route) : Prop := ∃ a, r.bgp = some a ∧ G a r

/-- The route was received from the neighbor at `ip`, as a link's condition states it. -/
def ReceivedFrom (ip : Ip) (r : Route) : Prop := ∃ a, r.bgp = some a ∧ a.receivedFrom = .ip ip

theorem from_of_receivedFrom {ip : Ip} {r : Route} (h : ReceivedFrom ip r) : From ip r := by
  obtain ⟨a, ha, hr⟩ := h
  simp [From, ha, hr]

/-! ### The descriptions of attributes the reference proofs use -/

/-- Attributes under a policy that tags routes: an AS path that `re` finds, the community
`DOWN` exactly when `d`, and nothing that keeps the route from being sent on. -/
def Tagged (re : Regex) (d : Bool) (a : BgpAttrs) (_ : Route) : Prop :=
  Regex.find re a.asPath.render = true ∧ a.communities.contains down = d ∧
    Advertisable a.communities

/-- The AS path has the AS `o`. A predicate of its own, which a link's condition keeps folded:
`hasAs_prepend` carries it over a link, and `containsAs_of_hasAs` answers the loop check of the
router of that AS. -/
def HasAs (o : Nat) (p : AsPath) : Prop := Bgp.AsPath.containsAs p o = true

theorem hasAs_prepend (o a : Nat) (p : AsPath) :
    HasAs o (#[AsSet.single a] ++ p) = (a = o ∨ HasAs o p) := by
  simp [HasAs, LeanBatfish.AsPath.containsAs_prepend]

theorem containsAs_of_hasAs {o : Nat} {p : AsPath} (h : HasAs o p) :
    Bgp.AsPath.containsAs p o = true := h

/-- Attributes under a policy that leaves selection to BGP: what selection compares before the
AS path is the same for every route (the protocol, the weight, the local preference); the AS
path has the AS `origin`, so the router of that AS refuses the route; and it has `n` ASes and
is one `re` finds, or has more than `n`. -/
def Ranked (origin : Nat) (re : Regex) (n : Nat) (a : BgpAttrs) (r : Route) : Prop :=
  r.protocol = .bgp ∧ a.weight = 0 ∧ a.localPreference = 100 ∧ Advertisable a.communities ∧
    HasAs origin a.asPath ∧
    ((a.asPath.length = n ∧ Regex.find re a.asPath.render = true) ∨ n < a.asPath.length)

/-- An AS path of `n` ASes. -/
def Shortest (n : Nat) (a : BgpAttrs) (_ : Route) : Prop := a.asPath.length = n

/-- Any attributes. -/
def Any (_ : BgpAttrs) (_ : Route) : Prop := True

/-! ## Roles -/

/-- The roles of a fat tree's routers for the destination: the origin `edge0_0`; the
aggregation routers and the other edge routers of its pod; the cores; the aggregation and the
edge routers of the other pods. -/
inductive Role where
  | origin | aggr0 | edge0 | core | aggrOther | edgeOther
  deriving DecidableEq, Repr, Lean.ToExpr

/-- The CB-edges, by the roles of their routers: from the origin up to its aggregation
routers, from them to the cores and down to the other edge routers of the pod, from the cores
down to the aggregation routers of the other pods, and from those to their edge routers. -/
def thr : Role → Role → Bool
  | .origin, .aggr0 | .aggr0, .core | .aggr0, .edge0 | .core, .aggrOther
  | .aggrOther, .edgeOther => true
  | _, _ => false

/-- What a proof gives for one fat tree: the origin's index, each router's role, and for each
role the attributes of the routes of its interface (`I`) and of its good routes (`G`). -/
structure Shape where
  o : Nat
  role : Nat → Role
  I : Role → BgpAttrs → Route → Prop
  G : Role → BgpAttrs → Route → Prop

/-- The interface of a role. -/
def ifaceR (sh : Shape) : Role → Route → Prop
  | .origin => Origin
  | r => Learned (sh.I r)

/-- The good routes of a role. All the origin's routes are good. -/
def goodR (sh : Shape) : Role → Route → Prop
  | .origin => fun _ => True
  | r => Good (sh.G r)

/-- The interfaces of the routers. -/
def Shape.P (sh : Shape) (i : Nat) : Route → Prop := ifaceR sh (sh.role i)

/-- The good routes of the routers. -/
def Shape.Gd (sh : Shape) (i : Nat) : Route → Prop := goodR sh (sh.role i)

section Iface
variable {sh : Shape}

theorem ifaceR_learned {r : Role} (h : r ≠ .origin) : ifaceR sh r = Learned (sh.I r) := by
  cases r <;> first | exact absurd rfl h | rfl

theorem goodR_learned {r : Role} (h : r ≠ .origin) : goodR sh r = Good (sh.G r) := by
  cases r <;> first | exact absurd rfl h | rfl

theorem ifaceR_network {r : Role} {x : Route} (h : ifaceR sh r x) : x.network = dst := by
  cases r
  case origin => rcases h with h | h <;> exact h.1
  all_goals exact h.1

/-- What the interface of a role other than the origin says of every route. -/
theorem learned_facts {r : Role} (h : r ≠ .origin) {x : Route} (hx : ifaceR sh r x) :
    x.isBgpRoute = true ∧ x.nonRouting = false ∧ x.network = dst ∧
      (x.bgp.getD {}).isTrackableLocal = false := by
  rw [ifaceR_learned h] at hx
  obtain ⟨hn, hg, hnr, a, ha, hm, _⟩ := hx
  exact ⟨isBgp_of (Q := fun _ => True) hg ⟨a, ha, trivial⟩, hnr, hn,
    by simp [ha, BgpAttrs.isTrackableLocal, hm]⟩

end Iface

/-! ## The table of the links -/

/-- The label of a link: the roles of the sender and the receiver, and what is asked.
`through`: every good route of the sender gets through to a good route. `main`: the condition
is about the origin's connected route, exported from its main RIB. Neither: whatever the
sender's interface sends fits the receiver's. -/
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

/-- The links of the network with their labels: each link for what the sender's interface
sends; a CB-edge also for the good routes; a link from the origin also for its connected
route, exported from the main RIB. -/
def linksOf (N : Network) (sh : Shape) : List (LinkSpec Label) :=
  (List.range N.size).flatMap fun v =>
    (linksAt N v).flatMap fun l =>
      let ru := sh.role l.sender
      let rv := sh.role v
      { sender := l.sender, receiver := v, session := l.session
        label := ⟨ru, rv, false, false⟩ } ::
      (if thr ru rv then
        [{ sender := l.sender, receiver := v, session := l.session
           label := ⟨ru, rv, true, false⟩ }]
      else []) ++
      (if ru = .origin then
        [{ sender := l.sender, receiver := v, session := l.session, main := true
           label := ⟨ru, rv, false, true⟩ }]
      else [])

/-- The BGP routes of a role's interface: of the origin, its own BGP route. -/
def bgpR (sh : Shape) : Role → Route → Prop
  | .origin => OriginBgp
  | r => Learned (sh.I r)

theorem bgpR_network {sh : Shape} {r : Role} {x : Route} (h : bgpR sh r x) : x.network = dst := by
  cases r <;> exact h.1

/-- The table of the links of a fat tree. -/
def fatTable (N : Network) (s : Snapshot) (sh : Shape) : LinkTable Label where
  net := some dst
  cfg := fun u => configAt s u
  links := linksOf N sh
  Pre := fun l =>
    if l.main then OriginConnected
    else if l.through then fun r => bgpR sh l.src r ∧ goodR sh l.src r
    else bgpR sh l.src
  Post := fun l ip =>
    if l.main then Within fun z => ifaceR sh l.dst z ∧ ReceivedFrom ip z ∧ goodR sh l.dst z
    else if l.through then Through (fun z => ifaceR sh l.dst z ∧ goodR sh l.dst z) ip
    else Within fun z => ifaceR sh l.dst z ∧ ReceivedFrom ip z
  Err := fun l _ => if l.through then False else True

theorem net_of_some {N : Network} {s : Snapshot} {sh : Shape} {r : Route} (h : r.network = dst) :
    ∀ p, (fatTable N s sh).net = some p → r.network = p := by
  intro p hp
  cases hp
  exact h

/-- The CB-edges: the links between the roles of `thr`, as (sender, receiver). -/
def edgesOf (N : Network) (sh : Shape) : List (Nat × Nat) :=
  (List.range N.size).flatMap fun v =>
    (linksAt N v).filterMap fun l =>
      if thr (sh.role l.sender) (sh.role v) then some (l.sender, v) else none

theorem linksAt_of {N : Network} {v : Nat} (hv : v < N.size) :
    linksAt N v = N.routers[v].bgpLinks.toList := by
  simp [linksAt, Array.getElem?_eq_getElem hv]

section Members
variable {N : Network} {sh : Shape} {v : Nat} (hv : v < N.size) {l : BgpLink}
  (hl : l ∈ N.routers[v].bgpLinks)
include hv hl

theorem mem_linksOf :
    ({ sender := l.sender, receiver := v, session := l.session
       label := ⟨sh.role l.sender, sh.role v, false, false⟩ } : LinkSpec Label) ∈ linksOf N sh := by
  refine List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, List.mem_flatMap.mpr ⟨l, ?_, ?_⟩⟩
  · rw [linksAt_of hv]; exact Array.mem_toList_iff.mpr hl
  · exact List.mem_cons_self

theorem mem_linksOf_through (ht : thr (sh.role l.sender) (sh.role v) = true) :
    ({ sender := l.sender, receiver := v, session := l.session
       label := ⟨sh.role l.sender, sh.role v, true, false⟩ } : LinkSpec Label) ∈ linksOf N sh := by
  refine List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, List.mem_flatMap.mpr ⟨l, ?_, ?_⟩⟩
  · rw [linksAt_of hv]; exact Array.mem_toList_iff.mpr hl
  · simp [ht]

theorem mem_linksOf_main (ho : sh.role l.sender = .origin) :
    ({ sender := l.sender, receiver := v, session := l.session, main := true
       label := ⟨sh.role l.sender, sh.role v, false, true⟩ } : LinkSpec Label) ∈ linksOf N sh := by
  refine List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, List.mem_flatMap.mpr ⟨l, ?_, ?_⟩⟩
  · rw [linksAt_of hv]; exact Array.mem_toList_iff.mpr hl
  · simp [ho]

end Members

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

/-! ## The conditions of a link -/

section LinkOk
variable (P G : Nat → Route → Prop) (cfg : Nat → Configuration)

/-- The conditions on link `l` of router `v`: whatever the sender's interface sends fits `v`'s
and was received from the sender's address; if `through`, every good route of the sender that
is no connected route gets through to a good route, with the sender's address as next hop, and
whatever `v` receives of a good route is good. -/
structure LinkOk (v : Nat) (l : BgpLink) (through : Bool) : Prop where
  send : ∀ k : Router, k.config = cfg l.sender → ∀ x, P l.sender x →
    SendFitsP block (fun z => P v z ∧ From l.session.remoteIp z) k l.session.reverse (cfg v)
      l.session x
  reach : through = true → ∀ b, P l.sender b → G l.sender b → b.network = dst →
    (b.nonRouting = true ∨ b.admin ≠ 0) →
    ∃ e, Bgp.exportRoute (cfg l.sender) l.session.reverse b = .ok (some e) ∧
      ∃ z, Bgp.importRoute (cfg v) l.session e = .ok (some z) ∧
        z.nextHop = .ip l.session.remoteIp ∧ z.protocol ≠ .aggregate ∧ z.network = dst ∧ G v z
  good : through = true → ∀ k : Router, k.config = cfg l.sender → ∀ x, P l.sender x →
    G l.sender x → SendFitsP block (G v) k l.session.reverse (cfg v) l.session x

end LinkOk

/-! ## The Boolean checks -/

/-- The base routes of the origin in the block are its connected route. -/
def originBaseOk (r : Router) : Bool :=
  r.base.all fun y => outsideB block y.network ||
    (y.bgp.isNone && !y.generated && y.admin == 0 && !y.nonRouting)

/-- The checks on router `v`: those of `step_blockP` that do not mention routes; `destOk`
everywhere but at the origin, whose base routes are checked instead; the roles tell the origin
from the other routers, here and at the senders of its links; no CB-edge into the origin, and
every link from the origin is one; every session with a peer outside the network rejects the
destination; and its configuration is the snapshot's `v`-th, which has a unique hostname. -/
def routerCheck (s : Snapshot) (sh : Shape) (v : Nat) (r : Router) : Bool :=
  blockOk r && (if v = sh.o then originBaseOk r else destOk r) &&
  (decide (sh.role v = .origin) == decide (v = sh.o)) &&
  (r.bgpLinks.all fun l =>
    (decide (sh.role l.sender = .origin) == decide (l.sender = sh.o)) &&
    (v != sh.o || !thr (sh.role l.sender) (sh.role v)) &&
    (l.sender != sh.o || thr (sh.role l.sender) (sh.role v))) &&
  (r.externalPeers.all fun e => rejectsNet dst r.config e.2) &&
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
      (∀ e ∈ r.externalPeers, rejectsNet dst r.config e.2 = true) ∧
      (∃ hv : v < s.configs.size,
        uniqueHost s s.configs[v].hostname = true ∧ r.config.hostname = s.configs[v].hostname) := by
  simp only [routerCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hb, hif⟩, hrole⟩, hlinks⟩, hext⟩, hc⟩ := h
  have hc' : ∃ hv : v < s.configs.size,
      uniqueHost s s.configs[v].hostname = true ∧ r.config.hostname = s.configs[v].hostname := by
    split at hc
    · rename_i c hcv
      obtain ⟨hv, rfl⟩ := Array.getElem?_eq_some_iff.mp hcv
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hv, hc⟩
    · cases hc
  refine ⟨hb, fun hvo => ?_, fun hvo => ?_, by simpa using hrole, fun l hl => ?_,
    fun e he => Array.all_eq_true'.mp hext e he, hc'⟩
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
  obtain ⟨_, _, _, _, _, _, ⟨hj, huniq, hname⟩⟩ := routerCheck_facts (tableCheck_router h hu)
  rw [getElem!_pos s.configs u hj]
  exact config_eq_of_hostname s (hmem ⟨u, hu⟩) hj huniq hname

theorem cfg_of_get (hmem : ∀ i : Fin N.size, N.routers[i].config ∈ s.configs)
    (h : tableCheck N s sh = true) {u : Nat} {k : Router} (hk : N.routers[u]? = some k) :
    k.config = s.configs[u]! := by
  obtain ⟨hu, rfl⟩ := Array.getElem?_eq_some_iff.mp hk
  exact config_eq_of_check hmem h hu

/-- Nothing a peer outside the network announces for the destination is accepted. -/
theorem ext_of_check (h : tableCheck N s sh = true) (i : Fin N.size) :
    ∀ ip ses, (ip, ses) ∈ N.routers[i].externalPeers → ∀ x, InBlock block x →
      ∀ y, Bgp.importRoute N.routers[i].config ses x ≠ .ok (some y) := by
  intro ip ses hmem x hx y
  obtain ⟨_, _, _, _, _, hext, _⟩ := routerCheck_facts (tableCheck_router h i.isLt)
  exact import_none_of_rejects (hext (ip, ses) hmem) (net_of_inBlock hx)

/-- The conditions on a link of router `v`, from the table's verification conditions. -/
theorem linkOk_of_links (h : tableCheck N s sh = true)
    (hlinks : ∀ l ∈ (fatTable N s sh).links, (fatTable N s sh).Vc l)
    {v : Nat} (hv : v < N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) :
    LinkOk sh.P sh.Gd (fun u => s.configs[u]!) v l (thr (sh.role l.sender) (sh.role v)) := by
  obtain ⟨_, _, _, _, hlk, _, _⟩ := routerCheck_facts (tableCheck_router h hv)
  obtain ⟨hru, _, _⟩ := hlk l hl
  -- The three conditions of the table, as triples.
  have hfits : ∀ x, bgpR sh (sh.role l.sender) x →
      ⦃True⦄ transfer s.configs[l.sender]! s.configs[v]! l.session x
      ⦃fun o => ∀ z, o = some z → sh.P v z ∧ From l.session.remoteIp z; fun _ => True⦄ := by
    intro x hx
    have hvc : (fatTable N s sh).Vc _ := hlinks _ (mem_linksOf (sh := sh) hv hl)
    refine triple_mono (hvc x (net_of_some (bgpR_network hx)) hx) fun o ho z hz => ?_
    obtain ⟨hp, hf⟩ := ho z hz
    exact ⟨hp, from_of_receivedFrom hf⟩
  have hthr : thr (sh.role l.sender) (sh.role v) = true → ∀ x, bgpR sh (sh.role l.sender) x →
      goodR sh (sh.role l.sender) x →
      ⦃True⦄ transfer s.configs[l.sender]! s.configs[v]! l.session x
      ⦃fun o => ∃ z, o = some z ∧ (sh.P v z ∧ sh.Gd v z) ∧ z.nextHop = .ip l.session.remoteIp ∧
        z.protocol ≠ .aggregate; fun _ => False⦄ := by
    intro ht x hx hg
    have hvc : (fatTable N s sh).Vc _ := hlinks _ (mem_linksOf_through (sh := sh) hv hl ht)
    exact hvc x (net_of_some (bgpR_network hx)) ⟨hx, hg⟩
  have hbgp : ∀ x, sh.P l.sender x → x.isBgpRoute = true → bgpR sh (sh.role l.sender) x := by
    intro x hx hb
    unfold Shape.P at hx
    cases hr : sh.role l.sender <;> rw [hr] at hx
    case origin =>
      rcases hx with hc | hx
      · rw [Route.isBgpRoute, hc.2.1] at hb; cases hb
      · exact hx
    all_goals exact hx
  by_cases huo : l.sender = sh.o
  · -- from the origin
    have hro := hru.mpr huo
    have hmain : ∀ x, OriginConnected x →
        ⦃True⦄ transferMain s.configs[l.sender]! s.configs[v]! l.session x
        ⦃fun o => ∀ z, o = some z → sh.P v z ∧ From l.session.remoteIp z ∧ sh.Gd v z;
          fun _ => True⦄ := by
      intro x hx
      have hvc : (fatTable N s sh).Vc _ := hlinks _ (mem_linksOf_main (sh := sh) hv hl hro)
      refine triple_mono (hvc x (net_of_some hx.1) hx) fun o ho z hz => ?_
      obtain ⟨hp, hf, hg⟩ := ho z hz
      exact ⟨hp, from_of_receivedFrom hf, hg⟩
    have hPo : ∀ x, sh.P l.sender x → OriginConnected x ∨ OriginBgp x := by
      intro x hx
      unfold Shape.P at hx
      rw [hro] at hx
      exact hx
    refine ⟨fun k hk x hx => ?_, fun ht b hb _ _ hrt => ?_, fun ht k hk x hx _ => ?_⟩
    · rcases hPo x hx with hc | hb
      · exact sendFitsP_of_main hk (triple_bgp_none hc.2.1)
          (fun _ => ⟨hc.2.2.1, triple_mono (hmain x hc) fun o ho z hz => ⟨(ho z hz).1, (ho z hz).2.1⟩⟩)
      · exact sendFitsP_of_bgp hk (isBgp_of (Q := fun _ => True) hb.2.1
          (by obtain ⟨a, ha, _⟩ := hb.2.2; exact ⟨a, ha, trivial⟩))
          (hfits x (by rw [hro]; exact hb))
    · rcases hPo b hb with hc | hb'
      · exfalso
        rcases hrt with h' | h'
        · rw [hc.2.2.2.2] at h'; cases h'
        · exact h' hc.2.2.2.1
      · obtain ⟨e, he, z, hz, ⟨hPz, hGz⟩, hnh, hpr⟩ :=
          through_of_triple (hthr ht b (by rw [hro]; exact hb') (by rw [hro]; trivial))
        exact ⟨e, he, z, hz, hnh, hpr, ifaceR_network hPz, hGz⟩
    · rcases hPo x hx with hc | hb
      · exact sendFitsP_of_main hk (triple_bgp_none hc.2.1)
          (fun _ => ⟨hc.2.2.1, triple_mono (hmain x hc) fun o ho z hz => (ho z hz).2.2⟩)
      · exact sendFitsP_of_bgp hk (isBgp_of (Q := fun _ => True) hb.2.1
          (by obtain ⟨a, ha, _⟩ := hb.2.2; exact ⟨a, ha, trivial⟩))
          (triple_weaken (hthr ht x (by rw [hro]; exact hb) (by rw [hro]; trivial))
            fun z hz => hz.1.2)
  · have hrne : sh.role l.sender ≠ .origin := fun hr => huo (hru.mp hr)
    have hisB : ∀ x, sh.P l.sender x → x.isBgpRoute = true := fun x hx => (learned_facts hrne hx).1
    refine ⟨fun k hk x hx => ?_, fun ht b hb hg _ _ => ?_, fun ht k hk x hx hg => ?_⟩
    · exact sendFitsP_of_bgp hk (hisB x hx) (hfits x (hbgp x hx (hisB x hx)))
    · obtain ⟨e, he, z, hz, ⟨hPz, hGz⟩, hnh, hpr⟩ :=
        through_of_triple (hthr ht b (hbgp b hb (hisB b hb)) hg)
      exact ⟨e, he, z, hz, hnh, hpr, ifaceR_network hPz, hGz⟩
    · exact sendFitsP_of_bgp hk (hisB x hx)
        (triple_weaken (hthr ht x (hbgp x hx (hisB x hx)) hg) fun z hz => hz.1.2)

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
that good routes win selection at every role, and the redistribution at the origin, stated on
its configuration and BGP process written out as terms (`cfgO`, `procO`), so that a proof for
one network never has to reduce the network. -/
theorem checks_of_links (hmem : ∀ i : Fin N.size, N.routers[i].config ∈ s.configs)
    (h : tableCheck N s sh = true)
    (hlinks : ∀ l ∈ (fatTable N s sh).links, (fatTable N s sh).Vc l)
    (hdom : ∀ r, Dominates (fun c => ifaceR sh r c ∧ c.network = dst) (goodR sh r))
    {cfgO : Configuration} {procO : BgpProcess} (hcfgO : cfgO = s.configs[sh.o]!)
    (hprocO : N.routers[sh.o]!.bgp = some procO)
    (hredist : ∀ name mech, (name, mech) ∈ bgpOrigination cfgO procO →
      ∀ pol, name.bind cfgO.routingPolicies.find? = some pol →
      ∀ x, OriginConnected x → FitsOptP block OriginBgp (Bgp.redistribute cfgO procO pol mech x)) :
    Checks N sh.P sh.Gd (edgesOf N sh) := by
  obtain ⟨hnet, hocheck, hoidx⟩ := tableCheck_net h
  have hsend : ∀ (i : Nat) (hi : i < N.size), ∀ l ∈ N.routers[i].bgpLinks, ∀ k,
      N.routers[l.sender]? = some k → ∀ x, sh.P l.sender x →
      SendFitsP block (fun z => sh.P i z ∧ From l.session.remoteIp z) k l.session.reverse
        N.routers[i].config l.session x := by
    intro i hi l hl k hk x hx
    rw [config_eq_of_check hmem h hi]
    exact (linkOk_of_links h hlinks hi hl).send k (cfg_of_get hmem h hk) x hx
  refine ⟨hnet, ?_, ?_, ext_of_check h, fun i l hl k hk x hx _ => hsend i.val i.isLt l hl k hk x hx,
    ?_⟩
  · -- the origin
    intro o' ho'
    rw [ho'] at hoidx
    simp only [Option.map_some, Option.some.injEq] at hoidx
    simp only [originCheck, ho'] at hocheck
    have hrole : sh.role o'.val = .origin := by
      obtain ⟨_, _, _, hr, _⟩ := routerCheck_facts (tableCheck_router h o'.isLt)
      exact hr.mpr hoidx
    refine ⟨hocheck, fun b hb _ => ?_⟩
    have hb' : Origin b := by
      have := hb
      unfold Shape.P at this
      rwa [hrole] at this
    refine ⟨?_, by unfold Shape.Gd; rw [hrole]; trivial⟩
    rcases hb' with ⟨-, hb, -, ha, hn⟩ | ⟨-, -, a, ha, -, -, hr, -⟩
    · exact Or.inr ⟨hn, ha⟩
    · left; simp [ha, hr]
  · -- the conditions of `step_blockP` at each router
    intro ⟨i, hi⟩
    obtain ⟨hidx, _, _, _, _⟩ := router_of_netOk hnet ⟨i, hi⟩
    obtain ⟨hblock, horig, hdest, hrole, _, _, _⟩ := routerCheck_facts (tableCheck_router h hi)
    have hcfg : N.routers[(⟨i, hi⟩ : Fin N.size)].config = s.configs[i]! :=
      config_eq_of_check hmem h hi
    simp only at hidx
    refine blockRouterP_of hidx hblock (ext_of_check h ⟨i, hi⟩) ?_ ?_ ?_
    · -- base routes
      by_cases hio : i = sh.o
      · intro y hy hin
        have := Array.all_eq_true'.mp (horig hio) y hy
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
          Option.isNone_iff_eq_none] at this
        have hn : y.network = dst := net_of_inBlock hin
        show ifaceR sh (sh.role i) y
        rw [hrole.mpr hio]
        rcases this with hout | ⟨⟨⟨hb, hg⟩, ha⟩, hnr⟩
        · exact absurd hin (outside_of_outsideB hout)
        · exact Or.inl ⟨hn, hb, hg, ha, hnr⟩
      · exact base_outside (destFacts (hdest hio)).1
    · -- redistribution
      by_cases hio : i = sh.o
      · intro p hp name mech hm pol hpol x hx hin
        rw [hcfg] at hm hpol ⊢
        have hx' : Origin x := by
          have := hx
          unfold Shape.P at this
          rwa [hrole.mpr hio] at this
        show FitsOptP block (ifaceR sh (sh.role i)) _
        rw [hrole.mpr hio]
        subst hio
        rcases hx' with hc | hb
        · have hpo : some p = some procO := by
            rw [← hp, ← hprocO]
            exact congrArg Router.bgp (getElem!_pos N.routers sh.o hi).symm
          cases hpo
          rw [← hcfgO] at hm hpol ⊢
          exact fitsOptP_origin (hredist name mech hm pol hpol x hc)
        · intro y hy
          rw [redistribute_bgp (isBgp_of (Q := fun _ => True) hb.2.1
            (by obtain ⟨a, ha, _⟩ := hb.2.2; exact ⟨a, ha, trivial⟩))] at hy
          cases hy
      · have hrne : sh.role i ≠ .origin := fun hr => hio (hrole.mp hr)
        exact orig_of_bgp fun x hx => (learned_facts hrne hx).1
    · -- what the neighbors send
      intro l hl k hk x hx _
      exact (hsend i hi l hl k hk x hx).mono fun z hz => hz.1
  · -- the CB-edges
    intro ⟨u, j⟩ huv hu hv
    simp only at hu hv ⊢
    obtain ⟨_, l, hl, hsnd, hthr⟩ := mem_edgesOf huv
    subst hsnd
    obtain ⟨_, _, hdest, hrole, hlk, _, _⟩ := routerCheck_facts (tableCheck_router h hv)
    have hjo : j ≠ sh.o := fun hjo => by
      rw [(hlk l hl).2.1 hjo] at hthr; cases hthr
    have hrne : sh.role j ≠ .origin := fun hr => hjo (hrole.mp hr)
    have hok := linkOk_of_links h hlinks hv hl
    rw [hthr] at hok
    have hself := (router_of_netOk hnet ⟨j, hv⟩).2.2.2.2 l hl
    have hblk := (routerCheck_facts (tableCheck_router h hv)).1
    simp only [blockOk, Bool.and_eq_true] at hblk
    have hap := Array.all_eq_true'.mp hblk.2 l hl
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hap
    have hcu := config_eq_of_check hmem h hu
    have hcv := config_eq_of_check hmem h hv
    refine ⟨fun heq => hself (Fin.val_eq_of_eq heq), hdest hjo,
      fun b hb _ => ⟨(learned_facts hrne hb).2.1, (learned_facts hrne hb).1,
        (learned_facts hrne hb).2.2.2⟩, hdom (sh.role j), l, hl, rfl, bgp_some_of hnet ⟨_, hu⟩,
      hap.1, ?_, ?_⟩
    · intro b hb hbn hrt
      simp only [Fin.getElem_fin]
      rw [hcu, hcv]
      exact hok.reach rfl b hb.1 hb.2 hbn hrt
    · intro l' hl' hip k hk x hx hg _
      have hsnd : l'.sender = l.sender := peers_of_netOk hnet ⟨j, hv⟩ l' hl' l hl hip
      have hok' := linkOk_of_links h hlinks hv hl'
      rw [hsnd, hthr] at hok'
      simp only [Fin.getElem_fin]
      rw [hcv]
      exact hok'.good rfl k (cfg_of_get hmem h hk) x hx hg

end Checks

/-- Selection at a role whose every route is good. -/
theorem dominates_all {C S : Route → Prop} (h : ∀ c, C c → S c) : Dominates C S :=
  fun c _ hc hnc _ _ => absurd (h c hc) hnc

/-- Selection under a policy whose every route is good. -/
theorem dominates_any {sh : Shape} (hG : ∀ r, sh.G r = Any) (r : Role) :
    Dominates (fun c => ifaceR sh r c ∧ c.network = dst) (goodR sh r) := by
  refine dominates_all fun c hc => ?_
  cases r
  case origin => trivial
  all_goals
    obtain ⟨_, _, _, a, ha, _⟩ := hc.1
    show Good _ c
    exact ⟨a, ha, by rw [hG]; trivial⟩

/-! ## Routes of the origin -/

/-- The AS paths of `FromOrigin` that are not empty: those ending with the AS of `edge0_0`. -/
def originRe : Regex := re% "(^| )4200000200$"

theorem originRe_parses : Regex.parse "(^| )4200000200$" = .ok originRe :=
  parse_of_parsesTo (by native_decide)

/-- Every route of the interfaces was originated by `edge0_0`, when the AS paths of every
role's routes end with its AS. -/
theorem fromOrigin_of {sh : Shape}
    (h : ∀ r, r ≠ .origin → ∀ a x, sh.I r a x → originRe.find a.asPath.render = true) :
    ∀ i x, sh.P i x → FromOrigin x := by
  intro i x hx
  unfold Shape.P at hx
  cases hr : sh.role i <;> rw [hr] at hx
  case origin =>
    left
    rcases hx with hc | hb
    · simp only [Route.asPath, hc.2.1, Option.map_none, Option.getD_none]
      rfl
    · obtain ⟨_, _, a, ha, hrender, _⟩ := hb
      simp only [Route.asPath, ha, Option.map_some, Option.getD_some, hrender]
  all_goals
    right
    refine ⟨originRe, originRe_parses, ?_⟩
    obtain ⟨_, _, _, a, ha, _, hI⟩ := hx
    simp only [Route.asPath, ha, Option.map_some, Option.getD_some]
    exact h _ (by simp) a x hI

/-- What `link_classes` unfolds in the conditions of a fat tree's table, besides the table and
the proof's own definitions: the interfaces and the conditions of the links. -/
macro "fat_links " name:ident " : " tbl:ident " unfolding " "[" ls:Lean.Parser.Tactic.simpLemma,* "]" :
    command =>
  `(link_classes $name : $tbl unfolding [$ls,*, FatTree.ReferenceC.fatTable,
    FatTree.ReferenceC.ifaceR, FatTree.ReferenceC.goodR, FatTree.ReferenceC.bgpR,
    FatTree.ReferenceC.Through, FatTree.ReferenceC.Within, FatTree.ReferenceC.ReceivedFrom,
    FatTree.ReferenceC.Origin, FatTree.ReferenceC.OriginBgp, FatTree.ReferenceC.OriginConnected,
    FatTree.ReferenceC.Learned, FatTree.ReferenceC.Good, FatTree.ReferenceC.Tagged,
    FatTree.ReferenceC.Ranked, FatTree.ReferenceC.Shortest, FatTree.ReferenceC.Any,
    FatTree.ReferenceC.Advertisable, FatTree.ReferenceC.down,
    FatTree.ReferenceC.hasAs_prepend, FatTree.ReferenceC.containsAs_of_hasAs, exists_eq',
    exists_eq, eq_self, true_or, or_true, Bool.or_true, Bool.true_or])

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
      all_goals simp only [$ds,*, FatTree.ReferenceC.Advertisable,
        FatTree.ReferenceC.down, Option.some.injEq, exists_eq_left', reduceCtorEq, false_and,
        and_false, exists_false, eq_self_iff_true, true_and, and_true] at h ⊢
      all_goals split_ands_at_hyps
      all_goals subst_vars
      all_goals route_vc [$us,*]))

end FatTree.ReferenceC
