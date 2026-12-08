import experiments.fattree.«reference-c».Proof
import LeanBatfishLib.Smt.Literal
import LeanBatfishLib.Smt.Instances
import LeanBatfishLib.Smt.Vc
import LeanBatfishLib.Smt.Regexes

/-!
# The checks of `Proof.lean` from a table of link verification conditions

`Proof.lean` proves R and RF from `Checks`: facts about the network, and facts about every route
of the routers' interfaces. This file proves `Checks` for any fat tree from three things:

* **The interfaces** (`ifaceP`): the origin `o` holds its connected route to the destination and
  the BGP route it redistributes from it (`Origin`); every other router `i` holds BGP routes
  for the destination whose AS path matches a regex `re i` and which carry the community `DOWN`
  (65000:1) or not, as `d i` says (`Learned`).
* **A table of the links** (`rows`): for each router `v`, its BGP sessions, each with the
  verification condition of the link (`LinkOk`). On every link, whatever the sender's interface
  sends fits the receiver's interface; on the links marked `through`, every route of the
  sender's interface gets through, with the sender's address as next hop. The marked links are
  the CB-edges (`edgesFrom`). A table is proved one router at a time (`AllOk`), each link from a
  triple about `transfer` on literal configurations (`VcInv`, `VcThrough`, `VcMain`) proved by
  the SMT solver (`iface_vc`).
* **Boolean checks** (`tableCheck`), decided by `native_decide`: those of `Proof.lean`, the
  conditions of `step_blockP` that do not mention routes, and the bridge from the network to
  the table: each router's configuration is the snapshot's of the same index (by unique
  hostnames), and its sessions are the table's.

The verification conditions are about the configurations and sessions written out as literal
terms (`literal_def`, in the generated modules of each fat tree).
-/

namespace FatTree.ReferenceC

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Smt Std.WP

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

/-! ## The table -/

section Table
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

/-- A session of a router, and whether it is a CB-edge. -/
structure LinkEntry where
  link : BgpLink
  through : Bool

/-- The conditions on each link of a list. -/
def AllOk (v : Nat) : List LinkEntry → Prop
  | [] => True
  | e :: es => LinkOk P cfg v e.link e.through ∧ AllOk v es

/-- The conditions on the links of the routers `v`, `v + 1`, ... -/
def TableOk : Nat → List (List LinkEntry) → Prop
  | _, [] => True
  | v, es :: rows => AllOk P cfg v es ∧ TableOk (v + 1) rows

/-- The CB-edges of a table: the links marked `through`, as (sender, receiver). -/
def edgesFrom : Nat → List (List LinkEntry) → List (Nat × Nat)
  | _, [] => []
  | v, es :: rows => (es.filter (·.through)).map (fun e => (e.link.sender, v)) ++
      edgesFrom (v + 1) rows

variable {P cfg}

theorem getD_lt {α : Type} {l : List α} {i : Nat} (h : i < l.length) (x : α) :
    l.getD i x = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_ge {α : Type} {l : List α} {i : Nat} (h : l.length ≤ i) (x : α) :
    l.getD i x = x := by
  simp [List.getD_eq_getElem?_getD, h]

theorem AllOk.mem {v : Nat} : ∀ {es : List LinkEntry}, AllOk P cfg v es →
    ∀ e ∈ es, LinkOk P cfg v e.link e.through
  | [], _, _, he => by cases he
  | _ :: _, ⟨h, hs⟩, e, he => by
    rcases List.mem_cons.mp he with rfl | he
    · exact h
    · exact AllOk.mem hs e he

theorem TableOk.get : ∀ {v : Nat} {rows : List (List LinkEntry)}, TableOk P cfg v rows →
    ∀ i (hi : i < rows.length), AllOk P cfg (v + i) rows[i]
  | _, [], _, _, hi => by cases hi
  | v, _ :: _, ⟨h, hs⟩, i, hi => by
    cases i with
    | zero => exact h
    | succ i =>
      have := TableOk.get hs i (by simpa using hi)
      rwa [show v + 1 + i = v + (i + 1) by omega] at this

theorem TableOk.append : ∀ {v w : Nat} {xs ys : List (List LinkEntry)},
    TableOk P cfg v xs → TableOk P cfg w ys → v + xs.length = w → TableOk P cfg v (xs ++ ys)
  | _, _, [], _, _, hy, h => by simp at h; subst h; exact hy
  | _, _, _ :: _, _, ⟨hx, hxs⟩, hy, h =>
    ⟨hx, TableOk.append hxs hy (by simp at h; omega)⟩

theorem mem_edgesFrom : ∀ {v : Nat} {rows : List (List LinkEntry)} {u w : Nat},
    (u, w) ∈ edgesFrom v rows → ∃ i, ∃ hi : i < rows.length, w = v + i ∧
      ∃ e ∈ rows[i], e.through = true ∧ e.link.sender = u
  | _, [], _, _, h => by cases h
  | v, es :: rows, u, w, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨e, he, heq⟩ := List.mem_map.mp h
      obtain ⟨he, ht⟩ := List.mem_filter.mp he
      simp only [Prod.mk.injEq] at heq
      exact ⟨0, by simp, by omega, e, he, by simpa using ht, heq.1⟩
    · obtain ⟨i, hi, hw, e, he, ht, hs⟩ := mem_edgesFrom h
      exact ⟨i + 1, by simpa using hi, by omega, e, he, ht, hs⟩

end Table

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

/-! ## The Boolean checks -/

/-- The base routes of the origin in the block are its connected route. -/
def originBaseOk (r : Router) : Bool :=
  r.base.all fun y => outsideB block y.network ||
    (y.bgp.isNone && !y.generated && y.admin == 0 && !y.nonRouting)

deriving instance DecidableEq for BgpLink

/-- The checks on router `v`, given the origin `o`: those of `step_blockP` that do not
mention routes; `destOk` everywhere but at the origin, whose base routes are checked instead;
no CB-edge into the origin; its configuration is the snapshot's `v`-th, which has a unique
hostname; and its sessions are those of the table. -/
def routerCheck (s : Snapshot) (rows : List (List LinkEntry)) (o v : Nat) (r : Router) : Bool :=
  blockOk r && (if v = o then originBaseOk r && ((rows.getD v []).all fun e => !e.through)
    else destOk r) &&
  (match s.configs[v]? with
    | some c => uniqueHost s c.hostname && r.config.hostname == c.hostname
    | none => false) &&
  r.bgpLinks.toList == (rows.getD v []).map (·.link)

/-- All the checks that do not mention routes, but the certificates. -/
def tableCheck (N : Network) (s : Snapshot) (rows : List (List LinkEntry)) (o : Nat) : Bool :=
  netOk N && originCheck N && (origin? N).map (·.val) == some o &&
  (List.range N.size).all fun v => match N.routers[v]? with
    | some r => routerCheck s rows o v r
    | none => true

/-! ## `Checks` from the table -/

section Checks
variable {N : Network} {s : Snapshot} {rows : List (List LinkEntry)} {o : Nat}
  {re : Nat → Regex} {d : Nat → Bool}

theorem tableCheck_net (h : tableCheck N s rows o = true) :
    netOk N = true ∧ originCheck N = true ∧ (origin? N).map (·.val) = some o := by
  simp only [tableCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

theorem tableCheck_router (h : tableCheck N s rows o = true) {v : Nat} (hv : v < N.size) :
    routerCheck s rows o v N.routers[v] = true := by
  simp only [tableCheck, Bool.and_eq_true] at h
  have := List.all_eq_true.mp h.2 v (List.mem_range.mpr hv)
  rwa [Array.getElem?_eq_getElem hv] at this

theorem routerCheck_facts {v : Nat} {r : Router} (h : routerCheck s rows o v r = true) :
    blockOk r = true ∧ (v = o → originBaseOk r = true ∧ ∀ e ∈ rows.getD v [], e.through = false) ∧
      (v ≠ o → destOk r = true) ∧ (∃ hv : v < s.configs.size,
        uniqueHost s s.configs[v].hostname = true ∧ r.config.hostname = s.configs[v].hostname) ∧
      r.bgpLinks.toList = (rows.getD v []).map (·.link) := by
  simp only [routerCheck, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hb, hif⟩, hc⟩, hl⟩ := h
  have hc' : ∃ hv : v < s.configs.size,
      uniqueHost s s.configs[v].hostname = true ∧ r.config.hostname = s.configs[v].hostname := by
    split at hc
    · rename_i c hcv
      obtain ⟨hv, rfl⟩ := Array.getElem?_eq_some_iff.mp hcv
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hv, hc⟩
    · cases hc
  refine ⟨hb, fun hvo => ?_, fun hvo => ?_, hc', hl⟩
  · subst hvo
    simp only [↓reduceIte, Bool.and_eq_true, List.all_eq_true,
      Bool.not_eq_true'] at hif
    exact ⟨hif.1, hif.2⟩
  · simpa only [hvo, ↓reduceIte] using hif

/-- The configuration of each router is the snapshot's of the same index. -/
theorem config_eq_of_check (hmem : ∀ i : Fin N.size, N.routers[i].config ∈ s.configs)
    (h : tableCheck N s rows o = true) {u : Nat} (hu : u < N.size) :
    N.routers[u].config = s.configs[u]! := by
  obtain ⟨_, _, _, ⟨hj, huniq, hname⟩, _⟩ := routerCheck_facts (tableCheck_router h hu)
  rw [getElem!_pos s.configs u hj]
  exact config_eq_of_hostname s (hmem ⟨u, hu⟩) hj huniq hname

theorem cfg_of_get (hmem : ∀ i : Fin N.size, N.routers[i].config ∈ s.configs)
    (h : tableCheck N s rows o = true) {u : Nat} {k : Router} (hk : N.routers[u]? = some k) :
    k.config = s.configs[u]! := by
  obtain ⟨hu, rfl⟩ := Array.getElem?_eq_some_iff.mp hk
  exact config_eq_of_check hmem h hu

/-- The table's conditions on a link of router `v`. -/
theorem linkOk_of_mem (htable : TableOk P cfg 0 rows) (h : tableCheck N s rows o = true)
    {v : Nat} (hv : v < N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) :
    ∃ e ∈ rows.getD v [], e.link = l ∧ LinkOk P cfg v l e.through := by
  obtain ⟨_, _, _, _, hlinks⟩ := routerCheck_facts (tableCheck_router h hv)
  have hl' : l ∈ (rows.getD v []).map (·.link) := by
    rw [← hlinks]; exact Array.mem_toList_iff.mpr hl
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl'
  refine ⟨e, he, rfl, ?_⟩
  by_cases hvr : v < rows.length
  · rw [getD_lt hvr] at he
    have := htable.get v hvr
    rw [Nat.zero_add] at this
    exact this.mem e he
  · rw [getD_ge (by omega)] at he
    cases he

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

/-- **`Checks` from the table**, for the interfaces `ifaceP o re d`: the Boolean checks, the
table of the links, and the redistribution at the origin. -/
theorem checks_of_table (hmem : ∀ i : Fin N.size, N.routers[i].config ∈ s.configs)
    (h : tableCheck N s rows o = true)
    (htable : TableOk (ifaceP o re d) (fun u => s.configs[u]!) 0 rows)
    (hredist : ∀ (ho : o < N.size) p, N.routers[o].bgp = some p → ∀ name mech,
      (name, mech) ∈ bgpOrigination s.configs[o]! p →
      ∀ pol, name.bind s.configs[o]!.routingPolicies.find? = some pol →
      ∀ x, OriginConnected x → FitsOptP block OriginBgp (Bgp.redistribute s.configs[o]! p pol mech x)) :
    Checks N (ifaceP o re d) (edgesFrom 0 rows) := by
  obtain ⟨hnet, hocheck, hoidx⟩ := tableCheck_net h
  refine ⟨hnet, ?_, ?_, ?_⟩
  · -- the origin
    intro o' ho'
    rw [ho'] at hoidx
    simp only [Option.map_some, Option.some.injEq] at hoidx
    simp only [originCheck, ho'] at hocheck
    refine ⟨hocheck, fun b hb _ => ?_⟩
    rw [hoidx, ifaceP_origin] at hb
    rcases hb with ⟨-, hb, -, ha, hn⟩ | ⟨-, -, a, ha, -, hr, -⟩
    · exact Or.inr ⟨hn, ha⟩
    · left; simp [ha, hr]
  · -- the conditions of `step_blockP` at each router
    intro ⟨i, hi⟩
    obtain ⟨hidx, _, _, _, _⟩ := router_of_netOk hnet ⟨i, hi⟩
    obtain ⟨hblock, horig, hdest, _, _⟩ := routerCheck_facts (tableCheck_router h hi)
    have hcfg : N.routers[(⟨i, hi⟩ : Fin N.size)].config = s.configs[i]! :=
      config_eq_of_check hmem h hi
    simp only at hidx
    refine blockRouterP_of hidx hblock ?_ ?_ ?_
    · -- base routes
      by_cases hio : i = o
      · subst hio
        intro y hy hin
        have := Array.all_eq_true'.mp (horig rfl).1 y hy
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
          Option.isNone_iff_eq_none] at this
        have hn : y.network = dst := by simpa [InBlock, block] using hin
        rw [ifaceP_origin]
        rcases this with hout | ⟨⟨⟨hb, hg⟩, ha⟩, hnr⟩
        · exact absurd hin (outside_of_outsideB hout)
        · exact Or.inl ⟨hn, hb, hg, ha, hnr⟩
      · exact base_outside (destFacts (hdest hio)).1
    · -- redistribution
      by_cases hio : i = o
      · subst hio
        intro p hp name mech hm pol hpol x hx hin
        rw [hcfg] at hm hpol ⊢
        rw [ifaceP_origin] at hx ⊢
        rcases hx with hc | hb
        · exact fitsOptP_origin (hredist hi p hp name mech hm pol hpol x hc)
        · intro y hy
          rw [redistribute_bgp (isBgp_of hb.2.1 hb.2.2)] at hy
          cases hy
      · exact orig_of_bgp fun x hx => (learned_facts hio hx).1
    · -- what the neighbors send
      intro l hl k hk x hx _
      obtain ⟨e, _, rfl, hok⟩ := linkOk_of_mem htable h hi hl
      rw [hcfg]
      exact hok.send k (cfg_of_get hmem h hk) x hx
  · -- the CB-edges
    intro ⟨u, j⟩ huv hu hv
    simp only at hu hv ⊢
    obtain ⟨j', hj, hvj, e, he, hthr, hsnd⟩ := mem_edgesFrom huv
    simp only [Nat.zero_add] at hvj
    subst hvj hsnd
    obtain ⟨_, horig, hdest, _, hlinks⟩ := routerCheck_facts (tableCheck_router h hv)
    have hjo : j ≠ o := by
      intro hjo
      have := (horig hjo).2 e (by rw [getD_lt hj]; exact he)
      rw [hthr] at this; cases this
    have hok : LinkOk (ifaceP o re d) (fun u => s.configs[u]!) j e.link true := by
      have := (htable.get j hj)
      rw [Nat.zero_add] at this
      exact hthr ▸ this.mem e he
    have hel : e.link ∈ N.routers[j].bgpLinks := by
      have : e.link ∈ (rows.getD j []).map (·.link) :=
        List.mem_map.mpr ⟨e, by rw [getD_lt hj]; exact he, rfl⟩
      rw [← hlinks] at this
      exact Array.mem_toList_iff.mp this
    have hself := (router_of_netOk hnet ⟨j, hv⟩).2.2.2.2 e.link hel
    have hblk := (routerCheck_facts (tableCheck_router h hv)).1
    simp only [blockOk, Bool.and_eq_true] at hblk
    have hap := Array.all_eq_true'.mp hblk.2 e.link hel
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hap
    refine ⟨fun heq => hself (Fin.val_eq_of_eq heq), hdest hjo,
      fun b hb _ => (learned_facts hjo hb).2.1, e.link, hel, rfl, bgp_some_of hnet ⟨_, hu⟩,
      hap.1, ?_⟩
    intro b hb hbn hrt
    have hcu := config_eq_of_check hmem h hu
    have hcv := config_eq_of_check hmem h hv
    simp only [Fin.getElem_fin]
    rw [hcu, hcv]
    exact hok.reach rfl b hb hbn hrt

end Checks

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
