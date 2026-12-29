import LeanBatfishLib.CBGraph.Bgp
import LeanBatfishLib.Smt.Bridge
import LeanBatfishLib.Smt.PathLang
import LeanBatfishLib.Smt.Staged.ClassesTactic

/-!
# Reaching an external prefix, with interfaces proved by the solver

`PrefixProof` (`LeanBatfishLib.CBGraph.Bgp`) reduces "every router ends up with a route for a prefix
announced from outside" to conditions on single links and imports. This file has the solver prove
all of them with one `link_classes`. The user gives a `ReachSpec`:

* `Itf`: names for the interfaces, first-order data (such as a tier and the parameters of the
  property), and `I`: what each says of a route, a predicate on attributes that the solver reads
  (communities by `contains` of literal communities, AS paths by `Regex.find` or `InRe` on
  `AsPath.render`, lengths, numbers);
* `Case`: the cases of the property (its parameters, such as a tenant), and `itf`: which
  interface each router has in each case;
* `M`: what an announcement from outside is known to satisfy, in each case;
* `delivers`: the links that must deliver every route in the sender's interface, in each case.
  Which links these are is a claim that the solver checks: compute it in any way, for example from
  the configurations;
* `roots`: the routers that must accept every announcement that satisfies `M`.

`ReachSpec.table` is then a table with one condition per link and case: a route in the sender's
interface becomes, over the link, a route in the receiver's, and if the link delivers, it does become
one, with the sender's address as next hop, and nothing fails. Imports from outside have their
conditions in the same table. The steps of a proof:

```
def spec : ReachSpec Itf Case := { snapshot := snapshot, ... }
def table : LinkTable (ReachLabel Itf Case) := spec.table network
theorem net_ok : spec.netOk network = true := by native_decide
theorem reach_ok : spec.reachOk network 2 target = true := by native_decide
link_classes table_ok : table unfolding [spec, ReachSpec.table, reachPre, reachPreAt, reachPost, reachErr, ...]

theorem net_eq : network = Network.ofSnapshot spec.snapshot := by with_unfolding_all rfl
theorem main ... := ReachSpec.eventuallyStable net_eq net_ok table_ok ... reach_ok ...
```

`...` in `link_classes` stands for the definitions that `I` and `M` use (not for literal regexes and
languages: the solver reads them from their constants). What is left to prove by hand for
`ReachSpec.eventuallyStable` is that the setting of the property gives `M` (`hadm`, `hroot`), and that the
interfaces give its requirement (`hφ`). These may help:

* `Network.base_ne`: a prefix outside the network's address blocks is not one of the routers' own;
* `RouteFilterList.permits_eq_false` (`Smt/Prefixes`): a prefix list does not permit a prefix outside its
  blocks;
* `inRe_path`, `inRe_lessThan`, `inRe_avoids` (`Smt/PathLang`): the rendering of an AS path, from its AS
  numbers;
* `regexFind_of_parsesTo` (`Smt/Regexes`): from a regex as a string to a literal one (`re% "..."`).

`ReachSpec.eventuallyStableExcept` is the theorem when links fail and announcements are lost, from
`ReachSpec.pathsOk`, which finds and checks disjoint paths. For a property of another shape, use
`ReachSpec.toPrefixProof` and `PrefixProof.graph`, or `link_classes` on a table of your own.

**Interfaces.** One interface per router and case, as weak as the property allows and strong enough
that every link's condition holds: which marks the route carries, what its AS path looks like (its
length or shape by a `Re`, such as `Re.path`, so that the solver sees that the next router's AS is not on
it), that it does not carry `NO_EXPORT` or `NO_ADVERTISE`. If the solver finds a model, the interface is too
weak (or `delivers` claims too much); `trace.smt.classes` tells which routers a class is about.

To split the solver's work into several files, cut the table with `LinkTable.part` and join the
parts with `LinkTable.vc_of_parts`.
-/

namespace LeanBatfish.Staged

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy Std.WP

/-- What the table asks of a link: from which interface to which, and whether it must deliver;
and of an import from outside. -/
inductive ReachLabel (Itf Case : Type) where
  | link (src dst : Itf) (delivers : Bool)
  | input (case : Case) (dst : Itf) (accepts : Bool)
  deriving DecidableEq, Repr, Hashable, Lean.ToExpr

/-- Interfaces for the routers of a snapshot, by the cases of a property. -/
structure ReachSpec (Itf Case : Type) where
  snapshot : Snapshot
  cases : List Case
  itf : Case → Nat → Itf
  /-- What an interface says of a route. -/
  I : Itf → Route → Prop
  /-- What an announcement of the prefix from outside satisfies. -/
  M : Case → Route → Prop
  /-- The links, sender then receiver, that must deliver. -/
  delivers : Case → Nat → Nat → Bool
  roots : Nat → Bool

variable {Itf Case : Type}

/-- What is known of the route before the hop. -/
def reachPre (I : Itf → Route → Prop) (M : Case → Route → Prop) : ReachLabel Itf Case → Route → Prop
  | .link src _ _, r => I src r
  | .input c _ _, r => M c r

/-- An announcement comes with its sender's address as next hop. -/
def reachPreAt : ReachLabel Itf Case → Ip → Route → Prop
  | .link .., _, _ => True
  | .input .., ip, r => r.nextHop = .ip ip

/-- What the hop must give. -/
def reachPost (I : Itf → Route → Prop) : ReachLabel Itf Case → Ip → Option Route → Prop
  | .link _ dst true, ip, o | .input _ dst true, ip, o => ∃ z, o = some z ∧ z.nextHop = .ip ip ∧ I dst z
  | .link _ dst false, _, o | .input _ dst false, _, o => ∀ z, o = some z → I dst z

/-- A hop that must deliver does not fail. -/
def reachErr : ReachLabel Itf Case → String → Prop
  | .link _ _ d, _ | .input _ _ d, _ => d = false

namespace ReachSpec

/-- The labels of the link from router `u` to router `v`, each once. -/
def linkLabels [DecidableEq Itf] [DecidableEq Case] (S : ReachSpec Itf Case) (u v : Nat) :
    List (ReachLabel Itf Case) :=
  (S.cases.map fun c => .link (S.itf c u) (S.itf c v) (S.delivers c u v)).eraseDups

/-- The labels of the imports of router `v` from outside. -/
def inputLabels [DecidableEq Itf] [DecidableEq Case] (S : ReachSpec Itf Case) (v : Nat) :
    List (ReachLabel Itf Case) :=
  (S.cases.map fun c => .input c (S.itf c v) (S.roots v)).eraseDups

/-- **The conditions** on every link and every import from outside, in every case. -/
def table [DecidableEq Itf] [DecidableEq Case] (S : ReachSpec Itf Case) (N : Network) :
    LinkTable (ReachLabel Itf Case) where
  net := none
  cfg := configAt S.snapshot
  links := N.routers.toList.flatMap fun r =>
    (r.bgpLinks.toList.flatMap fun l => (S.linkLabels l.sender r.index).map fun lb =>
      { sender := l.sender, receiver := r.index, session := l.session, label := lb }) ++
    (r.externalPeers.toList.flatMap fun e => (S.inputLabels r.index).map fun lb =>
      { sender := r.index, receiver := r.index, session := e.2, hop := .external, label := lb })
  Pre := reachPre S.I S.M
  PreAt := reachPreAt
  Post := reachPost S.I
  Err := reachErr

/-- The structural facts, by computation: the network runs BGP over direct links, its routers have the
snapshot's configurations in order, and outside neighbors are heard from their own addresses. -/
def netOk (S : ReachSpec Itf Case) (N : Network) : Bool :=
  N.plainBgp && (List.finRange N.routers.size).all fun i =>
    let r := N.routers[i]
    decide (i.val < S.snapshot.configs.size) &&
      r.config.hostname == (configAt S.snapshot i.val).hostname &&
      uniqueHost S.snapshot (configAt S.snapshot i.val).hostname &&
      r.externalPeers.all fun e => e.1 == e.2.remoteIp

theorem plain_of {S : ReachSpec Itf Case} {N : Network} (h : S.netOk N = true) : N.plainBgp = true := by
  simp only [netOk, Bool.and_eq_true] at h
  exact h.1

theorem config_of {S : ReachSpec Itf Case} {N : Network} (hN : N = Network.ofSnapshot S.snapshot)
    (h : S.netOk N = true) (i : Fin N.size) : N.routers[i].config = configAt S.snapshot i.val := by
  simp only [netOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hsz, hhost⟩, huniq⟩, _⟩ := h.2 i (List.mem_finRange i)
  have key : ∀ M : Network, M = Network.ofSnapshot S.snapshot → ∀ j : Fin M.size,
      M.routers[j].config ∈ S.snapshot.configs := by
    intro M hM j; subst hM; exact config_mem_of_ofSnapshot S.snapshot j
  have hcfg : configAt S.snapshot i.val = S.snapshot.configs[i.val] := by
    simp [configAt, getElem!_pos, hsz]
  rw [hcfg] at hhost huniq ⊢
  exact config_eq_of_hostname S.snapshot (key N hN i) hsz huniq hhost

theorem peer_of {S : ReachSpec Itf Case} {N : Network} (h : S.netOk N = true) (i : Fin N.size)
    {ip : Ip} {s : Bgp.Session} (he : (ip, s) ∈ N.routers[i].externalPeers) : ip = s.remoteIp := by
  simp only [netOk, Bool.and_eq_true, List.all_eq_true, Array.all_eq_true', beq_iff_eq] at h
  exact (h.2 i (List.mem_finRange i)).2 _ he

theorem holds_of_triple {α : Type} {x : EvalM α} {Q : α → Prop} {E : String → Prop}
    (ht : Triple x True Q E) : Holds x Q E := by
  have := (Triple.iff.mp ht) trivial
  cases x <;> exact this

variable [DecidableEq Itf] [DecidableEq Case]

theorem link_holds {S : ReachSpec Itf Case} {N : Network} (hnet : S.netOk N = true)
    (hvc : ∀ l ∈ (S.table N).links, (S.table N).Vc l) {c : Case} (hc : c ∈ S.cases) (i : Fin N.size)
    {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) {r : Route} (hr : S.I (S.itf c l.sender) r) :
    Holds (LeanBatfish.Smt.transfer (configAt S.snapshot l.sender) (configAt S.snapshot i.val) l.session r)
      (reachPost (Case := Case) S.I (.link (S.itf c l.sender) (S.itf c i.val) (S.delivers c l.sender i.val))
        l.session.remoteIp)
      (fun _ => S.delivers c l.sender i.val = false) := by
  have hidx := (Network.plainRouter_of (plain_of hnet) i).index
  refine holds_of_triple (hvc (LinkSpec.mk l.sender i.val l.session .link
    (.link (S.itf c l.sender) (S.itf c i.val) (S.delivers c l.sender i.val))) ?_ r
    (fun _ h => by cases h) hr trivial)
  simp only [table, List.mem_flatMap, List.mem_append, List.mem_map]
  refine ⟨N.routers[i], Array.mem_toList_iff.mpr (Array.getElem_mem _), Or.inl ⟨l,
    Array.mem_toList_iff.mpr hl, _, ?_, by rw [hidx]⟩⟩
  rw [hidx]
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)

theorem input_holds {S : ReachSpec Itf Case} {N : Network} (hnet : S.netOk N = true)
    (hvc : ∀ l ∈ (S.table N).links, (S.table N).Vc l) {c : Case} (hc : c ∈ S.cases) (i : Fin N.size)
    {ip : Ip} {s : Bgp.Session} (he : (ip, s) ∈ N.routers[i].externalPeers) {r : Route} (hr : S.M c r)
    (hnh : r.nextHop = .ip ip) :
    Holds (Bgp.importRoute (configAt S.snapshot i.val) s r)
      (reachPost (Case := Case) S.I (.input c (S.itf c i.val) (S.roots i.val)) ip)
      (fun _ => S.roots i.val = false) := by
  have hidx := (Network.plainRouter_of (plain_of hnet) i).index
  have hip := peer_of hnet i he
  rw [hip] at hnh ⊢
  refine holds_of_triple (hvc (LinkSpec.mk i.val i.val s .external
    (.input c (S.itf c i.val) (S.roots i.val))) ?_ r (fun _ h => by cases h) hr hnh)
  simp only [table, List.mem_flatMap, List.mem_append, List.mem_map]
  refine ⟨N.routers[i], Array.mem_toList_iff.mpr (Array.getElem_mem _), Or.inr ⟨(ip, s),
    Array.mem_toList_iff.mpr he, _, ?_, by rw [hidx]⟩⟩
  rw [hidx]
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)

omit [DecidableEq Itf] [DecidableEq Case] in
theorem post_fits {S : ReachSpec Itf Case} {d : Bool} {x : EvalM (Option Route)} {ip : Ip} {lb : ReachLabel Itf Case}
    {j : Itf} (hlb : (∃ i, lb = .link i j d) ∨ ∃ c, lb = .input c j d) {E : String → Prop}
    (h : Holds x (reachPost S.I lb ip) E) {z : Route} (hz : x = .ok (some z)) : S.I j z := by
  subst hz
  rcases hlb with ⟨i, rfl⟩ | ⟨c, rfl⟩ <;> cases d <;> simp only [Holds, reachPost] at h
  · exact h z rfl
  · obtain ⟨z', h1, _, h2⟩ := h; cases h1; exact h2
  · exact h z rfl
  · obtain ⟨z', h1, _, h2⟩ := h; cases h1; exact h2

omit [DecidableEq Itf] [DecidableEq Case] in
theorem post_delivers {S : ReachSpec Itf Case} {x : EvalM (Option Route)} {ip : Ip} {lb : ReachLabel Itf Case}
    {j : Itf} (hlb : (∃ i, lb = .link i j true) ∨ ∃ c, lb = .input c j true) {E : String → Prop}
    (hE : ∀ m, ¬ E m) (h : Holds x (reachPost S.I lb ip) E) : ∃ z, x = .ok (some z) ∧ z.nextHop = .ip ip := by
  cases x with
  | error m => exact absurd h (hE m)
  | ok o =>
    rcases hlb with ⟨i, rfl⟩ | ⟨c, rfl⟩ <;> simp only [Holds, reachPost] at h <;>
      obtain ⟨z, rfl, h2, _⟩ := h <;> exact ⟨z, rfl, h2⟩

/-- **The proof about the prefix** in the case `c`, from the solver's conditions. `hadm` says that
the setting of the property gives `M`: every announcement of the prefix satisfies it and has its
sender's address as next hop, and the roots outside `lost` receive one from a neighbor of theirs. -/
def toPrefixProof {S : ReachSpec Itf Case} {N : Network} (hN : N = Network.ofSnapshot S.snapshot)
    (hnet : S.netOk N = true) (hvc : ∀ l ∈ (S.table N).links, (S.table N).Vc l)
    (hI : ∀ i r, S.I i r → r.isBgpRoute = true ∧ r.nonRouting = false)
    {c : Case} (hc : c ∈ S.cases) {Adm : Fin N.size → Input → Prop} {p : Prefix}
    (hbase : ∀ i : Fin N.size, ∀ y ∈ N.routers[i].base, y.network ≠ p)
    (hnh : ∀ i x, Adm i x → ∀ a ∈ x, a.2.nextHop = .ip a.1)
    (hadm : ∀ i x, Adm i x → ∀ a ∈ x, a.2.network = p → S.M c a.2)
    (lost : List (Fin N.size) := [])
    (hroot : ∀ i x, S.roots i.val = true → i ∉ lost → Adm i x →
      ∃ a ∈ x, a.2.network = p ∧ ∃ e ∈ N.routers[i].externalPeers, e.1 = a.1) :
    PrefixProof N Adm p where
  plain := plain_of hnet
  base := hbase
  P i := S.I (S.itf c i)
  bgp i r h := hI _ r h
  input_nextHop i x hx a ha := by simp [Route.nextHopIp?, hnh i x hx a ha]
  input_fits i x hx a ha hn s he z hz := by
    rw [config_of hN hnet i] at hz
    exact post_fits (Or.inr ⟨c, rfl⟩) (input_holds hnet hvc hc i he (hadm i x hx a ha hn)
      (hnh i x hx a ha)) hz
  link_fits i l hl h r hr _ z hz := by
    rw [config_of hN hnet i, show N.routers[l.sender].config = configAt S.snapshot l.sender from
      config_of hN hnet ⟨l.sender, h⟩] at hz
    exact post_fits (Or.inl ⟨_, rfl⟩) (link_holds hnet hvc hc i hl hr) hz
  root i := S.roots i.val && !lost.contains i
  root_ok i hi x hx := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hi
    obtain ⟨hi, hlost⟩ := hi
    obtain ⟨a, ha, hn, e, he, hea⟩ := hroot i x hi hlost hx
    refine ⟨a, ha, hn, ⟨e, he, hea⟩, fun e' he' hea' => ?_⟩
    have h := input_holds hnet hvc hc i he' (hadm i x hx a ha hn) (by rw [hnh i x hx a ha, hea'])
    rw [hi] at h
    rw [config_of hN hnet i]
    exact post_delivers (Or.inr ⟨c, rfl⟩) (by simp) h
  edge i l := S.delivers c l.sender i.val
  edge_ok i l hl hd h r hr _ := by
    have hh := link_holds hnet hvc hc i hl hr
    rw [hd] at hh
    rw [config_of hN hnet i, show N.routers[l.sender].config = configAt S.snapshot l.sender from
      config_of hN hnet ⟨l.sender, h⟩]
    exact post_delivers (Or.inl ⟨_, rfl⟩) (by simp) hh

/-- In every case, the roots reach the target routers by at most `k` delivering links: a closed
check, for `native_decide`. -/
def reachOk (S : ReachSpec Itf Case) (N : Network) (k : Nat) (target : Nat → Bool) : Bool :=
  S.cases.all fun c => N.reaches (fun i => S.roots i.val) (fun i l => S.delivers c l.sender i.val) k
    fun i => target i.val

/-- In every case, more than `k` disjoint paths of delivering links lead from the roots to each target
router: a closed check, for `native_decide`. -/
def pathsOk (S : ReachSpec Itf Case) (N : Network) (k : Nat) (target : Nat → Bool) : Bool :=
  S.cases.all fun c =>
    N.pathsOk (fun i => S.roots i.val) (fun i l => S.delivers c l.sender i.val) k (fun i => target i.val)
      (N.findPaths (fun i => S.roots i.val) (fun i l => S.delivers c l.sender i.val) (k + 1))

variable {S : ReachSpec Itf Case} {N : Network} (hN : N = Network.ofSnapshot S.snapshot)
  (hnet : S.netOk N = true) (hvc : ∀ l ∈ (S.table N).links, (S.table N).Vc l)
  (hI : ∀ i r, S.I i r → r.isBgpRoute = true ∧ r.nonRouting = false)
  {c : Case} (hc : c ∈ S.cases) {Adm : Fin N.size → Input → Prop} {p : Prefix}
  (hbase : ∀ i : Fin N.size, ∀ y ∈ N.routers[i].base, y.network ≠ p)
  (hnh : ∀ i x, Adm i x → ∀ a ∈ x, a.2.nextHop = .ip a.1)
  (hadm : ∀ i x, Adm i x → ∀ a ∈ x, a.2.network = p → S.M c a.2)
include hN hnet hvc hI hc hbase hnh hadm

/-- **The theorem of a `ReachSpec`**: every target router ends up selecting a route for the prefix, and
every route that any router selects for it satisfies the router's interface. -/
theorem eventuallyStable
    (hroot : ∀ i x, S.roots i.val = true → Adm i x →
      ∃ a ∈ x, a.2.network = p ∧ ∃ e ∈ N.routers[i].externalPeers, e.1 = a.1)
    {k : Nat} {target : Nat → Bool} (hreach : S.reachOk N k target = true) (φ : N.system.States → Prop)
    (hφ : ∀ X : N.system.States, (∀ v, target v.val = true → ∃ r ∈ (X v).bgpBest, r.network = p) →
      (∀ v : Fin N.size, ∀ r ∈ (X v).bgpBest, r.network = p → S.I (S.itf c v.val) r) → φ X) :
    N.system.EventuallyStable Adm N.init φ := by
  refine (S.toPrefixProof hN hnet hvc hI hc hbase hnh hadm [] fun i x hi _ => hroot i x hi).eventuallyStable
    k (fun i => target i.val) ?_ φ hφ
  simp only [reachOk, List.all_eq_true] at hreach
  simpa [toPrefixProof] using hreach c hc

/-- **The theorem of a `ReachSpec` with failures**: the same when links fail (`F`: up to direction, those
in `F₀`) and the roots in `lost` may get no announcement, at most `k` together. -/
theorem eventuallyStableExcept {k : Nat} {target : Nat → Bool} (hpaths : S.pathsOk N k target = true)
    (F₀ : List (Fin N.size × Fin N.size)) (lost : List (Fin N.size)) (hk : F₀.length + lost.length ≤ k)
    (hroot : ∀ i x, S.roots i.val = true → i ∉ lost → Adm i x →
      ∃ a ∈ x, a.2.network = p ∧ ∃ e ∈ N.routers[i].externalPeers, e.1 = a.1)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ x ∈ F, x.1 ≠ x.2 ∧ ∃ y ∈ F₀, x = y ∨ x = (y.2, y.1))
    (φ : N.system.States → Prop)
    (hφ : ∀ X : N.system.States, (∀ v, target v.val = true → ∃ r ∈ (X v).bgpBest, r.network = p) →
      (∀ v : Fin N.size, ∀ r ∈ (X v).bgpBest, r.network = p → S.I (S.itf c v.val) r) → φ X) :
    N.system.EventuallyStableExcept F Adm N.init φ := by
  simp only [pathsOk, List.all_eq_true] at hpaths
  refine (S.toPrefixProof hN hnet hvc hI hc hbase hnh hadm lost hroot).eventuallyStableExcept
    (root := fun i => S.roots i.val) (hpaths c hc) F₀ lost hk ?_ F hF φ hφ
  intro i hi hl
  simp [toPrefixProof, hi, hl]

end ReachSpec

/-! ## Splitting a table -/

/-- The links of a table whose label satisfies `f`: a part of the solver's work. -/
def LinkTable.part {κ : Type} (t : LinkTable κ) (f : LinkSpec κ → Bool) : LinkTable κ :=
  { t with links := t.links.filter f }

/-- The conditions of a table from those of its parts `j < n`, when `f` gives each link's part. -/
theorem LinkTable.vc_of_parts {κ : Type} {t : LinkTable κ} {n : Nat} (f : LinkSpec κ → Nat)
    (h : ∀ j < n, ∀ l ∈ (t.part fun l => f l % n == j).links, (t.part fun l => f l % n == j).Vc l)
    (hn : 0 < n) : ∀ l ∈ t.links, t.Vc l := by
  intro l hl
  exact h (f l % n) (Nat.mod_lt _ hn) l (List.mem_filter.mpr ⟨hl, by simp⟩)

end LeanBatfish.Staged
