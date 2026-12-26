import experiments.fattree.spec.exits.k40.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib

/-!
# The CB-graph of the external route, and its connectivity despite failures

The CB-graph has two predicates per router (`Bool` indices):

* `false` (*conn*): the router's main RIB resolves the next hops of its neighbors; a CB-root
  of every router, that needs nothing;
* `true` (*has*): the router has a route for `p` that it sends down the links open to it.
  A CB-root at every core outside `W` (it needs its own *conn*), and a CB-edge over every link
  `u → v` that `op u v` declares open (it needs `v`'s own *conn*).

The local verification conditions are collected in `Facts`. Connectivity despite failures is
proved here from a certificate (`certOk`): for every edge router, 8 chains core → aggregation
→ edge, pairwise disjoint in their routers, so that any 7 failures (failed links or missing
announcements) miss one chain.
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph

abbrev n : Nat := network.size

attribute [local irreducible] network

instance (c : Fin n) : Decidable (IsCore network c) := by unfold IsCore; infer_instance
instance (c : Fin n) : Decidable (IsEdge network c) := by unfold IsEdge; infer_instance

/-! ## The local verification conditions -/

/-- The local facts the CB-graph needs, for the prefix `p` announced for `S` outside `W`, with
the links `op` declares open. -/
structure Facts (p : Prefix) (S : List Nat) (W : List (Fin n)) (op : Fin n → Fin n → Bool) where
  Inv : Fin n → RouterState → Prop
  Conn : Fin n → RouterState → Prop
  Has : Fin n → RouterState → Prop
  inv_empty : ∀ v, Inv v {}
  inv_update : ∀ v Y x, Announced network p S W v x → (∀ w, Inv w (Y w)) →
    Inv v (network.system.update v Y x)
  conn_update : ∀ v Y x, Announced network p S W v x → (∀ w, Inv w (Y w)) →
    Conn v (network.system.update v Y x)
  core_root : ∀ c, IsCore network c → c ∉ W → ∀ Y x, Announced network p S W c x →
    (∀ w, Inv w (Y w)) → Conn c (Y c) → Has c (network.system.update c Y x)
  down_edge : ∀ u v, op u v = true → ∀ Y x, Announced network p S W v x →
    (∀ w, Inv w (Y w)) → Has u (Y u) → Conn v (Y v) → Has v (network.system.update v Y x)
  edge_selects : ∀ e st, IsEdge network e → Inv e st → Has e st → ∃ r, Selects st p r
  inv_req : ∀ v st, Inv v st → ∀ r, Selects st p r →
    (communitiesOf r).contains externalTag = true ∧ ForTenants S r

/-! ## The CB-graph -/

def connRoots : List (Root n Bool) :=
  (List.finRange n).map fun v => { router := v, concl := false }

def coreRoots (W : List (Fin n)) : List (Root n Bool) :=
  ((List.finRange n).filter fun c => decide (IsCore network c) && decide (c ∉ W)).map
    fun c => { router := c, own := [false], concl := true }

def openEdges (op : Fin n → Fin n → Bool) : List (Edge n Bool) :=
  (List.finRange n).flatMap fun v => (List.finRange n).filterMap fun u =>
    if op u v && decide (u ≠ v) then
      some { src := u, prem := true, dst := v, own := [false], concl := true }
    else none

def Q {p S W op} (Fs : Facts p S W op) : Fin n → Bool → RouterState → Prop
  | v, false => Fs.Conn v
  | v, true => Fs.Has v

theorem mem_openEdges {op : Fin n → Fin n → Bool} {e : Edge n Bool} :
    e ∈ openEdges op ↔ op e.src e.dst = true ∧ e.src ≠ e.dst ∧ e.prem = true ∧
      e.own = [false] ∧ e.concl = true := by
  obtain ⟨u, pr, v, own, cc⟩ := e
  simp only [openEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap]
  constructor
  · rintro ⟨v', u', h⟩
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [Option.some.injEq, Edge.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨hc.1, hc.2, rfl, rfl, rfl⟩
    · cases h
  · rintro ⟨h1, h2, rfl, rfl, rfl⟩
    exact ⟨v, u, by simp [h1, h2]⟩

theorem mem_coreRoots {W : List (Fin n)} {r : Root n Bool} :
    r ∈ coreRoots W ↔ IsCore network r.router ∧ r.router ∉ W ∧ r.own = [false] ∧
      r.concl = true := by
  obtain ⟨c, own, cc⟩ := r
  simp only [coreRoots, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    Bool.and_eq_true, decide_eq_true_eq, Root.mk.injEq]
  constructor
  · rintro ⟨c', ⟨h1, h2⟩, rfl, rfl, rfl⟩; exact ⟨h1, h2, rfl, rfl⟩
  · rintro ⟨h1, h2, rfl, rfl⟩; exact ⟨c, ⟨h1, h2⟩, rfl, rfl, rfl⟩

theorem mem_connRoots {r : Root n Bool} : r ∈ connRoots ↔ r.own = [] ∧ r.concl = false := by
  obtain ⟨c, own, cc⟩ := r
  simp only [connRoots, List.mem_map, List.mem_finRange, true_and, Root.mk.injEq]
  constructor
  · rintro ⟨c', rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨c, rfl, rfl, rfl⟩

/-- The CB-graph, from the local facts. -/
def graph {p S W op} (Fs : Facts p S W op) :
    SystemCBGraph network.system (Announced network p S W) Bool ({} : RouterState) where
  Inv := Fs.Inv
  Q := Q Fs
  roots := connRoots ++ coreRoots W
  edges := openEdges op
  edge_ne e he := (mem_openEdges.mp he).2.1
  inv_empty := Fs.inv_empty
  inv_update := Fs.inv_update
  root_update r hr Y x hx hY hown := by
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨-, hc⟩ := mem_connRoots.mp hr
      rw [hc]; exact Fs.conn_update _ Y x hx hY
    · obtain ⟨hcore, hW, hown', hc⟩ := mem_coreRoots.mp hr
      rw [hc]
      exact Fs.core_root _ hcore hW Y x hx hY (hown false (by simp [hown']))
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨hop, -, hp, hown', hc⟩ := mem_openEdges.mp he
    rw [hc]
    rw [hp] at hsrc
    exact Fs.down_edge _ _ hop Y x hx hY hsrc (hown false (by simp [hown']))

/-! ## Certificates -/

/-- The chains of an edge router `e` are pairwise disjoint: no router twice, and not `e`. -/
def Disj (e : Fin n) (x y : Fin n × Fin n) : Prop :=
  x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.1 ≠ e ∧ x.2 ≠ e ∧ y.1 ≠ e ∧ y.2 ≠ e

instance (e : Fin n) (x y : Fin n × Fin n) : Decidable (Disj e x y) := by
  unfold Disj; infer_instance

/-- A certificate for edge router `e`: at least 8 chains (core, aggregation router), pairwise
disjoint, over open links from a core. -/
def certOk (op : Fin n → Fin n → Bool) (e : Fin n) (cs : List (Fin n × Fin n)) : Bool :=
  decide (8 ≤ cs.length) && decide (cs.Pairwise (Disj e)) &&
    cs.all fun x => decide (IsCore network x.1) && op x.1 x.2 && op x.2 e &&
      decide (x.1 ≠ x.2) && decide (x.2 ≠ e)

/-- A fault: a failed link or a core without announcement. -/
def Touch (e : Fin n) : (Fin n × Fin n) ⊕ Fin n → Fin n × Fin n → Bool
  | .inl (i, j), (c, a) => decide ((i = c ∧ j = a) ∨ (i = a ∧ j = c) ∨ (i = a ∧ j = e) ∨
      (i = e ∧ j = a))
  | .inr w, (c, _) => decide (w = c)

theorem touch_disj (e : Fin n) (y : (Fin n × Fin n) ⊕ Fin n) (x z : Fin n × Fin n)
    (h : Disj e x z) (hx : Touch e y x = true) (hz : Touch e y z = true) : False := by
  obtain ⟨c, a⟩ := x
  obtain ⟨c', a'⟩ := z
  unfold Disj at h
  simp only [ne_eq, Fin.ext_iff] at h
  cases y with
  | inl ij =>
    obtain ⟨i, j⟩ := ij
    simp only [Touch, decide_eq_true_eq, Fin.ext_iff] at hx hz
    omega
  | inr w =>
    simp only [Touch, decide_eq_true_eq, Fin.ext_iff] at hx hz
    omega

/-! ## Connectivity -/

/-- No router has a session with itself. -/
def noSelfLinks : Bool :=
  (List.finRange n).all fun i => network.routers[i].bgpLinks.all fun l => l.sender != i.val

theorem not_link_self (h : noSelfLinks = true) (i : Fin n) : ¬ Link network i i := by
  rintro ⟨l, hl, hs⟩
  simp only [noSelfLinks, List.all_eq_true, List.mem_finRange, true_implies,
    Array.all_eq_true', bne_iff_ne, ne_eq] at h
  exact h i l hl hs

theorem mem_bothWays {F : List (Fin n × Fin n)} {x : Fin n × Fin n} :
    x ∈ bothWays network F ↔ x ∈ F ∨ (x.2, x.1) ∈ F := by
  obtain ⟨a, b⟩ := x
  simp only [bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false]
  constructor
  · rintro ⟨⟨i, j⟩, hij, h | h⟩
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .inl hij
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .inr hij
  · rintro (h | h)
    · exact ⟨(a, b), h, .inl rfl⟩
    · exact ⟨(b, a), h, .inr rfl⟩

theorem connected_of_cert {p S W op} (Fs : Facts p S W op) (hself : noSelfLinks = true)
    (F : List (Fin n × Fin n)) (hF : ∀ l ∈ F, Link network l.1 l.2)
    (hk : F.length + W.length ≤ 7) (e : Fin n) (cs : List (Fin n × Fin n))
    (hc : certOk op e cs = true) :
    Connected (avoiding Root.links (bothWays network F) (graph Fs).roots)
      (avoiding Edge.links (bothWays network F) (graph Fs).edges) e true := by
  simp only [certOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨hlen, hpw⟩, hall⟩ := hc
  let ys : List ((Fin n × Fin n) ⊕ Fin n) := F.map .inl ++ W.map .inr
  obtain ⟨⟨c, a⟩, hx, hfree⟩ := exists_untouched (Touch e) (touch_disj e) ys cs hpw
    (by simp [ys]; omega)
  obtain ⟨⟨⟨⟨hcore, hca⟩, hae⟩, hne1⟩, hne2⟩ := hall _ hx
  simp only [ne_eq] at hne1 hne2
  have hnoself : ∀ v, (v, v) ∉ bothWays network F := by
    intro v hv
    rcases mem_bothWays.mp hv with h | h <;> exact not_link_self hself v (hF _ h)
  have hlink : ∀ u v, (∀ y ∈ ys, Touch e y (c, a) = false) →
      Touch e (.inl (u, v)) (c, a) = true → (u, v) ∉ F := by
    intro u v hf ht huv
    have := hf (.inl (u, v)) (by simp [ys, huv])
    rw [ht] at this; cases this
  have hnot : ∀ u v, Touch e (.inl (u, v)) (c, a) = true → Touch e (.inl (v, u)) (c, a) = true →
      (u, v) ∉ bothWays network F := by
    intro u v h1 h2 h
    rcases mem_bothWays.mp h with h | h
    · exact hlink u v hfree h1 h
    · exact hlink v u hfree h2 h
  have hW : c ∉ W := by
    intro hw
    have := hfree (.inr c) (by simp [ys, hw])
    simp [Touch] at this
  -- The conn roots of `c`, `a` and `e`.
  have hconn : ∀ v, Connected (avoiding Root.links (bothWays network F) (graph Fs).roots)
      (avoiding Edge.links (bothWays network F) (graph Fs).edges) v false := by
    intro v
    refine .root { router := v, concl := false } (mem_avoiding.mpr ⟨?_, by simp [Root.links]⟩)
      (by simp)
    exact List.mem_append_left _ (mem_connRoots.mpr ⟨rfl, rfl⟩)
  -- The core root.
  have hcr : Connected (avoiding Root.links (bothWays network F) (graph Fs).roots)
      (avoiding Edge.links (bothWays network F) (graph Fs).edges) c true := by
    refine .root { router := c, own := [false], concl := true }
      (mem_avoiding.mpr ⟨List.mem_append_right _ (mem_coreRoots.mpr ⟨hcore, hW, rfl, rfl⟩), ?_⟩)
      (by simp [hconn])
    simp only [Root.links, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      List.mem_singleton, forall_eq]
    exact hnoself c
  have hedge : ∀ u v, op u v = true → u ≠ v → (u, v) ∉ bothWays network F →
      Connected (avoiding Root.links (bothWays network F) (graph Fs).roots)
        (avoiding Edge.links (bothWays network F) (graph Fs).edges) u true →
      Connected (avoiding Root.links (bothWays network F) (graph Fs).roots)
        (avoiding Edge.links (bothWays network F) (graph Fs).edges) v true := by
    intro u v huv hne hnf hu
    refine .edge { src := u, prem := true, dst := v, own := [false], concl := true }
      (mem_avoiding.mpr ⟨mem_openEdges.mpr ⟨huv, hne, rfl, rfl, rfl⟩, ?_⟩) hu (by simp [hconn])
    simp only [Edge.links, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨hnf, hnoself v⟩
  refine hedge a e hae hne2 (hnot a e (by simp [Touch]) (by simp [Touch])) ?_
  exact hedge c a hca hne1 (hnot c a (by simp [Touch]) (by simp [Touch])) hcr

/-- **The theorem from the local facts and certificates.** -/
theorem of_facts {p S W op} (Fs : Facts p S W op) (hself : noSelfLinks = true)
    (pick : Fin n → List (Fin n × Fin n))
    (hcert : ∀ e, IsEdge network e → certOk op e (pick e) = true)
    (F : List (Fin n × Fin n)) (hF : ∀ l ∈ F, Link network l.1 l.2)
    (hk : F.length + W.length ≤ 7) :
    network.system.EventuallyStableExcept (bothWays network F) (Announced network p S W)
      network.init (External.Requirement network p S) := by
  let targets : List (Fin n × Bool) :=
    ((List.finRange n).filter fun e => decide (IsEdge network e)).map fun e => (e, true)
  refine (graph Fs).eventuallyStableExcept (fun v => Fs.inv_empty v) (bothWays network F)
    targets ?_ _ ?_
  · intro f hf
    simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hf
    obtain ⟨e, he, rfl⟩ := hf
    exact connected_of_cert Fs hself F hF hk e (pick e) (hcert e he)
  · intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hr => Fs.inv_req i (Y i) (hY i) r hr⟩
    exact Fs.edge_selects i (Y i) hi (hY i)
      (hQ (i, true) (by simp [targets, hi]))

end FatTree.Exits.K40.Trial
