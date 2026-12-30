import LeanBatfishLib.Lemmas.Theory.Protocol

/-!
# Indexed converges-before graphs

The CB-graphs of CB-Ver with several converged predicates per router.
A router `v` has a predicate `Q v i` for each index `i : I`. The indices name parts of the
router's state that converge at different times: typically one per prefix, `Q v p` saying
what `v`'s routing tables hold for `p`. With `I = Unit` this is the paper's method.

## Why several predicates

A router's routes to different prefixes depend on each other's routers in different
directions, and sometimes on its own routes to other prefixes. In iBGP over an IGP, router
`B` keeps a route to `p` from `A` only if `B` already has a route to `A`'s loopback, from the
IGP. One predicate per router would make `B`'s converged state depend on itself. With an index
per prefix, the proof shows first that `B` has the loopback route, then that it has `p`.

## The method

A proof gives

* an *invariant* `Inv v` for each router, which its state satisfies at every time;
* the *converged predicates* `Q v i`, each of which eventually holds forever;
* *CB-roots* (`Root`): router `v` reaches `Q v i` in every update, given some predicates of its
  own state (`own`);
* *CB-edges* (`Edge`): over the link from `u` to `v`, once `u` stays in `Q u i` (and `v`'s own
  state in its `own` predicates), `v` reaches `Q v j`.

As in the paper, every verification condition is about one router or one link. For an edge,
the message over its link is merged last, and what `v` built before it from its start and its
other links is described by the edge's `rest` (the paper uses the invariant: `rest e = Inv v`).
An edge whose router needs its own predicates says, in `rest`, what the start of the update
keeps of them. A root's `rootRest` likewise describes what its router builds from its start
and any links, and gives the root's conclusion (the paper: `rootRest r = Q r.router r.concl`).

A predicate `(v, i)` connected to the CB-roots through CB-edges (`Connected`) converges under
every fair schedule (`converges`), so a property that follows from the invariants and connected
predicates is eventually stable (`eventuallyStable`).

## Failures

A root or edge relies on links (`Root.links`, `Edge.links`): an edge on its link, and both on
the router's link to itself when they need its own predicates (the router reads its own state).
When some links fail, the predicates still connected without the roots and edges that rely on
them converge (`eventuallyStableExcept`). `tolerates` checks by computation that a predicate
stays connected whichever `k` links fail (`eventuallyStable_tolerates`).
-/

namespace LeanBatfish.Theory

namespace IndexedCBGraph

variable {n : Nat} {I : Type}

/-- A CB-root: router `router` reaches its predicate `concl` in every update in which its own
state satisfies the predicates `own`. -/
structure Root (n : Nat) (I : Type) where
  router : Fin n
  own : List I := []
  concl : I

/-- A CB-edge over the link from `src` to `dst`: once `src` stays in its predicate `prem`, and
`dst`'s own state in the predicates `own`, `dst` reaches its predicate `concl`. -/
structure Edge (n : Nat) (I : Type) where
  src : Fin n
  prem : I
  dst : Fin n
  own : List I := []
  concl : I

/-- The links a root relies on: the router's link to itself, to read its own predicates. -/
def Root.links (r : Root n I) : List (Fin n × Fin n) :=
  if r.own.isEmpty then [] else [(r.router, r.router)]

/-- The links an edge relies on: its link, and the router's link to itself if it needs its own
predicates. -/
def Edge.links (e : Edge n I) : List (Fin n × Fin n) :=
  (e.src, e.dst) :: if e.own.isEmpty then [] else [(e.dst, e.dst)]

/-- The predicates that the CB-roots `R` and CB-edges `E` connect: `Connected R E v i` says
that `Q v i` is derived from roots along edges. -/
inductive Connected (R : List (Root n I)) (E : List (Edge n I)) : Fin n → I → Prop
  | root (r : Root n I) : r ∈ R → (∀ j ∈ r.own, Connected R E r.router j) →
      Connected R E r.router r.concl
  | edge (e : Edge n I) : e ∈ E → Connected R E e.src e.prem →
      (∀ j ∈ e.own, Connected R E e.dst j) → Connected R E e.dst e.concl

/-! ## Failed links -/

/-- The elements of `l` that rely on no link in `F`. -/
def avoiding {α : Type} (links : α → List (Fin n × Fin n)) (F : List (Fin n × Fin n))
    (l : List α) : List α :=
  l.filter fun a => (links a).all fun x => decide (x ∉ F)

@[simp] theorem avoiding_nil {α : Type} (links : α → List (Fin n × Fin n)) (l : List α) :
    avoiding links [] l = l := by
  simp [avoiding]

theorem mem_avoiding {α : Type} {links : α → List (Fin n × Fin n)} {F : List (Fin n × Fin n)}
    {l : List α} {a : α} : a ∈ avoiding links F l ↔ a ∈ l ∧ ∀ x ∈ links a, x ∉ F := by
  simp [avoiding]

/-- Failing the links `F` that include `f` is failing `f`, then the others. -/
theorem avoiding_erase {α : Type} (links : α → List (Fin n × Fin n))
    {F : List (Fin n × Fin n)} {f : Fin n × Fin n} (hf : f ∈ F) (l : List α) :
    avoiding links F l = avoiding links (F.erase f) (avoiding links [f] l) := by
  simp only [avoiding, List.filter_filter]
  refine List.filter_congr fun a _ => ?_
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.mem_singleton]
  constructor
  · intro h
    exact ⟨fun x hx hxF => h x hx (List.mem_of_mem_erase hxF), fun x hx heq => h x hx (heq ▸ hf)⟩
  · intro ⟨h₂, h₁⟩ x hx hxF
    by_cases hxf : x = f
    · exact h₁ x hx hxf
    · exact h₂ x hx ((List.mem_erase_of_ne hxf).mpr hxF)

/-- Failing links that nothing in `l` relies on changes nothing. -/
theorem avoiding_eq_self {α : Type} {links : α → List (Fin n × Fin n)}
    {F : List (Fin n × Fin n)} {l : List α} (h : ∀ a ∈ l, ∀ x ∈ links a, x ∉ F) :
    avoiding links F l = l :=
  List.filter_eq_self.mpr fun a ha => by simpa using h a ha

/-! ## Connectivity by computation -/

variable [DecidableEq I]

/-- One round: add the conclusions of the roots and edges whose premises are known. -/
def grow (R : List (Root n I)) (E : List (Edge n I)) (known : List (Fin n × I)) :
    List (Fin n × I) :=
  known ++
    (R.filter fun r => r.own.all fun j => decide ((r.router, j) ∈ known)).map
      (fun r => (r.router, r.concl)) ++
    (E.filter fun e => decide ((e.src, e.prem) ∈ known) &&
      e.own.all fun j => decide ((e.dst, j) ∈ known)).map (fun e => (e.dst, e.concl))

/-- The predicates derived in `k` rounds. -/
def closure (R : List (Root n I)) (E : List (Edge n I)) : Nat → List (Fin n × I)
  | 0 => []
  | k + 1 => grow R E (closure R E k)

/-- Whether `Q v i` is connected, by computation. A round that adds nothing is a fixed point,
and every other round adds the conclusion of a root or an edge, so `R.length + E.length` rounds
suffice. -/
def connected (R : List (Root n I)) (E : List (Edge n I)) (v : Fin n) (i : I) : Bool :=
  decide ((v, i) ∈ closure R E (R.length + E.length))

theorem connected_of_mem_closure {R : List (Root n I)} {E : List (Edge n I)} :
    ∀ {k : Nat} {v : Fin n} {i : I}, (v, i) ∈ closure R E k → Connected R E v i := by
  intro k
  induction k with
  | zero => intro v i h; simp [closure] at h
  | succ k ih =>
    intro v i h
    simp only [closure, grow, List.mem_append, List.mem_map, List.mem_filter, List.all_eq_true,
      decide_eq_true_eq, Bool.and_eq_true, Prod.mk.injEq] at h
    rcases h with (h | ⟨r, ⟨hr, hown⟩, rfl, rfl⟩) | ⟨e, ⟨he, hprem, hown⟩, rfl, rfl⟩
    · exact ih h
    · exact .root r hr fun j hj => ih (hown j hj)
    · exact .edge e he (ih hprem) fun j hj => ih (hown j hj)

theorem Connected.of_connected {R : List (Root n I)} {E : List (Edge n I)} {v : Fin n} {i : I}
    (h : connected R E v i = true) : Connected R E v i :=
  connected_of_mem_closure (of_decide_eq_true h)

/-- The links that the roots `R` and edges `E` rely on. -/
def linksOf (R : List (Root n I)) (E : List (Edge n I)) : List (Fin n × Fin n) :=
  R.flatMap Root.links ++ E.flatMap Edge.links

/-- Whether `Q v i` stays connected when any `k` links fail, by computation: it is connected,
and it stays connected when any `k - 1` more links fail after any one link that a root or an
edge relies on fails. -/
def tolerates : List (Root n I) → List (Edge n I) → Nat → Fin n → I → Bool
  | R, E, 0, v, i => connected R E v i
  | R, E, k + 1, v, i => connected R E v i && (linksOf R E).all fun f =>
      tolerates (avoiding Root.links [f] R) (avoiding Edge.links [f] E) k v i

/-- `tolerates` is sound: `Q v i` is connected without the roots and edges that rely on the
links of any `F` of at most `k` links. -/
theorem tolerates_sound {v : Fin n} {i : I} :
    ∀ (k : Nat) (R : List (Root n I)) (E : List (Edge n I)) (F : List (Fin n × Fin n)),
      tolerates R E k v i = true → F.length ≤ k →
      Connected (avoiding Root.links F R) (avoiding Edge.links F E) v i := by
  intro k
  induction k with
  | zero =>
    intro R E F h hF
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hF), avoiding_nil, avoiding_nil]
    exact Connected.of_connected h
  | succ k ih =>
    intro R E F h hF
    simp only [tolerates, Bool.and_eq_true, List.all_eq_true] at h
    by_cases hf : ∃ f ∈ F, f ∈ linksOf R E
    · -- A failed link `f` is relied on: fail it first, then the rest.
      obtain ⟨f, hfF, hfl⟩ := hf
      have hrest := ih _ _ (F.erase f) (h.2 f hfl)
        (by rw [List.length_erase_of_mem hfF]; omega)
      rw [avoiding_erase Root.links hfF, avoiding_erase Edge.links hfF]
      exact hrest
    · -- No failed link is relied on.
      have hR : avoiding Root.links F R = R := avoiding_eq_self fun r hr x hx hxF =>
        hf ⟨x, hxF, List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, hx⟩)⟩
      have hE : avoiding Edge.links F E = E := avoiding_eq_self fun e he x hx hxF =>
        hf ⟨x, hxF, List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hx⟩)⟩
      rw [hR, hE]
      exact Connected.of_connected h.1

end IndexedCBGraph

open IndexedCBGraph in
/-- An indexed CB-graph proof for a protocol `P` whose routers receive inputs satisfying `Adm`,
with converged predicates indexed by `I`: the invariants, the converged predicates, the CB-roots
and CB-edges, and the verification conditions, each about one router or one link. -/
structure IndexedCBGraph {n : Nat} (P : Protocol n) (Adm : Fin n → P.Input → Prop)
    (I : Type) where
  /-- The invariant of each router. -/
  Inv : Fin n → P.State → Prop
  /-- The converged predicates: `Q v i` is predicate `i` of router `v`. -/
  Q : Fin n → I → P.State → Prop
  /-- The CB-roots. -/
  roots : List (Root n I)
  /-- The CB-edges. -/
  edges : List (Edge n I)
  /-- For each root, what its router builds during an update: from the start of its update and
  every link. -/
  rootRest : Root n I → P.State → Prop
  /-- For each edge, what its router built before the edge's link is merged: from the start of
  its update and its other links. -/
  rest : Edge n I → P.State → Prop
  /-- The order of merges does not matter. -/
  comm : P.Commutes
  /-- A CB-edge is over a link: its router reads its source. -/
  edge_link : ∀ e ∈ edges, e.src ∈ P.nbrs e.dst
  /-- An update starts within the invariant. -/
  init_inv : ∀ v s x, Adm v x → Inv v s → Inv v (P.init v s x)
  /-- Merging a message keeps the invariant (`VC_inv`). -/
  merge_inv : ∀ v, ∀ u ∈ P.nbrs v, ∀ su sv, Inv u su → Inv v sv →
    Inv v (P.merge v sv (P.transfer u v su))
  /-- A CB-root's `rootRest` holds at the start of an update when its own state is in its
  `own` predicates... -/
  rootRest_init : ∀ r ∈ roots, ∀ s x, Adm r.router x → Inv r.router s →
    (∀ j ∈ r.own, Q r.router j s) → rootRest r (P.init r.router s x)
  /-- ... merging any message keeps it... -/
  rootRest_merge : ∀ r ∈ roots, ∀ u ∈ P.nbrs r.router, ∀ su sv, Inv u su → rootRest r sv →
    rootRest r (P.merge r.router sv (P.transfer u r.router su))
  /-- ... and it gives the root's conclusion (`VC_CBroot`; the paper's form has
  `rootRest r = Q r.router r.concl`). -/
  root : ∀ r ∈ roots, ∀ s, rootRest r s → Q r.router r.concl s
  /-- An edge's `rest` holds at the start of an update when the router's own state is in the
  edge's `own` predicates... -/
  rest_init : ∀ e ∈ edges, ∀ s x, Adm e.dst x → Inv e.dst s → (∀ j ∈ e.own, Q e.dst j s) →
    rest e (P.init e.dst s x)
  /-- ... and merging the message of any other link keeps it. -/
  rest_merge : ∀ e ∈ edges, ∀ u ∈ (P.nbrs e.dst).erase e.src, ∀ su sv, Inv u su → rest e sv →
    rest e (P.merge e.dst sv (P.transfer u e.dst su))
  /-- A CB-edge: merging the message of its source in its predicate `prem`, last, reaches the
  edge's conclusion (`VC_CBedge`). -/
  edge : ∀ e ∈ edges, ∀ su sv, Inv e.src su → Q e.src e.prem su → rest e sv →
    Q e.dst e.concl (P.merge e.dst sv (P.transfer e.src e.dst su))

namespace IndexedCBGraph

variable {n : Nat} {P : Protocol n} {Adm : Fin n → P.Input → Prop} {I : Type}
  (G : IndexedCBGraph P Adm I)

/-! ## One update -/

/-- An update keeps the invariant. -/
theorem update_inv {v : Fin n} {Y : Fin n → P.State} {x : P.Input} (hx : Adm v x)
    (hY : ∀ k, G.Inv k (Y k)) : G.Inv v (P.update v Y x) :=
  P.update_induction (G.Inv v) (G.init_inv v _ x hx (hY v))
    fun _ u hu hs => G.merge_inv v u hu _ _ (hY u) hs

/-- An update of a CB-root's router, whose own state is in the root's `own` predicates, reaches
the root's conclusion. -/
theorem update_root {r : Root n I} (hr : r ∈ G.roots) {Y : Fin n → P.State} {x : P.Input}
    (hx : Adm r.router x) (hY : ∀ k, G.Inv k (Y k))
    (hown : ∀ j ∈ r.own, G.Q r.router j (Y r.router)) :
    G.Q r.router r.concl (P.update r.router Y x) :=
  G.root r hr _ <| P.update_induction (G.rootRest r) (G.rootRest_init r hr _ x hx (hY _) hown)
    fun _ u hu hs => G.rootRest_merge r hr u hu _ _ (hY u) hs

/-- An update of a CB-edge's router that reads the edge's source in its premise, and its own
state in the edge's `own` predicates, reaches the edge's conclusion: merge the message from the
source last. -/
theorem update_edge {e : Edge n I} (he : e ∈ G.edges) {Y : Fin n → P.State} {x : P.Input}
    (hx : Adm e.dst x) (hY : ∀ k, G.Inv k (Y k)) (hsrc : G.Q e.src e.prem (Y e.src))
    (hown : ∀ j ∈ e.own, G.Q e.dst j (Y e.dst)) :
    G.Q e.dst e.concl (P.update e.dst Y x) := by
  rw [P.update_eq_merge G.comm (G.edge_link e he)]
  refine G.edge e he _ _ (hY _) hsrc ?_
  exact Protocol.foldl_induction _ (G.rest e) _ _ (G.rest_init e he _ x hx (hY _) hown)
    fun _ w hw hs => G.rest_merge e he w hw _ _ (hY w) hs

/-! ## Runs -/

/-- The invariant holds at every time. -/
theorem invariant {X : Fin n → P.State} (hX : ∀ v, G.Inv v (X v)) (ψ : Schedule n)
    (env : P.toSystem.Env) (henv : ∀ t v, Adm v (env t v)) :
    ∀ t v, G.Inv v (P.toSystem.run ψ env X t v) :=
  P.toSystem.run_invariant_adm Adm G.Inv X hX (fun _ _ _ hx hY => G.update_inv hx hY) ψ env henv

/-- Predicate `i` of router `v` *converges* in a run: from some time on, it holds forever. -/
def Converges (ψ : Schedule n) (env : P.toSystem.Env) (X : Fin n → P.State) (v : Fin n)
    (i : I) : Prop :=
  ∃ T, ∀ t, T ≤ t → G.Q v i (P.toSystem.run ψ env X t v)

/-- Once the predicates `own` of router `v` converge and `v` reads its own state freshly (when
there are any), what `v` reads of itself eventually satisfies them all. -/
theorem own_eventually {ψ : Schedule n} {env : P.toSystem.Env} {X : Fin n → P.State}
    {v : Fin n} {own : List I} (hfresh : own ≠ [] → ψ.Fresh v v)
    (hown : ∀ j ∈ own, G.Converges ψ env X v j) :
    ∃ T, ∀ s, T ≤ s → ∀ j ∈ own, G.Q v j (P.toSystem.run ψ env X (ψ.dataTime s v v) v) := by
  by_cases h : own = []
  · exact ⟨0, by simp [h]⟩
  · obtain ⟨T₀, hT₀⟩ := exists_bound own (fun j t => G.Q v j (P.toSystem.run ψ env X t v)) hown
    obtain ⟨T₁, hT₁⟩ := hfresh h T₀
    exact ⟨T₁, fun s hs j hj => hT₀ j hj _ (hT₁ s hs)⟩

/-- A CB-root (the paper's `cbroot`): if its router keeps updating, reads itself freshly, and
its `own` predicates converge, its conclusion converges. -/
theorem root_converges {X : Fin n → P.State} (hX : ∀ v, G.Inv v (X v)) {ψ : Schedule n}
    {env : P.toSystem.Env} (henv : ∀ t v, Adm v (env t v)) {r : Root n I} (hr : r ∈ G.roots)
    (hlive : ψ.Live r.router) (hfresh : r.own ≠ [] → ψ.Fresh r.router r.router)
    (hown : ∀ j ∈ r.own, G.Converges ψ env X r.router j) :
    G.Converges ψ env X r.router r.concl := by
  obtain ⟨T, hT⟩ := G.own_eventually hfresh hown
  refine P.eventually_of_updates _ hlive T fun s hs ha => ?_
  rw [P.run_active ha]
  exact G.update_root hr (henv _ _) (fun k => G.invariant hX ψ env henv _ k)
    (hT (s + 1) (by omega))

/-- A CB-edge (the paper's `cbedge`): if its source's premise and its router's `own` predicates
converge, its router keeps updating, and the links it relies on work, its conclusion
converges. -/
theorem edge_converges {X : Fin n → P.State} (hX : ∀ v, G.Inv v (X v)) {ψ : Schedule n}
    {env : P.toSystem.Env} (henv : ∀ t v, Adm v (env t v)) {e : Edge n I} (he : e ∈ G.edges)
    (hlive : ψ.Live e.dst) (hfresh : ψ.Fresh e.dst e.src)
    (hfreshOwn : e.own ≠ [] → ψ.Fresh e.dst e.dst)
    (hsrc : G.Converges ψ env X e.src e.prem) (hown : ∀ j ∈ e.own, G.Converges ψ env X e.dst j) :
    G.Converges ψ env X e.dst e.concl := by
  obtain ⟨T₀, hT₀⟩ := hsrc
  obtain ⟨T₁, hT₁⟩ := hfresh T₀
  obtain ⟨T₂, hT₂⟩ := G.own_eventually hfreshOwn hown
  refine P.eventually_of_updates _ hlive (max T₁ T₂) fun s hs ha => ?_
  rw [P.run_active ha]
  exact G.update_edge he (henv _ _) (fun k => G.invariant hX ψ env henv _ k)
    (hT₀ _ (hT₁ (s + 1) (by omega))) (hT₂ (s + 1) (by omega))

/-- **Connected CB-graph theorem** (the paper's Theorems 1 and 2): under a schedule that is
fair except on the links in `F`, every predicate connected without the roots and edges that
rely on those links converges. -/
theorem converges {X : Fin n → P.State} (hX : ∀ v, G.Inv v (X v)) {ψ : Schedule n}
    {F : List (Fin n × Fin n)} (hψ : ψ.FairExcept F) {env : P.toSystem.Env}
    (henv : ∀ t v, Adm v (env t v)) {v : Fin n} {i : I}
    (hv : Connected (avoiding Root.links F G.roots) (avoiding Edge.links F G.edges) v i) :
    G.Converges ψ env X v i := by
  induction hv with
  | root r hr _ ih =>
    obtain ⟨hr, hlinks⟩ := mem_avoiding.mp hr
    refine G.root_converges hX henv hr (hψ.1 _) (fun h => hψ.2 _ _ (hlinks _ ?_)) ih
    simp [Root.links, List.isEmpty_iff, h]
  | edge e he _ _ ihsrc ihown =>
    obtain ⟨he, hlinks⟩ := mem_avoiding.mp he
    refine G.edge_converges hX henv he (hψ.1 _) (hψ.2 _ _ (hlinks _ (by simp [Edge.links])))
      (fun h => hψ.2 _ _ (hlinks _ ?_)) ihsrc ihown
    simp [Edge.links, List.isEmpty_iff, h]

/-! ## Properties -/

/-- **Fault tolerance**, for given failed links `F`: if the predicates in `targets` stay
connected without the roots and edges that rely on `F`, and `φ` follows from the invariants and
those predicates, then `φ` is eventually stable even when the links in `F` fail. -/
theorem eventuallyStableExcept {X : Fin n → P.State} (hX : ∀ v, G.Inv v (X v))
    (F : List (Fin n × Fin n)) (targets : List (Fin n × I))
    (hconn : ∀ f ∈ targets,
      Connected (avoiding Root.links F G.roots) (avoiding Edge.links F G.edges) f.1 f.2)
    (φ : (Fin n → P.State) → Prop)
    (hφ : ∀ Y : Fin n → P.State, (∀ v, G.Inv v (Y v)) →
      (∀ f ∈ targets, G.Q f.1 f.2 (Y f.1)) → φ Y) :
    P.toSystem.EventuallyStableExcept F Adm X φ := by
  intro ψ hψ env henv
  obtain ⟨T, hT⟩ := exists_bound targets
    (fun f t => G.Q f.1 f.2 (P.toSystem.run ψ env X t f.1))
    fun f hf => G.converges hX hψ henv (hconn f hf)
  exact ⟨T, fun t ht => hφ _ (fun v => G.invariant hX ψ env henv t v)
    fun f hf => hT f hf t ht⟩

/-- **CB-graph soundness** (the paper's Theorem 3): if the predicates in `targets` are
connected and `φ` follows from the invariants and those predicates, `φ` is eventually stable. -/
theorem eventuallyStable {X : Fin n → P.State} (hX : ∀ v, G.Inv v (X v))
    (targets : List (Fin n × I)) (hconn : ∀ f ∈ targets, Connected G.roots G.edges f.1 f.2)
    (φ : (Fin n → P.State) → Prop)
    (hφ : ∀ Y : Fin n → P.State, (∀ v, G.Inv v (Y v)) →
      (∀ f ∈ targets, G.Q f.1 f.2 (Y f.1)) → φ Y) :
    P.toSystem.EventuallyStable Adm X φ := by
  intro ψ hψ env henv
  exact G.eventuallyStableExcept hX [] targets (by simpa using hconn) φ hφ ψ
    (hψ.fairExcept []) env henv

/-- **Fault tolerance with up to `k` failures** (the paper's Theorem 2), checked by
computation: if every predicate in `targets` tolerates `k` failed links, `φ` is eventually
stable whichever `k` links fail. -/
theorem eventuallyStable_tolerates [DecidableEq I] {X : Fin n → P.State}
    (hX : ∀ v, G.Inv v (X v)) (targets : List (Fin n × I)) (k : Nat)
    (htol : ∀ f ∈ targets, tolerates G.roots G.edges k f.1 f.2 = true)
    (φ : (Fin n → P.State) → Prop)
    (hφ : ∀ Y : Fin n → P.State, (∀ v, G.Inv v (Y v)) →
      (∀ f ∈ targets, G.Q f.1 f.2 (Y f.1)) → φ Y)
    (F : List (Fin n × Fin n)) (hF : F.length ≤ k) :
    P.toSystem.EventuallyStableExcept F Adm X φ :=
  G.eventuallyStableExcept hX F targets
    (fun f hf => tolerates_sound k G.roots G.edges F (htol f hf) hF) φ hφ

end IndexedCBGraph

end LeanBatfish.Theory
