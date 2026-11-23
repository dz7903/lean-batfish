import LeanBatfishLib.Lemmas.Theory.Dynamics

/-!
# Converges-before graphs (CB-graphs)

The proof method of CB-Ver (Zhang, Alberdingk Thijm, Walker and Gupta, "CB-Ver: A Stable
Foundation for Modular Network Control Plane Verification", FMCAD 2026) for
*eventually-stable* properties (`System.EventuallyStable`): properties that hold from some
time on, forever, under every fair schedule.

## The method

A proof gives

* an *invariant* `I`: a property of each router's state that holds at every time;
* *facts* `Q`: properties of single routers' states, the *abstract converged states*. The
  property to prove must follow from `I` and the facts about the routers it concerns;
* a *CB-graph*: CB-edges between facts. A CB-edge says that its conclusion holds as soon as
  its router updates reading states in which its premises hold. A CB-edge with no premises
  is a *CB-root*: its conclusion holds after any update.

Every obligation is local: it is about one update of one router, from any states that
satisfy the invariant (`CBGraph.inv`, `CBGraph.edge`). The graph then gives convergence:
if every fact the property needs is *connected* (derived from the CB-roots along CB-edges,
`CBGraph.Connected`), then under a fair schedule each such fact eventually holds forever
(`CBGraph.converges`), so the property does (`CBGraph.eventuallyStable`). Connectivity can
be checked by computation (`CBGraph.connected`).

The reason is the paper's: once the premises of a CB-edge hold forever, the router of its
conclusion eventually reads only states in which they hold (fairness: what it reads becomes
arbitrarily recent), and from its next update on, the conclusion holds after every update.

## Relation to the paper

The paper's network holds one route per node, and a node's update chooses the best of its
own initial route and what its neighbors send through the edges' transfer functions. Here an
update is any function of the states the router reads and of its input from outside the
network (`System.update`). Accordingly:

* A CB-root's obligation is that its fact holds after any update from states satisfying the
  invariant. In the paper's model this follows from its two root conditions (the initial route
  satisfies `Q`, and choosing it against any neighbor's route keeps `Q`).
* A CB-edge `(u, v)`'s obligation is that `Q v` holds after an update of `v` from states that
  satisfy the invariant and in which `u` satisfies `Q u`. In the paper's model this follows
  from its edge condition (`Q u su ∧ I v sv → Q v (sv ⊓ f su)`) and its invariant
  conditions, because the choice is a meet.
* A CB-edge may have several premises, and a router several facts. A premise may be a fact
  about the updating router itself (about the state it read of itself, such as which routes
  its main RIB already resolves). The paper's graph, one fact per router and edges with one
  premise, is `SimpleCBGraph`.
* What routers receive from outside the network is arbitrary, within `Adm`.
* Failures are as in the paper (its Theorem 2): a link fails when its receiver keeps reading
  old states of its sender forever (`Schedule.FairExcept`). Facts that stay connected
  without the failed links still converge (`CBGraph.converges`).
-/

namespace LeanBatfish.Theory

namespace Schedule

variable {n : Nat} (ψ : Schedule n)

/-- Router `i` updates infinitely often. -/
def Live (i : Fin n) : Prop := ∀ t, ∃ t', t < t' ∧ ψ.active t' i = true

/-- The link from router `k` to router `i` does not fail: what `i` reads of `k` eventually
becomes arbitrarily recent. -/
def Fresh (i k : Fin n) : Prop := ∀ t, ∃ t', ∀ s, t' ≤ s → t ≤ ψ.dataTime s i k

/-- Fair except on the links in `F`, where `(i, k) ∈ F` is the link from `k` to `i`: every
router updates infinitely often, and every other link is fresh (the paper's
`FairWithFailure`). -/
def FairExcept (F : List (Fin n × Fin n)) : Prop :=
  (∀ i, ψ.Live i) ∧ ∀ i k, (i, k) ∉ F → ψ.Fresh i k

theorem Fair.fairExcept {ψ : Schedule n} (h : ψ.Fair) (F : List (Fin n × Fin n)) :
    ψ.FairExcept F :=
  ⟨fun i => h.1 i, fun i k _ => h.2 i k⟩

end Schedule

namespace CBGraph

/-- A fact about one router: its fact number `idx`. -/
structure Fact (n : Nat) where
  router : Fin n
  idx : Nat := 0
  deriving DecidableEq, Repr

/-- A CB-edge: `concl` holds as soon as its router updates reading states in which every
premise holds. With no premises, it is a CB-root. -/
structure Edge (n : Nat) where
  prem : List (Fact n)
  concl : Fact n
  deriving DecidableEq, Repr

variable {n : Nat}

/-- The facts that the CB-edges `E` connect to the CB-roots. -/
inductive Connected (E : List (Edge n)) : Fact n → Prop
  | edge (e : Edge n) : e ∈ E → (∀ p ∈ e.prem, Connected E p) → Connected E e.concl

/-- The CB-edges of `E` that rely on no link in `F`: no premise is about a router whose link
to the edge's router is in `F`. -/
def avoiding (F : List (Fin n × Fin n)) (E : List (Edge n)) : List (Edge n) :=
  E.filter fun e => e.prem.all fun p => decide ((e.concl.router, p.router) ∉ F)

@[simp] theorem avoiding_nil (E : List (Edge n)) : avoiding [] E = E := by
  simp [avoiding]

/-! ### Checking connectivity by computation -/

/-- One round: add the conclusions of the edges whose premises are all known. -/
def grow (E : List (Edge n)) (known : List (Fact n)) : List (Fact n) :=
  known ++ ((E.filter fun e => decide (e.concl ∉ known) && e.prem.all fun p => decide (p ∈ known)).map
    (·.concl))

/-- The facts derived in `k` rounds. -/
def closure (E : List (Edge n)) : Nat → List (Fact n)
  | 0 => []
  | k + 1 => grow E (closure E k)

/-- Whether `f` is connected, by computation: every round before a fixed point adds a fact,
and only conclusions of edges can be added, so `E.length` rounds suffice. -/
def connected (E : List (Edge n)) (f : Fact n) : Bool := decide (f ∈ closure E E.length)

theorem connected_of_mem_closure {E : List (Edge n)} :
    ∀ {k : Nat} {f : Fact n}, f ∈ closure E k → Connected E f := by
  intro k
  induction k with
  | zero => intro f h; simp [closure] at h
  | succ k ih =>
    intro f h
    simp only [closure, grow, List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true,
      List.all_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨e, ⟨he, -, hprem⟩, rfl⟩
    · exact ih h
    · exact .edge e he fun p hp => ih (hprem p hp)

theorem Connected.of_connected {E : List (Edge n)} {f : Fact n} (h : connected E f = true) :
    Connected E f :=
  connected_of_mem_closure (of_decide_eq_true h)

end CBGraph

open CBGraph in
/-- A CB-graph proof for a routing system `S` whose routers receive inputs satisfying `Adm`:
an invariant, facts, CB-edges, and the local obligations. -/
structure CBGraph {n : Nat} (S : System n) (Adm : Fin n → S.Input → Prop) where
  /-- The invariant of each router. -/
  I : Fin n → S.State → Prop
  /-- The facts: what each fact says of its router's state. -/
  Q : Fact n → S.State → Prop
  /-- The CB-edges, CB-roots included. -/
  edges : List (Edge n)
  /-- An update keeps the invariant (the paper's `VC_inv`). -/
  inv : ∀ i (Y : S.States) x, Adm i x → (∀ k, I k (Y k)) → I i (S.update i Y x)
  /-- An update of the router of a CB-edge's conclusion, reading states in which the
  invariant and the edge's premises hold, establishes the conclusion (`VC_CBroot` when there
  are no premises, `VC_CBedge` otherwise). -/
  edge : ∀ e ∈ edges, ∀ (Y : S.States) x, Adm e.concl.router x → (∀ k, I k (Y k)) →
    (∀ p ∈ e.prem, Q p (Y p.router)) → Q e.concl (S.update e.concl.router Y x)

namespace CBGraph

variable {n : Nat} {S : System n} {Adm : Fin n → S.Input → Prop} (G : CBGraph S Adm)

/-- The invariant holds at every time. -/
theorem invariant {X : S.States} (hX : ∀ i, G.I i (X i)) (ψ : Schedule n) (env : S.Env)
    (henv : ∀ t i, Adm i (env t i)) : ∀ t i, G.I i (S.run ψ env X t i) :=
  S.run_invariant_adm Adm G.I X hX G.inv ψ env henv

/-- A fact *converges* in a run: from some time on, it holds forever (the paper's abstract
convergence). -/
def Converges (ψ : Schedule n) (env : S.Env) (X : S.States) (f : Fact n) : Prop :=
  ∃ T, ∀ t, T ≤ t → G.Q f (S.run ψ env X t f.router)

/-- If each element of a list eventually satisfies `P` forever, they all do from a common
time on. -/
theorem exists_bound {α : Type} (l : List α) (P : α → Nat → Prop)
    (h : ∀ a ∈ l, ∃ T, ∀ t, T ≤ t → P a t) : ∃ T, ∀ a ∈ l, ∀ t, T ≤ t → P a t := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨T₁, h₁⟩ := h a (List.mem_cons_self ..)
    obtain ⟨T₂, h₂⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨max T₁ T₂, fun b hb t ht => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h₁ t (Nat.le_trans (Nat.le_max_left ..) ht)
    · exact h₂ b hb t (Nat.le_trans (Nat.le_max_right ..) ht)

/-- One CB-edge: if its premises converge, its router updates infinitely often, and its links
from the premises' routers are fresh, its conclusion converges (the paper's `cbedge`). -/
theorem edge_converges {X : S.States} (hX : ∀ i, G.I i (X i)) {ψ : Schedule n} {env : S.Env}
    (henv : ∀ t i, Adm i (env t i)) {e : Edge n} (he : e ∈ G.edges)
    (hlive : ψ.Live e.concl.router)
    (hfresh : ∀ p ∈ e.prem, ψ.Fresh e.concl.router p.router)
    (hprem : ∀ p ∈ e.prem, G.Converges ψ env X p) : G.Converges ψ env X e.concl := by
  obtain ⟨T₀, hT₀⟩ := exists_bound e.prem (fun p t => G.Q p (S.run ψ env X t p.router)) hprem
  obtain ⟨T₁, hT₁⟩ := exists_bound e.prem
    (fun p s => T₀ ≤ ψ.dataTime s e.concl.router p.router) fun p hp => hfresh p hp T₀
  -- An update after `T₁` reads states in which the premises hold.
  have key : ∀ s, T₁ < s + 1 → ψ.active (s + 1) e.concl.router = true →
      G.Q e.concl (S.run ψ env X (s + 1) e.concl.router) := by
    intro s hs ha
    rw [System.run]
    simp only [ha, ↓reduceIte]
    exact G.edge e he _ _ (henv _ _) (fun k => G.invariant hX ψ env henv _ k)
      fun p hp => hT₀ p hp _ (hT₁ p hp (s + 1) (by omega))
  obtain ⟨t₀, ht₀, hact⟩ := hlive T₁
  refine ⟨t₀, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero =>
    obtain ⟨s, hs⟩ : ∃ s, t₀ = s + 1 := ⟨t₀ - 1, by omega⟩
    rw [Nat.add_zero, hs]
    exact key s (by omega) (hs ▸ hact)
  | succ d ih =>
    by_cases ha : ψ.active (t₀ + d + 1) e.concl.router = true
    · exact key (t₀ + d) (by omega) ha
    · rw [← Nat.add_assoc, System.run]
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact ih (Nat.le_add_right ..)

/-- **Connected CB-graph theorem** (the paper's Theorems 1 and 2): under a schedule that is
fair except on the links `F`, every fact connected without those links converges. -/
theorem converges {X : S.States} (hX : ∀ i, G.I i (X i)) {ψ : Schedule n}
    {F : List (Fin n × Fin n)} (hψ : ψ.FairExcept F) {env : S.Env}
    (henv : ∀ t i, Adm i (env t i)) {f : Fact n} (hf : Connected (avoiding F G.edges) f) :
    G.Converges ψ env X f := by
  induction hf with
  | edge e he _ ih =>
    have he' := List.mem_filter.mp he
    refine G.edge_converges hX henv he'.1 (hψ.1 _) (fun p hp => hψ.2 _ _ ?_) ih
    have hall := he'.2
    simp only [List.all_eq_true, decide_eq_true_eq] at hall
    exact hall p hp

/-- **CB-graph soundness** (the paper's Theorem 3): if the invariant holds initially, the
facts in `targets` are connected, and `P` follows from the invariant and these facts, then
`P` is eventually stable. -/
theorem eventuallyStable {X : S.States} (hX : ∀ i, G.I i (X i)) (targets : List (Fact n))
    (hconn : ∀ f ∈ targets, Connected G.edges f) (P : S.States → Prop)
    (hP : ∀ Y : S.States, (∀ i, G.I i (Y i)) → (∀ f ∈ targets, G.Q f (Y f.router)) → P Y) :
    S.EventuallyStable Adm X P := by
  intro ψ hψ env henv
  obtain ⟨T, hT⟩ := exists_bound targets (fun f t => G.Q f (S.run ψ env X t f.router))
    fun f hf => G.converges hX (hψ.fairExcept []) henv (by rw [avoiding_nil]; exact hconn f hf)
  exact ⟨T, fun t ht => hP _ (fun i => G.invariant hX ψ env henv t i) fun f hf => hT f hf t ht⟩

/-- **Fault tolerance** (the paper's Theorem 2): if the facts in `targets` stay connected
without any `k` links, `P` eventually holds forever under every schedule that is fair except
on at most `k` links. -/
theorem eventually_with_failures {X : S.States} (hX : ∀ i, G.I i (X i))
    (targets : List (Fact n)) (k : Nat)
    (hconn : ∀ F : List (Fin n × Fin n), F.length ≤ k →
      ∀ f ∈ targets, Connected (avoiding F G.edges) f)
    (P : S.States → Prop)
    (hP : ∀ Y : S.States, (∀ i, G.I i (Y i)) → (∀ f ∈ targets, G.Q f (Y f.router)) → P Y)
    (ψ : Schedule n) (F : List (Fin n × Fin n)) (hF : F.length ≤ k) (hψ : ψ.FairExcept F)
    (env : S.Env) (henv : ∀ t i, Adm i (env t i)) :
    ∃ T, ∀ t, T ≤ t → P (S.run ψ env X t) := by
  obtain ⟨T, hT⟩ := exists_bound targets (fun f t => G.Q f (S.run ψ env X t f.router))
    fun f hf => G.converges hX hψ henv (hconn F hF f hf)
  exact ⟨T, fun t ht => hP _ (fun i => G.invariant hX ψ env henv t i) fun f hf => hT f hf t ht⟩

end CBGraph

/-! ## The paper's CB-graphs

One abstract converged state per router, CB-roots, and CB-edges between routers. -/

/-- A CB-graph as in the paper: an invariant `I` and an abstract converged state `Q` per
router, CB-roots, and CB-edges `(u, v)`, read "`u` converges before `v`". -/
structure SimpleCBGraph {n : Nat} (S : System n) (Adm : Fin n → S.Input → Prop) where
  I : Fin n → S.State → Prop
  Q : Fin n → S.State → Prop
  roots : List (Fin n)
  edges : List (Fin n × Fin n)
  /-- An update keeps the invariant (`VC_inv`). -/
  inv : ∀ i (Y : S.States) x, Adm i x → (∀ k, I k (Y k)) → I i (S.update i Y x)
  /-- A CB-root reaches `Q` with any update (`VC_CBroot`). -/
  root : ∀ v ∈ roots, ∀ (Y : S.States) x, Adm v x → (∀ k, I k (Y k)) → Q v (S.update v Y x)
  /-- A CB-edge `(u, v)`: an update of `v` reading `u` in `Q u` reaches `Q v` (`VC_CBedge`). -/
  edge : ∀ e ∈ edges, ∀ (Y : S.States) x, Adm e.2 x → (∀ k, I k (Y k)) → Q e.1 (Y e.1) →
    Q e.2 (S.update e.2 Y x)

namespace SimpleCBGraph

open CBGraph

variable {n : Nat} {S : System n} {Adm : Fin n → S.Input → Prop} (G : SimpleCBGraph S Adm)

/-- The CB-graph with fact `0` of each router. -/
def toCBGraph : CBGraph S Adm where
  I := G.I
  Q f := G.Q f.router
  edges := G.roots.map (fun v => ⟨[], ⟨v, 0⟩⟩) ++ G.edges.map (fun e => ⟨[⟨e.1, 0⟩], ⟨e.2, 0⟩⟩)
  inv := G.inv
  edge := by
    intro e he Y x hx hI hprem
    simp only [List.mem_append, List.mem_map] at he
    rcases he with ⟨v, hv, rfl⟩ | ⟨uv, huv, rfl⟩
    · exact G.root v hv Y x hx hI
    · exact G.edge uv huv Y x hx hI (hprem _ (List.mem_singleton_self _))

/-- The paper's correctness theorem for a simple CB-graph, with connectivity checked by
computation. -/
theorem eventuallyStable {X : S.States} (hX : ∀ i, G.I i (X i)) (targets : List (Fin n))
    (hconn : ∀ v ∈ targets, connected G.toCBGraph.edges ⟨v, 0⟩ = true) (P : S.States → Prop)
    (hP : ∀ Y : S.States, (∀ i, G.I i (Y i)) → (∀ v ∈ targets, G.Q v (Y v)) → P Y) :
    S.EventuallyStable Adm X P :=
  G.toCBGraph.eventuallyStable hX (targets.map fun v => ⟨v, 0⟩)
    (fun f hf => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hf
      exact Connected.of_connected (hconn v hv))
    P fun Y hI hQ => hP Y hI fun v hv => hQ ⟨v, 0⟩ (List.mem_map.mpr ⟨v, hv, rfl⟩)

end SimpleCBGraph

end LeanBatfish.Theory
