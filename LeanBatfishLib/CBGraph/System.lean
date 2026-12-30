import LeanBatfishLib.CBGraph.Chains
import LeanBatfishLib.Lemmas.Theory.SystemProtocol

/-!
# Indexed CB-graphs for any routing system

`IndexedCBGraph` works on a `Protocol`. A routing system whose update is one function of the
states its router reads, such as a Batfish snapshot (`LeanBatfish.Model.Network.system`), is a
protocol by `System.toProtocol`: messages are the senders' states, and merging one recomputes
the update from what has been heard so far. This file states the verification conditions of an
indexed CB-graph directly on the system's update (`SystemCBGraph`), builds the CB-graph on the
protocol from them (`SystemCBGraph.toIndexed`), and brings the conclusions back to the system.

The conditions are still about one router or one link:

* the invariant holds of `empty` (what an update reads of a router it has not heard from) and
  every update keeps it;
* a CB-root's router reaches its conclusion in any update in which its own state satisfies
  the root's `own` predicates, whatever it reads of the other routers within the invariant;
* a CB-edge's router reaches its conclusion in any update in which the edge's source satisfies
  the premise and its own state the edge's `own` predicates, whatever it reads of the other
  routers within the invariant.
-/

namespace LeanBatfish.Theory

open IndexedCBGraph LeanBatfish.Theory.System

/-- An indexed CB-graph for the system `S`, with verification conditions on its update. -/
structure SystemCBGraph {n : Nat} (S : System n) (Adm : Fin n → S.Input → Prop) (I : Type)
    (empty : S.State) where
  /-- The invariant of each router. -/
  Inv : Fin n → S.State → Prop
  /-- The converged predicates. -/
  Q : Fin n → I → S.State → Prop
  roots : List (Root n I)
  edges : List (Edge n I)
  /-- A CB-edge links two routers. -/
  edge_ne : ∀ e ∈ edges, e.src ≠ e.dst
  /-- What an update reads of a router it has not heard from satisfies the invariant. -/
  inv_empty : ∀ v, Inv v empty
  /-- Updates keep the invariant. -/
  inv_update : ∀ v Y x, Adm v x → (∀ w, Inv w (Y w)) → Inv v (S.update v Y x)
  /-- A CB-root. -/
  root_update : ∀ r ∈ roots, ∀ Y x, Adm r.router x → (∀ w, Inv w (Y w)) →
    (∀ j ∈ r.own, Q r.router j (Y r.router)) → Q r.router r.concl (S.update r.router Y x)
  /-- A CB-edge. -/
  edge_update : ∀ e ∈ edges, ∀ Y x, Adm e.dst x → (∀ w, Inv w (Y w)) →
    Q e.src e.prem (Y e.src) → (∀ j ∈ e.own, Q e.dst j (Y e.dst)) →
    Q e.dst e.concl (S.update e.dst Y x)

namespace SystemCBGraph

variable {n : Nat} {S : System n} {Adm : Fin n → S.Input → Prop} {I : Type} {empty : S.State}
  [DecidableEq S.State] (G : SystemCBGraph S Adm I empty)

/-- The invariant of a router's protocol state: the system's invariant of what it holds, of its
own state and of what it heard, and its input is admissible and gives what it holds. -/
def AccInv (v : Fin n) (a : S.Acc) : Prop :=
  G.Inv v a.cur ∧ G.Inv v a.own ∧ (∀ w s, a.slots w = .one s → G.Inv w s) ∧
    ∀ x, a.input = some x → Adm v x ∧ a.cur = S.update v (a.read empty v) x

omit [DecidableEq S.State] in
theorem read_inv {v : Fin n} {a : S.Acc} (hown : G.Inv v a.own)
    (hslots : ∀ w s, a.slots w = .one s → G.Inv w s) : ∀ w, G.Inv w (a.read empty v w) := by
  intro w
  unfold Acc.read
  split
  · rename_i hw; subst hw; exact hown
  · cases hs : a.slots w with
    | one s => exact hslots w s hs
    | empty => exact G.inv_empty w
    | many => exact G.inv_empty w

omit [DecidableEq S.State] in
theorem accInv_recompute {v : Fin n} {a : S.Acc} (hcur : G.Inv v a.cur) (hown : G.Inv v a.own)
    (hslots : ∀ w s, a.slots w = .one s → G.Inv w s) (hin : ∀ x, a.input = some x → Adm v x) :
    G.AccInv v (Acc.recompute empty v a) := by
  cases hx : a.input with
  | none =>
    unfold Acc.recompute; rw [hx]
    exact ⟨hcur, hown, hslots, by simp [hx]⟩
  | some x =>
    unfold Acc.recompute; rw [hx]
    refine ⟨G.inv_update v _ x (hin x hx) (G.read_inv hown hslots), hown, hslots, ?_⟩
    simp only [Option.some.injEq]
    rintro _ rfl
    exact ⟨hin x hx, rfl⟩

theorem accInv_init {v : Fin n} {s : S.Acc} {x : S.Input} (hx : Adm v x) (hs : G.AccInv v s) :
    G.AccInv v ((S.toProtocol empty).init v s x) :=
  G.accInv_recompute hs.1 hs.1 (by simp) (by simp only [Option.some.injEq]; rintro _ rfl; exact hx)

/-- Merging a message keeps what was heard within the invariant. -/
theorem slots_merge {a : S.Acc} {u : Fin n} {su : S.State} (hsu : G.Inv u su)
    (hslots : ∀ w s, a.slots w = .one s → G.Inv w s) :
    ∀ w s, (if w = u then (a.slots w).add su else a.slots w) = .one s → G.Inv w s := by
  intro w s h
  split at h
  · rename_i hw; subst hw
    cases ha : a.slots w with
    | empty => rw [ha] at h; simp only [Slot.add, Slot.one.injEq] at h; exact h ▸ hsu
    | one b =>
      rw [ha] at h
      simp only [Slot.add] at h
      split at h
      · simp only [Slot.one.injEq] at h; exact h ▸ hslots w b ha
      · cases h
    | many => rw [ha] at h; cases h
  · exact hslots w s h

theorem accInv_merge {v u : Fin n} {a su : S.Acc} (hsu : G.AccInv u su) (ha : G.AccInv v a) :
    G.AccInv v ((S.toProtocol empty).merge v a ((S.toProtocol empty).transfer u v su)) :=
  G.accInv_recompute ha.1 ha.2.1 (G.slots_merge hsu.1 ha.2.2.1) fun x hx => (ha.2.2.2 x hx).1

/-- **The CB-graph on the protocol.** -/
def toIndexed : IndexedCBGraph (S.toProtocol empty) Adm I where
  Inv := G.AccInv
  Q v i a := G.Q v i a.cur
  roots := G.roots
  edges := G.edges
  rootRest r a := G.AccInv r.router a ∧ a.input.isSome ∧ ∀ j ∈ r.own, G.Q r.router j a.own
  rest e a := G.AccInv e.dst a ∧ a.input.isSome ∧ a.slots e.src = .empty ∧
    ∀ j ∈ e.own, G.Q e.dst j a.own
  comm := toProtocol_commutes S empty
  edge_link e he := (mem_nbrs S empty).mpr (G.edge_ne e he)
  init_inv v s x hx hs := G.accInv_init hx hs
  merge_inv v u _ su sv hsu hsv := G.accInv_merge hsu hsv
  rootRest_init r _ s x hx hs hown := ⟨G.accInv_init hx hs, by simp, by simpa using hown⟩
  rootRest_merge r _ u _ su sv hsu h :=
    ⟨G.accInv_merge hsu h.1, by simpa using h.2.1, by simpa using h.2.2⟩
  root r hr a h := by
    obtain ⟨hinv, hin, hown⟩ := h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hin
    obtain ⟨hadm, hcur⟩ := hinv.2.2.2 x hx
    show G.Q r.router r.concl a.cur
    rw [hcur]
    refine G.root_update r hr _ x hadm (G.read_inv hinv.2.1 hinv.2.2.1) ?_
    simpa [Acc.read] using hown
  rest_init e _ s x hx hs hown := ⟨G.accInv_init hx hs, by simp, by simp, by simpa using hown⟩
  rest_merge e _ u hu su sv hsu h := by
    have hne : u ≠ e.src := ((nbrs_nodup S empty e.dst).mem_erase_iff.mp hu).1
    refine ⟨G.accInv_merge hsu h.1, by simpa using h.2.1, ?_, by simpa using h.2.2.2⟩
    simp [Ne.symm hne, h.2.2.1]
  edge e he su sv hsu hQ h := by
    obtain ⟨hinv, hin, hsrc, hown⟩ := h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hin
    have hadm := (hinv.2.2.2 x hx).1
    have hne := G.edge_ne e he
    show G.Q e.dst e.concl (Acc.recompute empty e.dst _).cur
    rw [Acc.recompute_cur_some (by simpa using hx)]
    refine G.edge_update e he _ x hadm (G.read_inv hinv.2.1 (G.slots_merge hsu.1 hinv.2.2.1)) ?_ ?_
    · simpa [Acc.read, hne, hsrc, Slot.add, Slot.get] using hQ
    · simpa [Acc.read] using hown

theorem lift_inv {X : S.States} (hX : ∀ v, G.Inv v (X v)) (v : Fin n) :
    G.toIndexed.Inv v (Acc.lift (X v)) :=
  ⟨hX v, hX v, by simp [Acc.lift], by simp [Acc.lift]⟩

/-- **Fault tolerance**, for given failed links `F`: if the predicates in `targets` stay
connected without the roots and edges that rely on `F`, and `φ` follows from the invariants and
those predicates, `φ` is eventually stable even when the links in `F` fail. -/
theorem eventuallyStableExcept {X : S.States} (hX : ∀ v, G.Inv v (X v))
    (F : List (Fin n × Fin n)) (targets : List (Fin n × I))
    (hconn : ∀ f ∈ targets,
      Connected (avoiding Root.links F G.roots) (avoiding Edge.links F G.edges) f.1 f.2)
    (φ : S.States → Prop)
    (hφ : ∀ Y : S.States, (∀ v, G.Inv v (Y v)) → (∀ f ∈ targets, G.Q f.1 f.2 (Y f.1)) → φ Y) :
    S.EventuallyStableExcept F Adm X φ :=
  eventuallyStableExcept_of_toProtocol <|
    G.toIndexed.eventuallyStableExcept (G.lift_inv hX) F targets hconn _
      fun _ hY hQ => hφ _ (fun v => (hY v).1) hQ

/-- **CB-graph soundness**: if the predicates in `targets` are connected and `φ` follows from
the invariants and those predicates, `φ` is eventually stable. -/
theorem eventuallyStable {X : S.States} (hX : ∀ v, G.Inv v (X v)) (targets : List (Fin n × I))
    (hconn : ∀ f ∈ targets, Connected G.roots G.edges f.1 f.2) (φ : S.States → Prop)
    (hφ : ∀ Y : S.States, (∀ v, G.Inv v (Y v)) → (∀ f ∈ targets, G.Q f.1 f.2 (Y f.1)) → φ Y) :
    S.EventuallyStable Adm X φ := by
  intro ψ hψ env henv
  exact G.eventuallyStableExcept hX [] targets (by simpa using hconn) φ hφ ψ
    (hψ.fairExcept []) env henv

/-- **Fault tolerance by disjoint chains**: if every predicate in `targets` ends more than `k`
pairwise link-disjoint chains (`chainsOk`, checked by computation), and `φ` follows from the
invariants and those predicates, `φ` is eventually stable when links fail that are, up to
direction, among any `k` links between distinct routers. -/
theorem eventuallyStable_chains [DecidableEq I] {X : S.States} (hX : ∀ v, G.Inv v (X v))
    (targets : List (Fin n × I)) (k : Nat) (cert : Fin n × I → List Chain)
    (hcert : ∀ f ∈ targets, chainsOk G.roots G.edges k f.1 f.2 (cert f) = true)
    (φ : S.States → Prop)
    (hφ : ∀ Y : S.States, (∀ v, G.Inv v (Y v)) → (∀ f ∈ targets, G.Q f.1 f.2 (Y f.1)) → φ Y)
    (F F₀ : List (Fin n × Fin n)) (hk : F₀.length ≤ k)
    (hF : ∀ x ∈ F, x.1 ≠ x.2 ∧ ∃ y ∈ F₀, sameLink x y = true) :
    S.EventuallyStableExcept F Adm X φ :=
  G.eventuallyStableExcept hX F targets
    (fun f hf => connected_of_chainsOk (hcert f hf) F₀ hk hF) φ hφ

end SystemCBGraph

end LeanBatfish.Theory
