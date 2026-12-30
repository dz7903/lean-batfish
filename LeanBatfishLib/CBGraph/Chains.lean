import LeanBatfishLib.CBGraph.Indexed
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Fault tolerance by disjoint chains

`tolerates` decides fault tolerance by failing every combination of links, which takes a number
of steps exponential in the number of failures. This file decides it from a certificate
instead, by the easy direction of Menger's theorem: if a predicate ends `k + 1` chains of
CB-edges that start at CB-roots, and no two chains share a link (in either direction), then
any `k` failed links miss one of the chains, so the predicate stays connected.

A *chain* (`Chain`) is a CB-root followed by CB-edges, given by their positions in the lists
of roots and edges, each edge's premise being the conclusion before it. The predicates a chain
needs of its routers' own states (`own`) must come from CB-roots that need nothing, and a
router's link to itself never fails (failures are links between two routers).

`chainsOk` checks a certificate in time linear in its size, so `decide` or `native_decide`
settles it, and `connected_of_chainsOk` is its soundness. `findChains` searches for a
certificate; it is not trusted, only the check is.
-/

namespace LeanBatfish.Theory

namespace IndexedCBGraph

variable {n : Nat} {I : Type} [DecidableEq I]

/-- A chain: a CB-root and CB-edges, by their positions in the lists of roots and edges. -/
structure Chain where
  root : Nat
  edges : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- Router `w` gets predicate `j` from a CB-root that needs nothing. -/
def freeRoot (R : List (Root n I)) (w : Fin n) (j : I) : Bool :=
  R.any fun r => decide (r.router = w) && decide (r.concl = j) && r.own.isEmpty

/-- Where the edges at positions `js` lead from the predicate `cur`, if each edge's premise is
the conclusion before it and its router's own predicates come from free roots. -/
def walk (R : List (Root n I)) (E : List (Edge n I)) (cur : Fin n × I) :
    List Nat → Option (Fin n × I)
  | [] => some cur
  | j :: js => match E[j]? with
    | some e =>
      if decide (e.src = cur.1) && decide (e.prem = cur.2) && e.own.all (freeRoot R e.dst) then
        walk R E (e.dst, e.concl) js
      else none
    | none => none

/-- The chain `c` is a derivation of predicate `i` of router `v`. -/
def Chain.ok (R : List (Root n I)) (E : List (Edge n I)) (v : Fin n) (i : I) (c : Chain) :
    Bool :=
  match R[c.root]? with
  | some r => r.own.all (freeRoot R r.router) && decide (walk R E (r.router, r.concl) c.edges = some (v, i))
  | none => false

/-- The links between two routers that the edges at positions `js` rely on. -/
def edgeLinks (E : List (Edge n I)) (js : List Nat) : List (Fin n × Fin n) :=
  js.filterMap fun j => E[j]?.bind fun e => if e.src = e.dst then none else some (e.src, e.dst)

/-- `x` and `y` are the same link, in either direction. -/
def sameLink (x y : Fin n × Fin n) : Bool := decide (x = y) || decide (x = (y.2, y.1))

/-- No link of `a` is a link of `b`, in either direction. -/
def disjoint (a b : List (Fin n × Fin n)) : Bool := a.all fun x => b.all fun y => !sameLink x y

/-- The lists of links are pairwise disjoint. -/
def pairwiseDisjoint : List (List (Fin n × Fin n)) → Bool
  | [] => true
  | a :: as => as.all (disjoint a) && pairwiseDisjoint as

/-- **The certificate check**: more than `k` chains, each a derivation of predicate `i` of `v`,
pairwise disjoint. -/
def chainsOk (R : List (Root n I)) (E : List (Edge n I)) (k : Nat) (v : Fin n) (i : I)
    (cs : List Chain) : Bool :=
  decide (k < cs.length) && cs.all (Chain.ok R E v i) &&
    pairwiseDisjoint (cs.map fun c => edgeLinks E c.edges)

/-! ## Soundness -/

section Soundness

variable {R : List (Root n I)} {E : List (Edge n I)} {F : List (Fin n × Fin n)}

theorem connected_of_freeRoot {w : Fin n} {j : I} (h : freeRoot R w j = true) :
    Connected (avoiding Root.links F R) (avoiding Edge.links F E) w j := by
  simp only [freeRoot, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.isEmpty_iff] at h
  obtain ⟨r, hr, ⟨rfl, rfl⟩, hown⟩ := h
  exact .root r (mem_avoiding.mpr ⟨hr, by simp [Root.links, hown]⟩) (by simp [hown])

theorem connected_of_walk (hF : ∀ x ∈ F, x.1 ≠ x.2) :
    ∀ (js : List Nat) (cur t : Fin n × I), walk R E cur js = some t →
      (∀ x ∈ edgeLinks E js, x ∉ F) →
      Connected (avoiding Root.links F R) (avoiding Edge.links F E) cur.1 cur.2 →
      Connected (avoiding Root.links F R) (avoiding Edge.links F E) t.1 t.2
  | [], cur, t, hw, _, hc => by
    simp only [walk, Option.some.injEq] at hw
    exact hw ▸ hc
  | j :: js, cur, t, hw, hl, hc => by
    simp only [walk] at hw
    split at hw
    · rename_i e he
      split at hw
      · rename_i hok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
        obtain ⟨⟨hsrc, hprem⟩, hown⟩ := hok
        have hlinks : ∀ x ∈ e.links, x ∉ F := by
          intro x hx hxF
          simp only [Edge.links, List.mem_cons] at hx
          rcases hx with rfl | hx
          · by_cases hsd : e.src = e.dst
            · exact hF _ hxF hsd
            · exact hl _ (by simp [edgeLinks, he, hsd]) hxF
          · split at hx
            · cases hx
            · simp only [List.mem_singleton] at hx
              subst hx
              exact hF _ hxF rfl
        have he' : e ∈ avoiding Edge.links F E :=
          mem_avoiding.mpr ⟨List.mem_of_getElem? he, hlinks⟩
        refine connected_of_walk hF js (e.dst, e.concl) t hw
          (fun x hx => hl x ?_) (.edge e he' (hsrc ▸ hprem ▸ hc)
            fun j hj => connected_of_freeRoot (hown j hj))
        obtain ⟨a, ha, hfa⟩ := List.mem_filterMap.mp hx
        exact List.mem_filterMap.mpr ⟨a, List.mem_cons_of_mem _ ha, hfa⟩
      · cases hw
    · cases hw

theorem connected_of_chain (hF : ∀ x ∈ F, x.1 ≠ x.2) {v : Fin n} {i : I} {c : Chain}
    (hc : c.ok R E v i = true) (hl : ∀ x ∈ edgeLinks E c.edges, x ∉ F) :
    Connected (avoiding Root.links F R) (avoiding Edge.links F E) v i := by
  simp only [Chain.ok] at hc
  split at hc
  · rename_i r hr
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hown, hw⟩ := hc
    have hr' : r ∈ avoiding Root.links F R := by
      refine mem_avoiding.mpr ⟨List.mem_of_getElem? hr, fun x hx hxF => ?_⟩
      simp only [Root.links] at hx
      split at hx
      · cases hx
      · simp only [List.mem_singleton] at hx
        subst hx
        exact hF _ hxF rfl
    exact connected_of_walk hF c.edges (r.router, r.concl) (v, i) hw hl
      (.root r hr' fun j hj => connected_of_freeRoot (hown j hj))
  · cases hc

theorem sameLink_trans {x y z : Fin n × Fin n} (hx : sameLink x y = true)
    (hz : sameLink z y = true) : sameLink x z = true := by
  obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y; obtain ⟨z1, z2⟩ := z
  simp only [sameLink, Bool.or_eq_true, decide_eq_true_eq, Prod.mk.injEq] at hx hz ⊢
  omega

theorem pairwise_of_pairwiseDisjoint :
    ∀ {ls : List (List (Fin n × Fin n))}, pairwiseDisjoint ls = true →
      ls.Pairwise fun a b => disjoint a b = true
  | [], _ => .nil
  | a :: as, h => by
    simp only [pairwiseDisjoint, Bool.and_eq_true, List.all_eq_true] at h
    exact .cons h.1 (pairwise_of_pairwiseDisjoint h.2)

/-- Pigeonhole: if each `y` touches at most one element of a list (no two related elements),
fewer `y`s than elements leave an element untouched. -/
theorem exists_untouched {α β : Type} {D : α → α → Prop} (T : β → α → Bool)
    (hT : ∀ y a b, D a b → T y a = true → T y b = true → False) :
    ∀ (ys : List β) (l : List α), l.Pairwise D → ys.length < l.length →
      ∃ a ∈ l, ∀ y ∈ ys, T y a = false := by
  -- Filtering out what one `y` touches removes at most one element.
  have hone : ∀ y (l : List α), l.Pairwise D →
      l.length ≤ (l.filter fun a => !T y a).length + 1 := by
    intro y l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.pairwise_cons] at hl
      by_cases ha : T y a = true
      · have : l.filter (fun a => !T y a) = l :=
          List.filter_eq_self.mpr fun b hb => by
            simpa using fun hb' => hT y a b (hl.1 b hb) ha hb'
        simp [ha, this]
      · have := ih hl.2
        simp only [Bool.not_eq_true] at ha
        simp [ha]
        omega
  intro ys
  induction ys with
  | nil =>
    intro l _ hlen
    obtain ⟨a, l', rfl⟩ : ∃ a l', l = a :: l' := by
      cases l with
      | nil => simp at hlen
      | cons a l' => exact ⟨a, l', rfl⟩
    exact ⟨a, List.mem_cons_self .., by simp⟩
  | cons y ys ih =>
    intro l hl hlen
    have := hone y l hl
    obtain ⟨a, ha, hya⟩ := ih (l.filter fun a => !T y a) (hl.filter _)
      (by simp only [List.length_cons] at hlen; omega)
    obtain ⟨ha, hy⟩ := List.mem_filter.mp ha
    refine ⟨a, ha, fun y' hy' => ?_⟩
    rcases List.mem_cons.mp hy' with rfl | hy'
    · simpa using hy
    · exact hya y' hy'

/-- **Soundness of the certificate check**: if `chainsOk` accepts more than `k` chains for
predicate `i` of `v`, the predicate stays connected when links fail that are, up to direction,
among `k` links between distinct routers. -/
theorem connected_of_chainsOk {k : Nat} {v : Fin n} {i : I} {cs : List Chain}
    (h : chainsOk R E k v i cs = true) (F₀ : List (Fin n × Fin n)) (hk : F₀.length ≤ k)
    (hF : ∀ x ∈ F, x.1 ≠ x.2 ∧ ∃ y ∈ F₀, sameLink x y = true) :
    Connected (avoiding Root.links F R) (avoiding Edge.links F E) v i := by
  simp only [chainsOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hlen, hok⟩, hdis⟩ := h
  let T : Fin n × Fin n → List (Fin n × Fin n) → Bool := fun y a => a.any fun x => sameLink x y
  have hT : ∀ y a b, disjoint a b = true → T y a = true → T y b = true → False := by
    intro y a b hab ha hb
    simp only [T, List.any_eq_true] at ha hb
    obtain ⟨x, hx, hxy⟩ := ha
    obtain ⟨z, hz, hzy⟩ := hb
    simp only [disjoint, List.all_eq_true, Bool.not_eq_true'] at hab
    have := hab x hx z hz
    rw [sameLink_trans hxy hzy] at this
    cases this
  obtain ⟨a, ha, huntouched⟩ := exists_untouched T hT F₀ _
    (pairwise_of_pairwiseDisjoint hdis) (by simp only [List.length_map]; omega)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
  refine connected_of_chain (fun x hx => (hF x hx).1) (hok c hc) fun x hx hxF => ?_
  obtain ⟨_, y, hy, hxy⟩ := hF x hxF
  have := huntouched y hy
  simp only [T, List.any_eq_false, Bool.not_eq_true] at this
  rw [this x hx] at hxy
  cases hxy

end Soundness

/-! ## Finding certificates

A greedy search, not trusted: repeatedly find a shortest chain that avoids the links of the
chains found so far. `Search.make` indexes a CB-graph once (the predicates its CB-roots give
for free, and the usable edges by premise), so that searches for many targets share it. -/

/-- A CB-graph indexed for searching chains. -/
structure Search (n : Nat) (I : Type) [BEq I] [Hashable I] where
  edges : Array (Edge n I)
  /-- The predicates that CB-roots whose own predicates are free give, with their roots. -/
  starts : Array ((Fin n × I) × Nat)
  /-- The positions of the edges whose own predicates are free, by source and premise. -/
  next : Std.HashMap (Fin n × I) (Array Nat)

def Search.make [Hashable I] (R : List (Root n I)) (E : List (Edge n I)) : Search n I :=
  let free : Std.HashSet (Fin n × I) :=
    R.foldl (fun s r => if r.own.isEmpty then s.insert (r.router, r.concl) else s) {}
  let isFree (w : Fin n) (js : List I) := js.all fun j => free.contains (w, j)
  let starts := (R.zipIdx.filter fun (r, _) => isFree r.router r.own).toArray.map
    fun (r, ri) => ((r.router, r.concl), ri)
  let next := E.zipIdx.foldl (init := {}) fun m (e, j) =>
    if isFree e.dst e.own then m.alter (e.src, e.prem) fun js => some ((js.getD #[]).push j)
    else m
  { edges := E.toArray, starts, next }

/-- One shortest chain to predicate `t`, whose edges avoid the links `used` (in either
direction), by breadth-first search from the free roots. -/
def Search.findChain [Hashable I] (S : Search n I) (used : Std.HashSet (Fin n × Fin n))
    (t : Fin n × I) : Option Chain := Id.run do
  -- The chain found to each predicate reached so far (edges in reverse), and the queue.
  let mut known : Std.HashMap (Fin n × I) Chain := {}
  let mut queue : Array (Fin n × I) := #[]
  for (p, ri) in S.starts do
    if !known.contains p then
      known := known.insert p { root := ri, edges := [] }
      queue := queue.push p
  let mut head := 0
  while head < queue.size do
    let some p := queue[head]? | break
    head := head + 1
    let some c := known[p]? | continue
    if p == t then return some { c with edges := c.edges.reverse }
    for j in S.next.getD p #[] do
      let some e := S.edges[j]? | continue
      if !known.contains (e.dst, e.concl) &&
          (e.src == e.dst || !(used.contains (e.src, e.dst) || used.contains (e.dst, e.src))) then
        known := known.insert (e.dst, e.concl) { c with edges := j :: c.edges }
        queue := queue.push (e.dst, e.concl)
  return none

/-- Up to `m` chains to predicate `i` of `v` with pairwise disjoint links, found greedily. -/
def Search.findChains [Hashable I] (S : Search n I) (m : Nat) (v : Fin n) (i : I) :
    List Chain := Id.run do
  let mut used : Std.HashSet (Fin n × Fin n) := {}
  let mut out : Array Chain := #[]
  for _ in [0:m] do
    match S.findChain used (v, i) with
    | none => break
    | some c =>
      out := out.push c
      for j in c.edges do
        if let some e := S.edges[j]? then
          if e.src != e.dst then used := used.insert (e.src, e.dst)
  return out.toList

/-- Up to `m` chains to predicate `i` of `v` with pairwise disjoint links, found greedily. -/
def findChains [Hashable I] (R : List (Root n I)) (E : List (Edge n I)) (m : Nat) (v : Fin n)
    (i : I) : List Chain :=
  (Search.make R E).findChains m v i

end IndexedCBGraph

open IndexedCBGraph in
/-- **Fault tolerance by disjoint chains**: if every predicate in `targets` ends more than `k`
pairwise link-disjoint chains (`chainsOk`, checked by computation), and `φ` follows from the
invariants and those predicates, then `φ` is eventually stable when links fail that are, up to
direction, among any `k` links between distinct routers. -/
theorem IndexedCBGraph.eventuallyStable_chains {n : Nat} {P : Protocol n}
    {Adm : Fin n → P.Input → Prop} {I : Type} [DecidableEq I] (G : IndexedCBGraph P Adm I)
    {X : Fin n → P.State} (hX : ∀ v, G.Inv v (X v)) (targets : List (Fin n × I)) (k : Nat)
    (cert : Fin n × I → List Chain)
    (hcert : ∀ f ∈ targets, chainsOk G.roots G.edges k f.1 f.2 (cert f) = true)
    (φ : (Fin n → P.State) → Prop)
    (hφ : ∀ Y : Fin n → P.State, (∀ v, G.Inv v (Y v)) →
      (∀ f ∈ targets, G.Q f.1 f.2 (Y f.1)) → φ Y)
    (F F₀ : List (Fin n × Fin n)) (hk : F₀.length ≤ k)
    (hF : ∀ x ∈ F, x.1 ≠ x.2 ∧ ∃ y ∈ F₀, sameLink x y = true) :
    P.toSystem.EventuallyStableExcept F Adm X φ :=
  G.eventuallyStableExcept hX F targets
    (fun f hf => connected_of_chainsOk (hcert f hf) F₀ hk hF) φ hφ

end LeanBatfish.Theory
