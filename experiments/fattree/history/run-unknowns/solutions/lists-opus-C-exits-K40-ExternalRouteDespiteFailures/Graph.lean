import experiments.fattree.runs.trial.Topo
import experiments.fattree.runs.trial.Incoming

/-!
# The roots and edges of the CB-graph, and their connectivity despite failures

Predicates (indices): `0` (*conn*) says that a router's main RIB resolves the addresses of its
BGP neighbors; `1` (*has*) says that it selected an active route for the prefix.

* `connRoots`: *conn* at every router, from nothing.
* `wanRoots W`: *has* at every core outside `W`, from its own *conn* (its WAN neighbor announces
  the prefix).
* `edgesN S`: *has* over every down link open to the tenants `S`, from the sender's *has* and
  the receiver's own *conn*.

`connected_of_cert`: a certificate of 8 chains `core → aggregation → edge` whose links (and
root cores) are pairwise disjoint keeps the edge router's *has* connected when the failed links
are among `F₀` and the missing announcements at `W`, with `|F₀| + |W| ≤ 7`.
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-- The number of routers, as notation so that types stay syntactically `network.size` (a
constant would be unfolded through `Nat` evaluation of the network). -/
scoped notation "n" => FatTree.Exits.K40.network.size

/-- *conn* at every router, from nothing. -/
def connRoots : List (Root n Nat) :=
  (List.finRange n).map fun v => { router := v, own := [], concl := 0 }

/-- The cores. -/
def cores : List (Fin n) := (List.finRange n).filter fun v => tierN v.val == 2

/-- *has* at the cores outside `W`, from their own *conn*. -/
def wanRoots (W : List (Fin n)) : List (Root n Nat) :=
  (cores.filter fun c => !W.contains c).map fun c => { router := c, own := [0], concl := 1 }

def roots (W : List (Fin n)) : List (Root n Nat) := connRoots ++ wanRoots W

/-- A link is open to the tenants `S`: closed to none of them. -/
def openB (S C : List Nat) : Bool := C.all fun t => !S.contains t

/-- The CB-edge over the link from `u` to `v`. -/
def downEdge (u v : Fin n) : Edge n Nat := { src := u, prem := 1, dst := v, own := [0], concl := 1 }

/-- The CB-edges: every down link open to `S`. -/
def edgesN (S : List Nat) : List (Edge n Nat) :=
  (List.finRange n).flatMap fun v => (incoming[v.val]!).filterMap fun (u, C) =>
    if h : u < n ∧ openB S C = true then some (downEdge ⟨u, h.1⟩ v) else none

/-! ## Certificates -/

/-- The links a chain `c → a → v` relies on, with the core's own link standing for its WAN
announcement. -/
def chainLinks (v : Fin n) (ch : Fin n × Fin n) : List (Fin n × Fin n) :=
  [(ch.1, ch.2), (ch.2, v), (ch.1, ch.1)]

/-- The chain `c → a → v` is in the CB-graph for the tenants `S`. -/
def chainOk (S : List Nat) (v : Fin n) (ch : Fin n × Fin n) : Bool :=
  tierN ch.1.val == 2 &&
  (incoming[v.val]!).any (fun (a, C) => a == ch.2.val && openB S C) &&
  (incoming[ch.2.val]!).any (fun (c, C) => c == ch.1.val && openB S C)

/-- The certificate check: 8 chains, in the CB-graph, pairwise disjoint. -/
def certOk (S : List Nat) (v : Fin n) (cs : List (Fin n × Fin n)) : Bool :=
  decide (7 < cs.length) && cs.all (chainOk S v) && pairwiseDisjoint (cs.map (chainLinks v))

/-- A certificate: through each aggregation router whose link to `v` is open, a core whose link
to it is open. -/
def certFor (S : List Nat) (v : Fin n) : List (Fin n × Fin n) :=
  (incoming[v.val]!).filterMap fun (a, Ca) =>
    if openB S Ca then
      ((incoming[a]!).find? fun (c, Cc) => openB S Cc && tierN c == 2).bind fun (c, _) =>
        if h : c < n ∧ a < n then some (⟨c, h.1⟩, ⟨a, h.2⟩) else none
    else none

/-! ## Soundness -/

theorem mem_edgesN {S : List Nat} {v : Fin n} {u : Nat} {C : List Nat}
    (h : (u, C) ∈ incoming[v.val]!) (hu : u < n) (ho : openB S C = true) :
    downEdge ⟨u, hu⟩ v ∈ edgesN S := by
  simp only [edgesN, List.mem_flatMap, List.mem_filterMap]
  exact ⟨v, List.mem_finRange v, (u, C), h, by simp [hu, ho]⟩

theorem connected_conn {F : List (Fin n × Fin n)} {E : List (Edge n Nat)} {W : List (Fin n)}
    (w : Fin n) : Connected (avoiding Root.links F (roots W)) E w 0 := by
  have hr : ({ router := w, own := [], concl := 0 } : Root n Nat) ∈ avoiding Root.links F (roots W) := by
    refine mem_avoiding.mpr ⟨?_, by simp [Root.links]⟩
    simp [roots, connRoots]
  exact .root _ hr (by simp)

theorem connected_of_cert {S : List Nat} {W : List (Fin n)} {F F₀ : List (Fin n × Fin n)}
    {v : Fin n} {cs : List (Fin n × Fin n)} (h : certOk S v cs = true)
    (hk : F₀.length + W.length ≤ 7)
    (hF : ∀ x ∈ F, x.1 ≠ x.2 ∧ ∃ y ∈ F₀, sameLink x y = true) :
    Connected (avoiding Root.links F (roots W)) (avoiding Edge.links F (edgesN S)) v 1 := by
  simp only [certOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hlen, hok⟩, hdis⟩ := h
  let ys : List (Fin n × Fin n) := F₀ ++ W.map fun w => (w, w)
  let T : Fin n × Fin n → Fin n × Fin n → Bool := fun y ch => (chainLinks v ch).any fun x => sameLink x y
  have hT : ∀ y a b, (fun a b => disjoint (chainLinks v a) (chainLinks v b) = true) a b →
      T y a = true → T y b = true → False := by
    intro y a b hab ha hb
    simp only [T, List.any_eq_true] at ha hb
    obtain ⟨x, hx, hxy⟩ := ha
    obtain ⟨z, hz, hzy⟩ := hb
    simp only [disjoint, List.all_eq_true, Bool.not_eq_true'] at hab
    have := hab x hx z hz
    rw [sameLink_trans hxy hzy] at this
    cases this
  have hpw : cs.Pairwise fun a b => disjoint (chainLinks v a) (chainLinks v b) = true :=
    List.pairwise_map.mp (pairwise_of_pairwiseDisjoint hdis)
  obtain ⟨⟨c, a⟩, hch, hun⟩ := exists_untouched T hT ys cs hpw
    (by simp only [ys, List.length_append, List.length_map]; omega)
  have hchk := hok _ hch
  simp only [chainOk, Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hchk
  obtain ⟨⟨hcore, ⟨a', Ca⟩, ha, ha', hCa⟩, ⟨c', Cc⟩, hc, hc', hCc⟩ := hchk
  simp only at ha' hc' hCa hCc
  subst ha' hc'
  -- A link of the chain that failed would touch it.
  have hnotF : ∀ x ∈ chainLinks v (c, a), x ∉ F := by
    intro x hx hxF
    obtain ⟨_, y, hy, hxy⟩ := hF x hxF
    have := hun y (List.mem_append_left _ hy)
    simp only [T, List.any_eq_false, Bool.not_eq_true] at this
    rw [this x hx] at hxy
    cases hxy
  have hself : ∀ w : Fin n, (w, w) ∉ F := fun w hw => (hF _ hw).1 rfl
  have hcW : c ∉ W := by
    intro hcW
    have := hun (c, c) (List.mem_append_right _ (List.mem_map_of_mem (f := fun w => (w, w)) hcW))
    simp [T, chainLinks, sameLink] at this
  -- The root at `c`, the edge `c → a` and the edge `a → v`.
  have hroot : ({ router := c, own := [0], concl := 1 } : Root n Nat) ∈
      avoiding Root.links F (roots W) := by
    refine mem_avoiding.mpr ⟨?_, ?_⟩
    · simp only [roots, wanRoots, cores, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and]
      exact Or.inr ⟨c, ⟨by simpa using hcore, by simpa using hcW⟩, rfl⟩
    · simp [Root.links, hself]
  have hC : Connected (avoiding Root.links F (roots W)) (avoiding Edge.links F (edgesN S)) c 1 :=
    .root _ hroot (by simp [connected_conn])
  have he1 : downEdge c a ∈ avoiding Edge.links F (edgesN S) := by
    refine mem_avoiding.mpr ⟨mem_edgesN hc c.isLt hCc, ?_⟩
    simp only [downEdge, Edge.links, List.mem_cons, List.isEmpty_cons, Bool.false_eq_true,
      ↓reduceIte, List.mem_singleton, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact hnotF _ (by simp [chainLinks])
    · exact hself _
  have hA : Connected (avoiding Root.links F (roots W)) (avoiding Edge.links F (edgesN S)) a 1 :=
    .edge _ he1 hC (by simp [downEdge, connected_conn])
  have he2 : downEdge a v ∈ avoiding Edge.links F (edgesN S) := by
    refine mem_avoiding.mpr ⟨mem_edgesN ha a.isLt hCa, ?_⟩
    simp only [downEdge, Edge.links, List.mem_cons, List.isEmpty_cons, Bool.false_eq_true,
      ↓reduceIte, List.mem_singleton, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact hnotF _ (by simp [chainLinks])
    · exact hself _
  exact .edge _ he2 hA (by simp [downEdge, connected_conn])

end FatTree.Exits.K40.Trial
