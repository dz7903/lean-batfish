import experiments.fattree.runs.trial.Graph

/-!
# Connectivity despite failures

For every tenant set and edge router, four chains core → aggregation router → edge router over
open links, through four different aggregation routers and cores (`certOk`, checked by
computation). A failed link or a missing announcement touches at most one of them
(`exists_untouched`), so with at most three failures one chain stays, and the edge router's
`route` predicate stays connected in the CB-graph without the failed links.
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

set_option maxRecDepth 100000
attribute [local irreducible] FatTree.Exits.K20.network FatTree.Exits.K20.snapshot

def hostsArr : Array String := (List.range 500).toArray.map hostAt

def closedOf' (u v : Nat) : List Nat :=
  let hu := hostsArr[u]!
  let hv := hostsArr[v]!
  ((closedData.find? fun x => x.1 == hu && x.2.1 == hv).map (·.2.2)).getD []

theorem hostsArr_get {u : Nat} (hu : u < 500) : hostsArr[u]! = hostAt u := by
  simp [hostsArr, getElem!_pos, hu]

theorem closedOf_eq {u v : Nat} (hu : u < 500) (hv : v < 500) : closedOf u v = closedOf' u v := by
  simp only [closedOf, closedOf', hostsArr_get hu, hostsArr_get hv]

def linksOf (v : Nat) : Array BgpLink := network.routers[v]!.bgpLinks

def closedTab : Array (Array (List Nat)) :=
  (List.range 500).toArray.map fun v => (linksOf v).map fun l => closedOf' l.sender v

def openAt (S : List Nat) (v k : Nat) : Bool := (closedTab[v]!)[k]!.all fun t => !(S.contains t)

/-- A chain: core `c`, aggregation router `a`, the positions `k` of `a` among the edge router's
links and `k'` of `c` among `a`'s. -/
def chainsFor (S : List Nat) (e : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range (linksOf e).size).filterMap fun k =>
    let a := ((linksOf e)[k]!).sender
    if isDown a e && openAt S e k then
      ((List.range (linksOf a).size).find? fun k' =>
        isDown ((linksOf a)[k']!).sender a && openAt S a k').map fun k' => (((linksOf a)[k']!).sender, a, k, k')
    else none

def chainOk (S : List Nat) (e : Nat) (x : Nat × Nat × Nat × Nat) : Bool :=
  let (c, a, k, k') := x
  decide (c < 500) && decide (a < 500) && role c == 2 && role a == 1 &&
  decide (k < (linksOf e).size) && ((linksOf e)[k]!).sender == a && isDown a e && openAt S e k &&
  decide (k' < (linksOf a).size) && ((linksOf a)[k']!).sender == c && isDown c a && openAt S a k'

def certOk (S : List Nat) (e : Nat) : Bool :=
  let cs := (chainsFor S e).take 4
  decide (cs.length = 4) && cs.all (chainOk S e) &&
    decide ((cs.map (·.1)).Nodup) && decide ((cs.map (·.2.1)).Nodup)

def allS : List (List Nat) :=
  ((List.range' 1 8).map fun a => [a]) ++
    (List.range' 1 8).flatMap fun a => (List.range' 1 8).map fun b => [a, b]

theorem cert_all : allS.all (fun S => (List.range' 300 200).all (certOk S)) = true := by native_decide

theorem mem_allS {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2) :
    S ∈ allS := by
  match S, hne, h2 with
  | [a], _, _ =>
    have := hS a (by simp)
    simp only [allS, List.mem_append, List.mem_map, List.mem_range'_1, List.mem_flatMap]
    exact Or.inl ⟨a, by omega, rfl⟩
  | [a, b], _, _ =>
    have := hS a (by simp)
    have := hS b (by simp)
    simp only [allS, List.mem_append, List.mem_map, List.mem_range'_1, List.mem_flatMap]
    exact Or.inr ⟨a, by omega, b, by omega, rfl⟩
  | _ :: _ :: _ :: _, _, h => simp at h

theorem closedTab_get {v k : Nat} (hv : v < 500) (hk : k < (linksOf v).size) :
    (closedTab[v]!)[k]! = closedOf' ((linksOf v)[k]!).sender v := by
  simp [closedTab, getElem!_pos, hv, hk]

theorem openFor_of {S : List Nat} {v k : Nat} (hv : v < 500) (hk : k < (linksOf v).size)
    (hs : ((linksOf v)[k]!).sender < 500) (h : openAt S v k = true) :
    openFor S ((linksOf v)[k]!).sender v = true := by
  unfold openAt at h
  rw [closedTab_get hv hk, ← closedOf_eq hs hv] at h
  exact h

theorem linksOf_mem {v : Fin network.size} {k : Nat} (hk : k < (linksOf v.val).size) :
    (linksOf v.val)[k]! ∈ network.routers[v].bgpLinks := by
  have h1 : linksOf v.val = network.routers[v].bgpLinks := by unfold linksOf; rw [getElem!_fin]
  rw [h1] at hk ⊢
  rw [getElem!_pos network.routers[v].bgpLinks k hk]
  exact Array.getElem_mem hk

theorem no_self {F : List (Fin network.size × Fin network.size)}
    (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2) (d : Fin network.size) :
    (d, d) ∉ FatTree.bothWays network F := by
  intro h
  simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨⟨i, j⟩, hij, h⟩ := h
  have hl := hF _ hij
  have hij2 : i = j := by
    rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨h1, h2⟩ := h <;> (subst h1; subst h2; rfl)
  obtain ⟨l, hl, hs⟩ := hl
  have := of_allR links_ok i
  simp only [Array.all_eq_true', Bool.and_eq_true, bne_iff_ne, ne_eq] at this
  have := (this l hl).1.1.1.2
  apply this
  simp only at hs
  rw [hs, hij2]

theorem touch_of {c a e x1 x2 u v : Nat}
    (huv : (u = c ∧ v = a) ∨ (u = a ∧ v = c) ∨ (u = a ∧ v = e) ∨ (u = e ∧ v = a))
    (hm : (u = x1 ∧ v = x2) ∨ (u = x2 ∧ v = x1)) :
    (x1 = c ∧ x2 = a) ∨ (x1 = a ∧ x2 = c) ∨ (x1 = a ∧ x2 = e) ∨ (x1 = e ∧ x2 = a) := by
  omega

set_option maxHeartbeats 1000000 in
/-- **Connectivity despite failures.** -/
theorem conn {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2)
    {W : List (Fin network.size)} {F : List (Fin network.size × Fin network.size)}
    (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2) (hk : F.length + W.length ≤ 3)
    (e : Fin network.size) (he : role e.val = 0) :
    Connected (avoiding Root.links (FatTree.bothWays network F) (rootsOf W))
      (avoiding Edge.links (FatTree.bothWays network F) (edgesOf S)) e .route := by
  have he' := role0.mp he
  have he5 := lt500 e
  have hcert := List.all_eq_true.mp (List.all_eq_true.mp cert_all S (mem_allS hS hne h2)) e.val
    (List.mem_range'_1.mpr ⟨he', by omega⟩)
  simp only [certOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcert
  obtain ⟨⟨⟨hlen, hok⟩, hnd1⟩, hnd2⟩ := hcert
  generalize hcs : (chainsFor S e.val).take 4 = cs at hlen hok hnd1 hnd2
  let T : ((Fin network.size × Fin network.size) ⊕ Fin network.size) → (Nat × Nat × Nat × Nat) → Bool
    | .inl f, x => decide ((f.1.val = x.1 ∧ f.2.val = x.2.1) ∨ (f.1.val = x.2.1 ∧ f.2.val = x.1) ∨
        (f.1.val = x.2.1 ∧ f.2.val = e.val) ∨ (f.1.val = e.val ∧ f.2.val = x.2.1))
    | .inr w, x => decide (w.val = x.1)
  let D : (Nat × Nat × Nat × Nat) → (Nat × Nat × Nat × Nat) → Prop := fun x y =>
    x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1 ∧ x.1 ≠ y.2.1 ∧ x.2.1 ≠ y.1 ∧ x.1 ≠ e.val ∧ y.1 ≠ e.val ∧
      x.2.1 ≠ e.val ∧ y.2.1 ≠ e.val
  have hT : ∀ y a b, D a b → T y a = true → T y b = true → False := by
    intro y a b hD ha hb
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hD
    cases y with
    | inl f =>
      simp only [T, decide_eq_true_eq] at ha hb
      omega
    | inr w =>
      simp only [T, decide_eq_true_eq] at ha hb
      omega
  have hroles : ∀ x ∈ cs, 200 ≤ x.1 ∧ x.1 < 300 ∧ x.2.1 < 200 := by
    intro x hx
    have := hok x hx
    obtain ⟨c, a, k, k'⟩ := x
    simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hcr⟩, har⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := this
    have h1 := role2.mp hcr
    have h2 := role1.mp har
    exact ⟨h1.1, h1.2, h2⟩
  have hpair : cs.Pairwise D := by
    have p1 := List.pairwise_map.mp hnd1
    have p2 := List.pairwise_map.mp hnd2
    refine (p1.and p2).imp_of_mem fun hx hy hxy => ?_
    have rx := hroles _ hx
    have ry := hroles _ hy
    exact ⟨hxy.1, hxy.2, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨x, hx, hun⟩ := exists_untouched T hT (F.map Sum.inl ++ W.map Sum.inr) cs hpair
    (by simp; omega)
  have hchain := hok x hx
  obtain ⟨c, a, k, k'⟩ := x
  simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchain
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc5, ha5⟩, hcr⟩, har⟩, hkl⟩, hka⟩, hda⟩, hoa⟩, hkl'⟩, hkc⟩, hdc⟩, hoc⟩ := hchain
  have hcn : c < network.size := by rw [size_eq]; exact hc5
  have han : a < network.size := by rw [size_eq]; exact ha5
  let cF : Fin network.size := ⟨c, hcn⟩
  let aF : Fin network.size := ⟨a, han⟩
  have hunF : ∀ f ∈ F, T (.inl f) (c, a, k, k') = false := fun f hf => hun (.inl f) (by simp [hf])
  have hunW : ∀ w ∈ W, T (.inr w) (c, a, k, k') = false := fun w hw => hun (.inr w) (by simp [hw])
  -- A link of the chain is not a failed one.
  have hnotF : ∀ u v : Fin network.size, ((u.val = c ∧ v.val = a) ∨ (u.val = a ∧ v.val = c) ∨
      (u.val = a ∧ v.val = e.val) ∨ (u.val = e.val ∧ v.val = a)) → (u, v) ∉ FatTree.bothWays network F := by
    intro u v huv hmem
    simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem
    obtain ⟨⟨f1, f2⟩, hf, hm⟩ := hmem
    have := of_decide_eq_false (hunF _ hf)
    apply this
    have hm' : (u.val = f1.val ∧ v.val = f2.val) ∨ (u.val = f2.val ∧ v.val = f1.val) := by
      rcases hm with hm | hm <;> simp only [Prod.mk.injEq] at hm
      · exact Or.inl ⟨congrArg Fin.val hm.1, congrArg Fin.val hm.2⟩
      · exact Or.inr ⟨congrArg Fin.val hm.1, congrArg Fin.val hm.2⟩
    exact touch_of huv hm'
  have hcW : cF ∉ W := fun hw => by
    have := hunW cF hw
    simp [T, cF] at this
  -- The roots and edges of the chain.
  have hbase : ∀ v, Connected (avoiding Root.links (FatTree.bothWays network F) (rootsOf W))
      (avoiding Edge.links (FatTree.bothWays network F) (edgesOf S)) v .base := by
    intro v
    refine .root { router := v, own := [], concl := Idx.base } (mem_avoiding.mpr ⟨?_, ?_⟩) (by simp)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)
    · simp [Root.links]
  have c1 : Connected (avoiding Root.links (FatTree.bothWays network F) (rootsOf W))
      (avoiding Edge.links (FatTree.bothWays network F) (edgesOf S)) cF .route := by
    refine .root { router := cF, own := [Idx.base], concl := Idx.route } (mem_avoiding.mpr ⟨?_, ?_⟩) ?_
    · refine List.mem_append_right _ (List.mem_map.mpr ⟨cF, List.mem_filter.mpr ⟨List.mem_finRange cF, ?_⟩, rfl⟩)
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      exact ⟨hcr, by simpa using hcW⟩
    · simp only [Root.links, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
      rintro x rfl; exact no_self hF cF
    · intro j hj; simp only [List.mem_singleton] at hj; subst hj; exact hbase cF
  have hlc := linksOf_mem (v := aF) hkl'
  have hla := linksOf_mem (v := e) hkl
  have c2 : Connected (avoiding Root.links (FatTree.bothWays network F) (rootsOf W))
      (avoiding Edge.links (FatTree.bothWays network F) (edgesOf S)) aF .route := by
    refine .edge { src := cF, prem := Idx.route, dst := aF, own := [Idx.base], concl := Idx.route }
      (mem_avoiding.mpr ⟨?_, ?_⟩) c1 ?_
    · refine List.mem_flatMap.mpr ⟨aF, List.mem_finRange aF, List.mem_filterMap.mpr
        ⟨(linksOf a)[k']!, Array.mem_toList_iff.mpr hlc, ?_⟩⟩
      have hs : ((linksOf a)[k']!).sender < network.size := by rw [hkc]; exact hcn
      have ho := openFor_of ha5 hkl' (by rw [hkc]; exact hc5) hoc
      rw [hkc] at ho
      simp only [hs, dif_pos, hkc]
      simp [aF, cF, hdc, ho, hcn]
    · simp only [Edge.links, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, or_false]
      rintro x (rfl | rfl)
      · exact hnotF cF aF (Or.inl ⟨rfl, rfl⟩)
      · exact no_self hF aF
    · intro j hj; simp only [List.mem_singleton] at hj; subst hj; exact hbase aF
  refine .edge { src := aF, prem := Idx.route, dst := e, own := [Idx.base], concl := Idx.route }
    (mem_avoiding.mpr ⟨?_, ?_⟩) c2 ?_
  · refine List.mem_flatMap.mpr ⟨e, List.mem_finRange e, List.mem_filterMap.mpr
      ⟨(linksOf e.val)[k]!, Array.mem_toList_iff.mpr hla, ?_⟩⟩
    have hs : ((linksOf e.val)[k]!).sender < network.size := by rw [hka]; exact han
    have ho := openFor_of he5 hkl (by rw [hka]; exact ha5) hoa
    rw [hka] at ho
    simp only [hs, dif_pos, hka]
    simp [aF, hda, ho, han]
  · simp only [Edge.links, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false]
    rintro x (rfl | rfl)
    · exact hnotF aF e (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact no_self hF e
  · intro j hj; simp only [List.mem_singleton] at hj; subst hj; exact hbase e

end FatTree.Exits.K20.Trial
