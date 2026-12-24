import LeanBatfishLib

/-!
# General lemmas

* `localBest_network`: the locally originated routes keep a route of every network.
* `exports_mem_keep`: `exports_mem` for a best path that is active or originated by the router.
* `mem_mainRib_of_min`: the main RIB keeps a route that no route of its network beats.
* `render_inj`: an AS path that renders as a path of single ASes is that path.
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model

/-! ## Selecting routes -/

theorem foldl_keepsNet {f : Array Route → Route → Array Route}
    (hstep : ∀ acc r, (∃ z ∈ f acc r, z.network = r.network) ∧
      ∀ z ∈ acc, ∃ z' ∈ f acc r, z'.network = z.network) {y : Route} :
    ∀ (l : List Route) (acc : Array Route), (y ∈ l ∨ ∃ z ∈ acc, z.network = y.network) →
      ∃ z ∈ l.foldl f acc, z.network = y.network
  | [], acc, h => by
    rcases h with h | h
    · cases h
    · simpa using h
  | r :: l, acc, h => by
    simp only [List.foldl_cons]
    apply foldl_keepsNet hstep l
    rcases h with h | ⟨z, hz, hzn⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr ((hstep acc y).1)
      · exact Or.inl h
    · obtain ⟨z', hz', hn⟩ := (hstep acc r).2 z hz
      exact Or.inr ⟨z', hz', hn.trans hzn⟩

/-- `localBest` keeps a route of every network it is offered. -/
theorem localBest_network {p : BgpProcess} {rs : Array Route} {y : Route} (hy : y ∈ rs) :
    ∃ z ∈ localBest p rs, z.network = y.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  refine foldl_keepsNet ?_ _ _ (Or.inl (Array.mem_toList_iff.mpr hy))
  intro acc r
  dsimp only
  split
  · exact ⟨⟨r, Array.mem_push_self, rfl⟩, fun z hz => ⟨z, Array.mem_push_of_mem _ hz, rfl⟩⟩
  · rename_i i hi
    obtain ⟨hlt, hp, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hnet : acc[i].network = r.network := hp.1
    split
    · refine ⟨⟨r, ?_, rfl⟩, fun z hz => ?_⟩
      · simpa using Array.mem_setIfInBounds (a := r) hlt
      · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hz
        by_cases hij : i = j
        · subst hij
          exact ⟨r, by simpa using Array.mem_setIfInBounds (a := r) hlt, hnet.symm⟩
        · refine ⟨acc[j], ?_, rfl⟩
          have : (acc.setIfInBounds i r)[j]'(by simp [hj]) = acc[j] := by
            rw [Array.getElem_setIfInBounds hj, if_neg hij]
          simp only [Array.set!_eq_setIfInBounds]
          rw [← this]
          exact Array.getElem_mem _
    · exact ⟨⟨acc[i], Array.getElem_mem _, hnet⟩, fun z hz => ⟨z, hz, rfl⟩⟩

/-- `exports_mem`, for a best path the router keeps because it is active or because it
originated it. -/
theorem exports_mem_keep {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ (r.bgp.map (·.receivedFrom)) = some .self))
    {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · rcases hkeep with h | ⟨h1, h2⟩
      · simp [h, he, bind, Except.bind, pure, Except.pure]
      · simp [h1, h2, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- The main RIB keeps a routing route that no routing route of its network beats. -/
theorem mem_mainRib_of_min {rs : Array Route} {s : Route} (hs : s ∈ rs)
    (hnr : s.nonRouting = false)
    (hmin : ∀ y ∈ rs, y.network = s.network → y.nonRouting = false →
      Rib.morePreferred (Rib.mainPreference y) (Rib.mainPreference s) = false) :
    s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = s.network
  · exact Or.inr (hmin y hy hyn (by simpa using hynr))
  · exact Or.inl hyn

/-! ## AS paths and their rendering -/

/-- The characters of a string satisfy `Q`. -/
def AllChars (Q : Char → Prop) (s : String) : Prop := ∀ c ∈ s.toList, Q c

theorem allChars_append {Q : Char → Prop} {a b : String} (ha : AllChars Q a)
    (hb : AllChars Q b) : AllChars Q (a ++ b) := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  exact hc.elim (ha c) (hb c)

theorem allChars_intercalate {Q : Char → Prop} {sep : String} (hsep : AllChars Q sep) :
    ∀ {l : List String}, (∀ x ∈ l, AllChars Q x) → AllChars Q (sep.intercalate l)
  | [], _ => by intro c hc; simp at hc
  | [x], h => by simpa using h x (by simp)
  | x :: y :: l, h => by
    rw [String.intercalate_cons_cons]
    exact allChars_append (allChars_append (h x (by simp)) hsep)
      (allChars_intercalate hsep (fun z hz => h z (List.mem_cons_of_mem _ hz)))

theorem digit_of_repr {n : Nat} {c : Char} (hc : c ∈ (toString n).toList) : c.isDigit = true := by
  have hc : c ∈ (Nat.repr n).toList := hc
  rw [Nat.toList_repr] at hc
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

theorem noSpace_repr (n : Nat) : AllChars (· ≠ ' ') (toString n) := by
  intro c hc he
  have := digit_of_repr hc
  subst he
  simp at this

/-- No segment renders with a space. -/
theorem noSpace_toString (s : AsSet) : AllChars (· ≠ ' ') s.toString := by
  have hlit : ∀ t ∈ [",", "{", "}", "(", ")", "[", "]"], AllChars (· ≠ ' ') t := by
    intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro c hc; simp at hc; subst hc; decide)
  have hbody : AllChars (· ≠ ' ') (",".intercalate (s.asns.toList.map toString)) :=
    allChars_intercalate (hlit "," (by simp)) (by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨n, _, rfl⟩ := hy; exact noSpace_repr n)
  unfold AsSet.toString
  split
  · exact hbody
  all_goals
    exact allChars_append (allChars_append (hlit _ (by simp)) hbody) (hlit _ (by simp))

/-- A segment that renders as a number is that AS alone. -/
theorem eq_single_of_toString {s : AsSet} {n : Nat} (h : s.toString = toString n) :
    s = AsSet.single n := by
  have hd : ∀ c ∈ (toString n).toList, c.isDigit = true := fun c hc => digit_of_repr hc
  have hne : (toString n).toList ≠ [] := by
    intro he
    have : toString n = "" := String.toList_inj.mp (by simpa using he)
    exact Nat.repr_ne_empty this
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
  have hc : c.isDigit = true := hd c (by rw [hcs]; simp)
  revert h
  unfold AsSet.toString
  split
  · rename_i hconf hsize
    obtain ⟨⟨l⟩, conf⟩ := s
    simp only at hconf hsize
    subst hconf
    match l, hsize with
    | [a], _ =>
      intro h
      have : a = n := by
        have h' : toString a = toString n := by simpa using h
        exact Nat.repr_inj.mp h'
      subst this
      rfl
  all_goals
    intro h
    have := congrArg String.toList h
    rw [hcs] at this
    simp at this
    rw [← this.1] at hc
    simp at hc

/-- The characters of a string joined by spaces: `J [a, b] = a ++ ' ' :: b`. -/
def J : List (List Char) → List Char
  | [] => []
  | [a] => a
  | a :: b :: l => a ++ ' ' :: J (b :: l)

theorem toList_intercalate (l : List String) :
    (" ".intercalate l).toList = J (l.map String.toList) := by
  match l with
  | [] => simp [J]
  | [a] => simp [J]
  | a :: b :: l =>
    rw [String.intercalate_cons_cons]
    simp only [String.toList_append, List.map_cons, J]
    rw [← List.map_cons, ← toList_intercalate (b :: l)]
    simp

theorem J_cons (a : List Char) (l : List (List Char)) :
    J (a :: l) = a ++ (if l = [] then [] else ' ' :: J l) := by
  cases l with
  | nil => simp [J]
  | cons b l => simp [J]

theorem J_ne_nil {l : List (List Char)} (h : ∀ a ∈ l, a ≠ []) (hl : l ≠ []) : J l ≠ [] := by
  match l with
  | [] => exact absurd rfl hl
  | a :: l =>
    rw [J_cons]
    intro he
    exact h a (by simp) (List.append_eq_nil_iff.mp he).1

/-- Splitting at the first space. -/
theorem split_space : ∀ {a b X Y : List Char}, ' ' ∉ a → ' ' ∉ b →
    (X = [] ∨ ∃ q, X = ' ' :: q) → (Y = [] ∨ ∃ q, Y = ' ' :: q) → a ++ X = b ++ Y →
    a = b ∧ X = Y
  | [], [], _, _, _, _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], d :: b, X, Y, _, hb, hX, _, h => by
    simp only [List.nil_append, List.cons_append] at h
    rcases hX with rfl | ⟨q, rfl⟩
    · cases h
    · simp only [List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) hb
  | c :: a, [], X, Y, ha, _, _, hY, h => by
    simp only [List.nil_append, List.cons_append] at h
    rcases hY with rfl | ⟨q, rfl⟩
    · cases h
    · simp only [List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) ha
  | c :: a, d :: b, X, Y, ha, hb, hX, hY, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := split_space (fun h' => ha (List.mem_cons_of_mem _ h'))
      (fun h' => hb (List.mem_cons_of_mem _ h')) hX hY h
    exact ⟨by rw [this.1], this.2⟩

theorem render_inj_list : ∀ (ps : List AsSet) (ns : List Nat),
    J (ps.map fun s => s.toString.toList) = J (ns.map fun n => (toString n).toList) →
    ps = ns.map AsSet.single
  | [], [], _ => rfl
  | [], n :: ns, h => by
    exfalso
    refine J_ne_nil (l := (n :: ns).map fun n => (toString n).toList) ?_ (by simp) h.symm
    intro a ha he
    simp only [List.mem_map] at ha
    obtain ⟨m, _, rfl⟩ := ha
    exact Nat.repr_ne_empty (String.toList_inj.mp (by simpa using he) : toString m = "")
  | s :: ps, [], h => by
    exfalso
    refine J_ne_nil (l := (s :: ps).map fun s => s.toString.toList) ?_ (by simp) h
    intro a ha he
    simp only [List.mem_map] at ha
    obtain ⟨t, _, rfl⟩ := ha
    exact AsSet.toString_ne_empty t (String.toList_inj.mp (by simpa using he) : t.toString = "")
  | s :: ps, n :: ns, h => by
    simp only [List.map_cons, J_cons, List.map_eq_nil_iff] at h
    have hX : ∀ (c : Prop) [Decidable c] (t : List Char), (if c then [] else ' ' :: t) = [] ∨
        ∃ q, (if c then [] else ' ' :: t) = ' ' :: q := by
      intro c _ t; split
      · exact Or.inl rfl
      · exact Or.inr ⟨_, rfl⟩
    obtain ⟨h1, h2⟩ := split_space (fun h => noSpace_toString s ' ' h rfl)
      (fun h => noSpace_repr n ' ' h rfl) (hX _ _) (hX _ _) h
    have hs : s = AsSet.single n := eq_single_of_toString (String.toList_inj.mp h1)
    subst hs
    simp only [List.map_cons, List.cons.injEq, true_and]
    by_cases hps : ps = [] <;> by_cases hns : ns = []
    · subst hps; subst hns; rfl
    · simp [hps, hns] at h2
    · simp [hps, hns] at h2
    · simp only [hps, hns, ↓reduceIte, List.cons.injEq, true_and] at h2
      exact render_inj_list ps ns h2

/-- **An AS path that renders as a path of single ASes is that path.** -/
theorem render_inj {p : AsPath} {ns : List Nat}
    (h : p.render = AsPath.render (ns.map AsSet.single).toArray) :
    p = (ns.map AsSet.single).toArray := by
  obtain ⟨ps⟩ := p
  have := congrArg String.toList h
  simp only [AsPath.render, toList_intercalate, List.map_map] at this
  have h' : J (ps.map fun s => s.toString.toList) = J (ns.map fun n => (toString n).toList) := by
    simpa [Function.comp_def, AsSet.toString_single] using this
  rw [render_inj_list ps ns h']

end FatTree.Open.K12.Trial
