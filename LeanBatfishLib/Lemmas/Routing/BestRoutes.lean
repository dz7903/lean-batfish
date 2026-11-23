import LeanBatfishLib.Lemmas.Forwarding.Resolution

/-!
# Which routes a router selects

Facts about route selection, for liveness proofs:
- a table built by `bestBy` (the main RIB, IS-IS tables) has a route for every prefix it is
  offered a route for (`bestBy_nonempty`, `mainRib_nonempty`), and keeps a route that is the only
  one offered for its prefix (`mem_mainRib_of_only`);
- the BGP RIB selects a route for every prefix it has a candidate for (`selectBgp_nonempty`),
  and, when some candidates beat all the others whatever the IGP costs and arrival order
  (`Bgp.prefCmp`), it selects one of them (`selectBgp_dominant`);
- removing older routes from the same source keeps a route of each source
  (`evictSameSource_source`).
-/

namespace LeanBatfish.Model

open Reasoning

/-! ## Tables built by `bestBy` -/

/-- A list has an element that no element is strictly preferred to. -/
theorem exists_least (key : Route → Nat × Nat) :
    ∀ (l : List Route), l ≠ [] → ∃ m ∈ l, ∀ y ∈ l, Rib.morePreferred (key y) (key m) = false := by
  intro l hl
  induction l with
  | nil => exact absurd rfl hl
  | cons a as ih =>
    by_cases has : as = []
    · subst has
      refine ⟨a, by simp, fun y hy => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy
      simp [Rib.morePreferred]
    · obtain ⟨m, hm, hmin⟩ := ih has
      by_cases hlt : Rib.morePreferred (key a) (key m) = true
      · refine ⟨a, by simp, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · simp [Rib.morePreferred]
        · have h1 := hmin y hy
          generalize key a = ka at hlt h1 ⊢
          generalize key m = km at hlt h1 ⊢
          generalize key y = ky at hlt h1 ⊢
          obtain ⟨a1, a2⟩ := ka; obtain ⟨b1, b2⟩ := km; obtain ⟨c1, c2⟩ := ky
          simp only [Rib.morePreferred, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
            beq_iff_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_imp] at *
          omega
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · simpa using hlt
        · exact hmin y hy

theorem mem_dedup_of_mem {rs : Array Route} {x : Route} (h : x ∈ rs) : x ∈ dedup rs := by
  unfold dedup
  rw [← Array.foldl_toList]
  have h := Array.mem_toList_iff.mpr h
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ x ∈ acc) →
      x ∈ l.foldl (fun acc r => if acc.contains r then acc else acc.push r) acc from
    this _ _ (Or.inl h)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · right; split
        · rename_i hc; exact Array.contains_iff_mem.mp hc
        · simp
      · exact Or.inl h
    · right; split
      · exact h
      · exact Array.mem_push_of_mem _ h

/-- A table built by `bestBy` keeps, for every route it is offered, a route of the same
prefix that is at least as good. -/
theorem bestBy_least {key : Route → Nat × Nat} {rs : Array Route} {r : Route} (hr : r ∈ rs) :
    ∃ y ∈ LeanBatfish.bestBy key rs, y.network = r.network ∧
      Rib.morePreferred (key r) (key y) = false := by
  have hne : (rs.toList.filter (·.network == r.network)) ≠ [] := by
    intro he
    have : r ∈ rs.toList.filter (·.network == r.network) :=
      List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hr, by simp⟩
    rw [he] at this; cases this
  obtain ⟨m, hm, hmin⟩ := exists_least key _ hne
  obtain ⟨hmr, hmp⟩ := List.mem_filter.mp hm
  have hmp : m.network = r.network := by simpa using hmp
  refine ⟨m, ?_, hmp, hmin r (List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hr, by simp⟩)⟩
  unfold LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_toList_iff.mp hmr, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  by_cases hyn : y.network = m.network
  · right
    exact hmin y (List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hy, by simp [hyn, hmp]⟩)
  · exact Or.inl hyn

/-- A table built by `bestBy` has a route for every prefix it is offered one for. -/
theorem bestBy_nonempty {key : Route → Nat × Nat} {rs : Array Route} {p : Prefix}
    (h : ∃ r ∈ rs, r.network = p) : ∃ y ∈ LeanBatfish.bestBy key rs, y.network = p := by
  obtain ⟨r, hr, rfl⟩ := h
  obtain ⟨y, hy, hn, _⟩ := bestBy_least (key := key) hr
  exact ⟨y, hy, hn⟩

/-- The main RIB has a route for every prefix it is offered a routing route for. -/
theorem mainRib_nonempty {rs : Array Route} {p : Prefix}
    (h : ∃ r ∈ rs, r.network = p ∧ r.nonRouting = false) : ∃ y ∈ mainRib rs, y.network = p := by
  obtain ⟨r, hr, hp, hnr⟩ := h
  exact bestBy_nonempty ⟨r, Array.mem_filter.mpr ⟨hr, by simp [hnr]⟩, hp⟩

/-- The main RIB keeps a routing route that is the only routing route offered for its prefix. -/
theorem mem_mainRib_of_only {rs : Array Route} {s : Route} (hs : s ∈ rs) (hnr : s.nonRouting = false)
    (honly : ∀ y ∈ rs, y.network = s.network → y.nonRouting = false → y = s) : s ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hs, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y hy
  have ⟨hy, hynr⟩ := Array.mem_filter.mp hy
  by_cases hyn : y.network = s.network
  · right
    rw [honly y hy hyn (by simpa using hynr)]
    simp [Rib.morePreferred]
  · exact Or.inl hyn

/-! ## The BGP RIB -/

theorem keepBest_nonempty {cmp : Route → Route → Int} {rs : Array Route} (h : rs ≠ #[]) :
    keepBest cmp rs ≠ #[] := by
  unfold keepBest
  rw [← Array.foldl_toList]
  have hl : rs.toList ≠ [] := by simpa using h
  suffices ∀ (l : List Route) (kept : Array Route), (l ≠ [] ∨ kept ≠ #[]) →
      l.foldl (fun kept r => match kept[0]? with
        | none => #[r]
        | some first =>
          let c := cmp r first
          if c < 0 then kept
          else if c == 0 then (if kept.contains r then kept else kept.push r)
          else #[r]) kept ≠ #[] from this _ _ (Or.inl hl)
  intro l
  induction l with
  | nil => intro kept h; simpa using h
  | cons a as ih =>
    intro kept _
    simp only [List.foldl_cons]
    apply ih
    right
    split
    · simp
    · rename_i first hfirst
      have hk : kept ≠ #[] := by intro he; rw [he] at hfirst; simp at hfirst
      split
      · exact hk
      · split
        · split
          · exact hk
          · simp
        · simp

theorem bestPath_some {cmp : Route → Route → Int} {kept : Array Route} (h : kept ≠ #[]) :
    ∃ b, bestPath cmp kept = some b := by
  unfold bestPath
  cases hk : kept[0]? with
  | none =>
    exfalso; apply h
    have := Array.getElem?_eq_none_iff.mp hk
    exact Array.eq_empty_of_size_eq_zero (by omega)
  | some first => exact ⟨_, rfl⟩

theorem mem_arrivalOrder {old cands : Array Route} {p : Prefix} {x : Route} (hx : x ∈ cands)
    (hp : x.network = p) : x ∈ arrivalOrder old cands p := by
  unfold arrivalOrder
  dsimp only
  have hm : x ∈ dedup (cands.filter (·.network == p)) :=
    mem_dedup_of_mem (Array.mem_filter.mpr ⟨hx, by simp [hp]⟩)
  by_cases hc : (old.filter fun r => r.network == p && (dedup (cands.filter (·.network == p))).contains r).contains x
  · exact Array.mem_append_left _ (Array.contains_iff_mem.mp hc)
  · refine Array.mem_append_right _ (Array.mem_filter.mpr ⟨hm, ?_⟩)
    have := Bool.eq_false_iff.mpr hc
    rw [this]; rfl

theorem arrivalOrder_network {old cands : Array Route} {p : Prefix} {x : Route}
    (hx : x ∈ arrivalOrder old cands p) : x ∈ cands ∧ x.network = p := by
  unfold arrivalOrder at hx
  dsimp only at hx
  rcases Array.mem_append.mp hx with hx | hx
  · have ⟨_, h2⟩ := Array.mem_filter.mp hx
    simp only [Bool.and_eq_true, beq_iff_eq, Array.contains_iff_mem] at h2
    have := (Array.mem_filter.mp (mem_dedup h2.2))
    exact ⟨this.1, by simpa using this.2⟩
  · have := (Array.mem_filter.mp (mem_dedup (Array.mem_filter.mp hx).1))
    exact ⟨this.1, by simpa using this.2⟩

/-- The prefixes `selectBgp` decides. -/
abbrev selectPrefixes (old cands : Array Route) : Array Prefix :=
  (old ++ cands).foldl (init := #[]) fun ps r =>
    if !ps.contains r.network && cands.any (·.network == r.network) then ps.push r.network else ps

theorem mem_selectPrefixes {old cands : Array Route} {c : Route} (hc : c ∈ cands) :
    c.network ∈ selectPrefixes old cands := by
  unfold selectPrefixes
  rw [← Array.foldl_toList]
  have hc' : c ∈ (old ++ cands).toList := by simp [hc]
  suffices ∀ (l : List Route) (ps : Array Prefix), (c ∈ l ∨ c.network ∈ ps) →
      c.network ∈ l.foldl (fun ps r =>
        if !ps.contains r.network && cands.any (·.network == r.network) then ps.push r.network
        else ps) ps from this _ _ (Or.inl hc')
  intro l
  induction l with
  | nil => intro ps h; simpa using h
  | cons a as ih =>
    intro ps h
    simp only [List.foldl_cons]
    apply ih
    have hany : cands.any (·.network == c.network) = true := Array.any_eq_true'.mpr ⟨c, hc, by simp⟩
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · right
        split
        · simp
        · rename_i hn
          have : ps.contains c.network = true := by
            cases h' : ps.contains c.network <;> simp_all
          exact Array.contains_iff_mem.mp this
      · exact Or.inl h
    · right
      split
      · exact Array.mem_push_of_mem _ h
      · exact h

/-- The step of `keepBest`. -/
abbrev keepStep (cmp : Route → Route → Int) (kept : Array Route) (r : Route) : Array Route :=
  match kept[0]? with
  | none => #[r]
  | some first =>
    let c := cmp r first
    if c < 0 then kept
    else if c == 0 then (if kept.contains r then kept else kept.push r)
    else #[r]

theorem keepStep_sub {cmp : Route → Route → Int} {kept : Array Route} {r x : Route}
    (h : x ∈ keepStep cmp kept r) : x ∈ kept ∨ x = r := by
  unfold keepStep at h
  split at h
  · simp at h; exact Or.inr h
  · dsimp only at h
    split at h
    · exact Or.inl h
    · split at h
      · split at h
        · exact Or.inl h
        · exact Array.mem_push.mp h
      · simp at h; exact Or.inr h

/-- **Dominance in a BGP RIB**: if some routes (`S`) are among the candidates and each beats
every other candidate both ways, the RIB keeps only routes of `S`. -/
theorem keepBest_dominant {cmp : Route → Route → Int} {rs : Array Route} {S : Route → Prop}
    (hS : ∃ s ∈ rs, S s)
    (hdom : ∀ c ∈ rs, ¬ S c → ∀ s ∈ rs, S s → cmp c s < 0 ∧ cmp s c > 0) :
    ∀ x ∈ keepBest cmp rs, S x := by
  unfold keepBest
  rw [← Array.foldl_toList]
  have key : ∀ (l : List Route) (kept : Array Route), (∀ x ∈ kept, x ∈ rs) → (∀ x ∈ l, x ∈ rs) →
      ((∀ x ∈ kept, S x) ∨ (∀ x ∈ kept, ¬ S x)) →
      ((∃ s ∈ l, S s) ∨ ((∀ x ∈ kept, S x) ∧ kept ≠ #[])) →
      ∀ x ∈ l.foldl (keepStep cmp) kept, S x := by
    intro l
    induction l with
    | nil =>
      intro kept _ _ _ hseen x hx
      rcases hseen with ⟨_, h, _⟩ | ⟨h, _⟩
      · cases h
      · exact h x hx
    | cons r l ih =>
      intro kept hk hl hgood hseen
      simp only [List.foldl_cons]
      have hr : r ∈ rs := hl r List.mem_cons_self
      apply ih _ (fun x hx => by rcases keepStep_sub hx with h | rfl; exact hk x h; exact hr)
        (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      all_goals
        unfold keepStep
        split
        case h_1 hnone =>
          have hke : kept = #[] := by
            have := Array.getElem?_eq_none_iff.mp hnone
            exact Array.eq_empty_of_size_eq_zero (by omega)
          subst hke
          by_cases hsr : S r
          · first
              | exact Or.inl (fun x hx => by simp at hx; subst hx; exact hsr)
              | exact Or.inr ⟨fun x hx => by simp at hx; subst hx; exact hsr, by simp⟩
          · first
              | exact Or.inr (fun x hx => by simp at hx; subst hx; exact hsr)
              | (rcases hseen with ⟨s, hs, hss⟩ | ⟨_, hne⟩
                 · rcases List.mem_cons.mp hs with rfl | hs
                   · exact absurd hss hsr
                   · exact Or.inl ⟨s, hs, hss⟩
                 · exact absurd rfl hne)
        case h_2 first hfirst =>
          have hf : first ∈ kept := Array.mem_of_getElem? hfirst
          have hne : kept ≠ #[] := by intro he; rw [he] at hfirst; simp at hfirst
          dsimp only
          by_cases hsr : S r
          · rcases hgood with hall | hnone
            · -- Kept routes are in `S`, and so is `r`.
              split
              · first | exact Or.inl hall | exact Or.inr ⟨hall, hne⟩
              · split
                · split
                  · first | exact Or.inl hall | exact Or.inr ⟨hall, hne⟩
                  · first
                      | exact Or.inl (fun x hx => by
                          rcases Array.mem_push.mp hx with h | rfl; exact hall x h; exact hsr)
                      | exact Or.inr ⟨fun x hx => by
                          rcases Array.mem_push.mp hx with h | rfl; exact hall x h; exact hsr, by simp⟩
                · first
                    | exact Or.inl (fun x hx => by simp at hx; subst hx; exact hsr)
                    | exact Or.inr ⟨fun x hx => by simp at hx; subst hx; exact hsr, by simp⟩
            · -- `r` beats the first kept route, which is not in `S`.
              have hgt := (hdom first (hk first hf) (hnone first hf) r hr hsr).2
              have h1 : ¬ cmp r first < 0 := by omega
              have h2 : ¬ (cmp r first == 0) = true := by simp; omega
              simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
              first
                | exact Or.inl (fun x hx => by simp at hx; subst hx; exact hsr)
                | exact Or.inr ⟨fun x hx => by simp at hx; subst hx; exact hsr, by simp⟩
          · rcases hgood with hall | hnone
            · -- `r` loses to the first kept route, which is in `S`.
              by_cases hkS : ∀ x ∈ kept, S x
              · have hlt := (hdom r hr hsr first (hk first hf) (hkS first hf)).1
                simp only [hlt, ↓reduceIte]
                first | exact Or.inl hkS | exact Or.inr ⟨hkS, hne⟩
              · exact absurd hall hkS
            · split
              · first
                  | exact Or.inr hnone
                  | (rcases hseen with ⟨s, hs, hss⟩ | ⟨hs, _⟩
                     · rcases List.mem_cons.mp hs with rfl | hs
                       · exact absurd hss hsr
                       · exact Or.inl ⟨s, hs, hss⟩
                     · exact absurd (hs first hf) (hnone first hf))
              · split
                · split
                  · first
                      | exact Or.inr hnone
                      | (rcases hseen with ⟨s, hs, hss⟩ | ⟨hs, _⟩
                         · rcases List.mem_cons.mp hs with rfl | hs
                           · exact absurd hss hsr
                           · exact Or.inl ⟨s, hs, hss⟩
                         · exact absurd (hs first hf) (hnone first hf))
                  · first
                      | exact Or.inr (fun x hx => by
                          rcases Array.mem_push.mp hx with h | rfl; exact hnone x h; exact hsr)
                      | (rcases hseen with ⟨s, hs, hss⟩ | ⟨hs, _⟩
                         · rcases List.mem_cons.mp hs with rfl | hs
                           · exact absurd hss hsr
                           · exact Or.inl ⟨s, hs, hss⟩
                         · exact absurd (hs first hf) (hnone first hf))
                · first
                    | exact Or.inr (fun x hx => by simp at hx; subst hx; exact hsr)
                    | (rcases hseen with ⟨s, hs, hss⟩ | ⟨hs, _⟩
                       · rcases List.mem_cons.mp hs with rfl | hs
                         · exact absurd hss hsr
                         · exact Or.inl ⟨s, hs, hss⟩
                       · exact absurd (hs first hf) (hnone first hf))
  obtain ⟨s, hs, hss⟩ := hS
  exact key _ _ (by simp) (fun x hx => Array.mem_toList_iff.mp hx) (Or.inl (by simp))
    (Or.inl ⟨s, Array.mem_toList_iff.mpr hs, hss⟩)

/-- Push a route if there is one. -/
def pushOpt (best : Array Route) : Option Route → Array Route
  | some b => best.push b
  | none => best

theorem foldPrefixes_best {α : Type} (bp : Prefix → Option Route) (f : α × Array Route → Prefix → α × Array Route)
    (hf : ∀ acc p, (f acc p).2 = pushOpt acc.2 (bp p)) :
    ∀ (L : List Prefix) (init : α × Array Route),
    (∀ p ∈ L, ∀ b, bp p = some b → b ∈ (L.foldl f init).2) ∧
    (∀ x ∈ (L.foldl f init).2, x ∈ init.2 ∨ ∃ p ∈ L, bp p = some x) := by
  have mono : ∀ (L : List Prefix) (acc : α × Array Route), ∀ x ∈ acc.2, x ∈ (L.foldl f acc).2 := by
    intro L
    induction L with
    | nil => intro acc x hx; exact hx
    | cons r L ih =>
      intro acc x hx
      simp only [List.foldl_cons]
      apply ih
      rw [hf]
      unfold pushOpt
      split
      · exact Array.mem_push_of_mem _ hx
      · exact hx
  intro L
  induction L with
  | nil => intro init; simp
  | cons q L ih =>
    intro init
    simp only [List.foldl_cons]
    obtain ⟨ih1, ih2⟩ := ih (f init q)
    refine ⟨fun p hp b hb => ?_, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hp with rfl | hp
      · apply mono
        rw [hf, hb]; simp [pushOpt]
      · exact ih1 p hp b hb
    · rcases ih2 x hx with h | ⟨p, hp, hpb⟩
      · rw [hf] at h
        revert h
        unfold pushOpt
        split
        · rename_i b hb
          intro h
          rcases Array.mem_push.mp h with h | rfl
          · exact Or.inl h
          · exact Or.inr ⟨q, List.mem_cons_self, hb⟩
        · exact fun h => Or.inl h
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpb⟩

/-- What `selectBgp` decides at one prefix. -/
abbrev keptAt (st : Bgp.RibSettings) (main : Rib) (old cands : Array Route) (p : Prefix) :
    Array Route :=
  keepBest (Bgp.comparePreference st (Bgp.igpCost main) (arrivalIn (arrivalOrder old cands p)))
    (arrivalOrder old cands p)

/-- The best path `selectBgp` picks at one prefix. -/
abbrev bestAt (st : Bgp.RibSettings) (main : Rib) (old cands : Array Route) (p : Prefix) :
    Option Route :=
  bestPath (Bgp.bestPathCompare st (arrivalIn (arrivalOrder old cands p))) (keptAt st main old cands p)

set_option maxHeartbeats 4000000 in
theorem selectBgp_best (st : Bgp.RibSettings) (main : Rib) (old cands : Array Route) :
    (∀ p ∈ selectPrefixes old cands, ∀ b, bestAt st main old cands p = some b →
      b ∈ (selectBgp st main old cands).2) ∧
    (∀ x ∈ (selectBgp st main old cands).2, ∃ p ∈ selectPrefixes old cands,
      bestAt st main old cands p = some x) := by
  unfold selectBgp
  rw [← Array.foldl_toList]
  refine ⟨fun p hp b hb => ?_, fun x hx => ?_⟩
  · exact (foldPrefixes_best (bestAt st main old cands) _ (fun acc p => by
      obtain ⟨kept, best⟩ := acc; dsimp only; unfold pushOpt bestAt keptAt; split <;> simp_all)
      _ _).1 p (Array.mem_toList_iff.mpr hp) b hb
  · rcases (foldPrefixes_best (bestAt st main old cands) _ (fun acc p => by
      obtain ⟨kept, best⟩ := acc; dsimp only; unfold pushOpt bestAt keptAt; split <;> simp_all)
      _ _).2 x hx with h | ⟨p, hp, hpb⟩
    · simp at h
    · exact ⟨p, Array.mem_toList_iff.mp hp, hpb⟩

/-- **The BGP RIB selects a route for every prefix it has a candidate for.** -/
theorem selectBgp_nonempty {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {c : Route} (hc : c ∈ cands) : ∃ b ∈ (selectBgp st main old cands).2, b.network = c.network := by
  have hord : arrivalOrder old cands c.network ≠ #[] := by
    intro he
    have := mem_arrivalOrder (old := old) hc rfl
    rw [he] at this; simp at this
  obtain ⟨b, hb⟩ := bestPath_some (cmp := Bgp.bestPathCompare st
    (arrivalIn (arrivalOrder old cands c.network))) (keepBest_nonempty hord)
  refine ⟨b, (selectBgp_best st main old cands).1 _ (mem_selectPrefixes hc) b hb, ?_⟩
  exact (arrivalOrder_network (mem_keepBest (mem_bestPath hb))).2

/-- **Dominant candidates win.** If some candidates for prefix `p` (`S`) beat every other
candidate for `p` both ways, whatever the IGP costs and arrival order, every best path the BGP
RIB selects for `p` is one of them. -/
theorem selectBgp_dominant {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {p : Prefix} {S : Route → Prop} (hS : ∃ s ∈ cands, s.network = p ∧ S s)
    (hdom : ∀ c ∈ cands, c.network = p → ¬ S c → ∀ s ∈ cands, s.network = p → S s →
      ∀ igp arr, Bgp.comparePreference st igp arr c s < 0 ∧ Bgp.comparePreference st igp arr s c > 0) :
    ∀ x ∈ (selectBgp st main old cands).2, x.network = p → S x := by
  intro x hx hxp
  obtain ⟨q, _, hq⟩ := (selectBgp_best st main old cands).2 x hx
  have hxk := mem_bestPath hq
  have hxq := (arrivalOrder_network (mem_keepBest hxk)).2
  have hqp : q = p := hxq.symm.trans hxp
  subst hqp
  refine keepBest_dominant ?_ ?_ x hxk
  · obtain ⟨s, hs, hsp, hss⟩ := hS
    exact ⟨s, mem_arrivalOrder hs hsp, hss⟩
  · intro c hc hcs s hs hss
    have hc' := arrivalOrder_network hc
    have hs' := arrivalOrder_network hs
    exact hdom c hc'.1 hc'.2 hcs s hs'.1 hs'.2 hss _ _

/-! ## Removing older routes from the same source -/

/-- The source `evictSameSource` compares routes by. -/
def sourceKey (x : Route) : Prefix × Option ReceivedFrom × Option (Option Nat) :=
  (x.network, x.bgp.map (·.receivedFrom), x.bgp.map (·.pathId))

/-- Removing older routes from the same source keeps a route of each source. -/
theorem evictSameSource_source {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ evictSameSource rs, sourceKey y = sourceKey x := by
  unfold evictSameSource
  rw [← Array.foldl_toList]
  have hx := Array.mem_toList_iff.mpr hx
  suffices ∀ (l : List Route) (acc : Array Route), (x ∈ l ∨ ∃ y ∈ acc, sourceKey y = sourceKey x) →
      ∃ y ∈ l.foldl (fun acc r =>
        let trackable := (r.bgp.map (·.isTrackableLocal)).getD false
        let source (x : Route) := (x.network, x.bgp.map (·.receivedFrom), x.bgp.map (·.pathId))
        if trackable then acc.push r else (acc.filter (source · != source r)).push r) acc,
        sourceKey y = sourceKey x from this _ _ (Or.inl hx)
  intro l
  induction l with
  | nil => intro acc h; simpa using h
  | cons a as ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨y, hy, hyx⟩
    · rcases List.mem_cons.mp h with rfl | h
      · right; split
        · exact ⟨x, Array.mem_push_self, rfl⟩
        · exact ⟨x, Array.mem_push_self, rfl⟩
      · exact Or.inl h
    · right; split
      · exact ⟨y, Array.mem_push_of_mem _ hy, hyx⟩
      · by_cases hs : sourceKey y = sourceKey a
        · exact ⟨a, Array.mem_push_self, hs.symm.trans hyx⟩
        · refine ⟨y, Array.mem_push_of_mem _ (Array.mem_filter.mpr ⟨hy, ?_⟩), hyx⟩
          simpa [sourceKey] using hs

end LeanBatfish.Model

namespace LeanBatfish.Bgp

/-- The comparison of two routes on the criteria that do not depend on IGP costs or arrival
order: weight, local preference, aggregates, AS-path length, origin, eBGP over iBGP, MED. -/
def prefCmp (a b : Route) : Int :=
  let la := a.bgp.getD {}
  let ra := b.bgp.getD {}
  ([cmpHigher la.weight ra.weight, cmpHigher la.localPreference ra.localPreference,
    cmpHigher (aggregatePreference a.protocol) (aggregatePreference b.protocol),
    cmpLower la.asPath.length ra.asPath.length,
    cmpHigher la.originType.preference ra.originType.preference,
    cmpHigher (typeCost a.protocol) (typeCost b.protocol), cmpLower a.metric b.metric].find? (· != 0)).getD 0

theorem comparePreference_eq_prefCmp (st : RibSettings) (igp arr : Route → Nat) (a b : Route)
    (hloc : ¬ (st.localOriginationTieBreaker != .noPreference &&
      (a.bgp.getD {}).originMechanism != (b.bgp.getD {}).originMechanism &&
      (a.bgp.getD {}).isTrackableLocal && (b.bgp.getD {}).isTrackableLocal) = true)
    (h : prefCmp a b ≠ 0) : comparePreference st igp arr a b = prefCmp a b := by
  unfold comparePreference prefCmp at *
  simp only [Bool.not_eq_true] at hloc
  simp only [hloc, Bool.false_eq_true, ↓reduceIte, List.forIn_cons, List.forIn_nil, Id.run,
    List.find?_cons, List.find?_nil] at *
  generalize cmpHigher (a.bgp.getD {}).weight (b.bgp.getD {}).weight = c1 at *
  generalize cmpHigher (a.bgp.getD {}).localPreference (b.bgp.getD {}).localPreference = c2 at *
  generalize cmpHigher (aggregatePreference a.protocol) (aggregatePreference b.protocol) = c3 at *
  generalize cmpLower (a.bgp.getD {}).asPath.length (b.bgp.getD {}).asPath.length = c4 at *
  generalize cmpHigher (a.bgp.getD {}).originType.preference (b.bgp.getD {}).originType.preference = c5 at *
  generalize cmpHigher (typeCost a.protocol) (typeCost b.protocol) = c6 at *
  generalize cmpLower a.metric b.metric = c7 at *
  by_cases h1 : c1 = 0
  case neg =>
    have hne : (c1 != 0) = true := by simpa using h1
    simp [hne]; rfl
  simp only [h1, bne_self_eq_false] at h ⊢
  by_cases h2 : c2 = 0
  case neg =>
    have hne : (c2 != 0) = true := by simpa using h2
    simp [hne]; rfl
  simp only [h2, bne_self_eq_false] at h ⊢
  by_cases h3 : c3 = 0
  case neg =>
    have hne : (c3 != 0) = true := by simpa using h3
    simp [hne]; rfl
  simp only [h3, bne_self_eq_false] at h ⊢
  by_cases h4 : c4 = 0
  case neg =>
    have hne : (c4 != 0) = true := by simpa using h4
    simp [hne]; rfl
  simp only [h4, bne_self_eq_false] at h ⊢
  by_cases h5 : c5 = 0
  case neg =>
    have hne : (c5 != 0) = true := by simpa using h5
    simp [hne]; rfl
  simp only [h5, bne_self_eq_false] at h ⊢
  by_cases h6 : c6 = 0
  case neg =>
    have hne : (c6 != 0) = true := by simpa using h6
    simp [hne]; rfl
  simp only [h6, bne_self_eq_false] at h ⊢
  by_cases h7 : c7 = 0
  case neg =>
    have hne : (c7 != 0) = true := by simpa using h7
    simp [hne]; rfl
  simp only [h7, bne_self_eq_false] at h ⊢
  simp at h

/-- Route `s` beats route `c` both ways, whatever the IGP costs and arrival order, when it does
on the criteria `prefCmp` compares and neither is a locally originated route. -/
theorem beats_of_prefCmp (st : RibSettings) {s c : Route}
    (hs : (s.bgp.getD {}).isTrackableLocal = false) (hc : (c.bgp.getD {}).isTrackableLocal = false)
    (h1 : prefCmp c s < 0) (h2 : prefCmp s c > 0) (igp arr : Route → Nat) :
    comparePreference st igp arr c s < 0 ∧ comparePreference st igp arr s c > 0 := by
  refine ⟨?_, ?_⟩
  · rw [comparePreference_eq_prefCmp st igp arr c s (by simp [hs, hc]) (by omega)]; exact h1
  · rw [comparePreference_eq_prefCmp st igp arr s c (by simp [hs, hc]) (by omega)]; exact h2

end LeanBatfish.Bgp
