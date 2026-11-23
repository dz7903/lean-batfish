import LeanBatfishLib.Lemmas.Forwarding.Usable

/-!
# Active routes and next-hop resolution

The main RIB a router holds is an array (`RouterState.main`); BGP reads it as a `Rib`
(`Rib.ofRoutes`) to decide which of its routes are active (`Rib.isActive`, needed to advertise
a route) and whether a next hop resolves (`Bgp.resolvable`, needed to use a learned route).
For an array that `mainRib` built:
- every route of it is active (`isActive_mainRib`);
- an address resolves as soon as it has a forwarding route for a prefix that contains it
  (`resolvable_mainRib`).
-/

namespace LeanBatfish.Model

open Reasoning

/-! ## The RIB of an array -/

theorem offer_getD {rib : Rib} {r : Route} (p : Prefix) (y : Route)
    (hy : y ∈ rib.offered.getD p #[]) : y ∈ (rib.offer r).offered.getD p #[] := by
  unfold Rib.offer
  split
  · exact hy
  · dsimp only
    split
    · exact hy
    · simp only [Std.HashMap.getD_insert]
      split
      · rename_i hp
        have hp : r.network = p := by simpa using hp
        subst hp
        exact Array.mem_push_of_mem _ hy
      · exact hy

theorem offer_self {rib : Rib} {r : Route} (hr : r.nonRouting = false) :
    r ∈ (rib.offer r).offered.getD r.network #[] := by
  unfold Rib.offer
  simp only [hr, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h; exact Array.contains_iff_mem.mp h
  · simp

theorem ofRoutes_mem {routes : Array Route} {r : Route} (hr : r ∈ routes)
    (hnr : r.nonRouting = false) : r ∈ (Rib.ofRoutes routes).offered.getD r.network #[] := by
  unfold Rib.ofRoutes
  rw [← Array.foldl_toList]
  have hr := Array.mem_toList_iff.mpr hr
  suffices ∀ (l : List Route) (rib : Rib), (r ∈ l ∨ r ∈ rib.offered.getD r.network #[]) →
      r ∈ (l.foldl Rib.offer rib).offered.getD r.network #[] from this _ _ (Or.inl hr)
  intro l
  induction l with
  | nil => intro rib h; simpa using h
  | cons x xs ih =>
    intro rib h
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | h
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr (offer_self hnr)
      · exact Or.inl h
    · exact Or.inr (offer_getD _ _ h)

/-- What the RIB of an array offers for a prefix comes from the array. -/
theorem ofRoutes_sub {routes : Array Route} {p : Prefix} {y : Route}
    (hy : y ∈ (Rib.ofRoutes routes).offered.getD p #[]) : y ∈ routes ∧ y.network = p := by
  unfold Rib.ofRoutes at hy
  rw [← Array.foldl_toList] at hy
  suffices ∀ (l : List Route) (rib : Rib), (∀ y p, y ∈ rib.offered.getD p #[] → y ∈ routes ∧ y.network = p) →
      (∀ x ∈ l, x ∈ routes) →
      ∀ y p, y ∈ (l.foldl Rib.offer rib).offered.getD p #[] → y ∈ routes ∧ y.network = p from
    this _ {} (fun y p h => by simp at h) (fun x hx => Array.mem_toList_iff.mp hx) y p hy
  intro l
  induction l with
  | nil => intro rib h _; simpa using h
  | cons x xs ih =>
    intro rib h hl
    simp only [List.foldl_cons]
    refine ih _ ?_ (fun z hz => hl z (List.mem_cons_of_mem _ hz))
    intro y p hy
    unfold Rib.offer at hy
    split at hy
    · exact h y p hy
    · dsimp only at hy
      split at hy
      · exact h y p hy
      · simp only [Std.HashMap.getD_insert] at hy
        split at hy
        · rename_i hp
          have hp : x.network = p := by simpa using hp
          rcases Array.mem_push.mp hy with hy | rfl
          · exact h y _ (hp ▸ hy)
          · exact ⟨hl _ List.mem_cons_self, hp⟩
        · exact h y p hy

/-! ## Main RIBs -/

theorem bestBy_sameKey {key : Route → Nat × Nat} {rs : Array Route} {x y : Route}
    (hx : x ∈ LeanBatfish.bestBy key rs) (hy : y ∈ LeanBatfish.bestBy key rs)
    (hn : x.network = y.network) : key x = key y := by
  unfold LeanBatfish.bestBy at hx hy
  have hx := Array.mem_filter.mp (mem_dedup hx)
  have hy := Array.mem_filter.mp (mem_dedup hy)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hx hy
  have h1 := hx.2 y hy.1
  have h2 := hy.2 x hx.1
  simp only [hn, not_true_eq_false, false_or] at h1 h2
  generalize key x = kx at h1 h2 ⊢
  generalize key y = ky at h1 h2 ⊢
  obtain ⟨a1, b1⟩ := kx
  obtain ⟨a2, b2⟩ := ky
  simp only [Rib.morePreferred, Bool.or_eq_false_iff, decide_eq_false_iff_not,
    Bool.and_eq_false_imp, beq_iff_eq] at h1 h2
  simp only [Prod.mk.injEq]
  omega

theorem fold_mainPreference (l : List Route) (k : Nat × Nat)
    (h : ∀ y ∈ l, Rib.mainPreference y = k) :
    l.foldl (fun k' r => if Rib.morePreferred (Rib.mainPreference r) k' then Rib.mainPreference r
      else k') k = k := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.foldl_cons, h a List.mem_cons_self, Rib.morePreferred]
    simp only [Nat.lt_irrefl, decide_false, beq_self_eq_true, Bool.and_false, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem best_of_sameKey {rs : Array Route} {r : Route} (hr : r ∈ rs)
    (h : ∀ y ∈ rs, Rib.mainPreference y = Rib.mainPreference r) : r ∈ Rib.best rs := by
  unfold Rib.best
  split
  · rename_i h0
    have := Array.getElem?_eq_none_iff.mp h0
    have := Array.size_pos_of_mem hr; omega
  · rename_i first hfirst
    have hfk : Rib.mainPreference first = Rib.mainPreference r :=
      h first (Array.mem_of_getElem? hfirst)
    rw [← Array.foldl_toList, hfk, fold_mainPreference _ _ fun y hy => h y (Array.mem_toList_iff.mp hy)]
    exact Array.mem_filter.mpr ⟨hr, by simp⟩

/-! ## Longest-prefix match -/

open Std.Do in
section
set_option mvcgen.warning false
set_option linter.deprecated.syntax false

theorem filterAuxM_id {α : Type} (q : α → Bool) (l acc : List α) :
    List.filterAuxM (m := Id) (fun a => pure (q a)) l acc = pure ((l.filter q).reverse ++ acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filterAuxM, bind_pure_comp]
    cases h : q a <;> simp [ih, h, List.filter_cons, cond]

open Std.Do in
theorem filterM_id {α : Type} (xs : Array α) (q : α → Bool) :
    xs.filterM (m := Id) (fun a => pure (q a)) = pure (xs.filter q) := by
  have h := Array.toList_filterM (m := Id) (xs := xs) (p := fun a => pure (q a))
  simp only [List.filterM, filterAuxM_id, List.append_nil, List.reverse_reverse, bind_pure_comp,
    map_pure] at h
  have := congrArg Id.run h
  have h2 : (xs.filterM (m := Id) (fun a => pure (q a))).run = xs.filter q :=
    Array.toList_inj.mp (by simpa using this)
  exact h2

open Std.Do in
theorem filterM_spec_id {α : Type} (xs : Array α) (f : α → Id Bool) :
    ⦃⌜True⌝⦄ xs.filterM f ⦃⇓ ys => ⌜∀ x ∈ xs, (f x).run = true → x ∈ ys⌝⦄ := by
  have : f = fun a => pure (f a).run := rfl
  rw [this, filterM_id xs fun a => (f a).run]
  mvcgen
  intro x hx hf
  exact Array.mem_filter.mpr ⟨hx, hf⟩

open Std.Do in
theorem lpm_nonempty {rib : Rib} {ip : Ip} {len : Nat} (hl : len < 33) {r : Route}
    (hr : r ∈ rib.routesAt (Prefix.make ip ⟨len, hl⟩)) (hf : r.nonForwarding = false) :
    (Bgp.lpm rib ip).isEmpty = false := by
  unfold Bgp.lpm Rib.longestPrefixMatch
  generalize hres : Id.run _ = res
  apply Id.of_wp_run_eq hres
  mvcgen [filterM_spec_id]
  invariants
  · Invariant.withEarlyReturnNewDo
      (onContinue := fun cur _ => ⌜∀ i ∈ cur.prefix, ∀ h : 32 - i < 33,
        ∀ y ∈ rib.routesAt (Prefix.make ip ⟨32 - i, h⟩), y.nonForwarding = true⌝)
      (onReturn := fun r _ => ⌜r.isEmpty = false⌝) (onExcept := ExceptConds.false)
  next =>
    rename_i hne _
    exact Or.inr ⟨_, rfl, trivial, by simpa using hne⟩
  next =>
    have hinv := ‹(_ ∧ _) ∨ _›
    have hne : ¬(!_ : Bool) = true := ‹¬(!_ : Bool) = true›
    have hsub := ‹∀ x, x ∈ _ → _ → x ∈ _›
    refine Or.inl ⟨trivial, fun i hi h y hy => ?_⟩
    rcases List.mem_append.mp hi with hi | hi
    · rcases hinv with ⟨_, hinv⟩ | ⟨_, _, hnil, _⟩
      · exact hinv i hi h y hy
      · cases hnil
    · simp only [List.mem_singleton] at hi
      subst hi
      cases hy' : y.nonForwarding
      · have := hsub y hy (by simp [hy'])
        simp at hne
        rw [hne] at this; simp at this
      · rfl
  next =>
    have hinv := ‹(_ ∧ _) ∨ _›
    have hn := ‹¬ (_ < 33)›
    refine Or.inl ⟨trivial, fun i hi h y hy => ?_⟩
    rcases List.mem_append.mp hi with hi | hi
    · rcases hinv with ⟨_, hinv⟩ | ⟨_, _, hnil, _⟩
      · exact hinv i hi h y hy
      · cases hnil
    · simp only [List.mem_singleton] at hi
      subst hi; exact absurd h hn
  next =>
    exact Or.inl ⟨trivial, by simp⟩
  next =>
    have hinv := ‹(_ ∧ _) ∨ _›
    rcases hinv with ⟨h1, _⟩ | ⟨_, h1, _, h2⟩
    · simp_all
    · simp_all
  next =>
    have hinv := ‹(_ ∧ _) ∨ _›
    exfalso
    rcases hinv with ⟨_, hinv⟩ | ⟨_, _, h, _⟩
    · have hall : ∀ i, i < 33 → i ∈ [:33].toList := by decide
      have hi : 32 - len ∈ [:33].toList := hall _ (by omega)
      have hlen : 32 - (32 - len) = len := by omega
      have := hinv (32 - len) hi (by omega) r (by
        have : Prefix.make ip ⟨32 - (32 - len), by omega⟩ = Prefix.make ip ⟨len, hl⟩ := by
          congr 1; exact Fin.ext hlen
        rw [this]; exact hr)
      rw [hf] at this; cases this
    · simp_all

open Std.Do in
theorem filterM_spec_id' {α : Type} (xs : Array α) (f : α → Id Bool) :
    ⦃⌜True⌝⦄ xs.filterM f ⦃⇓ ys => ⌜(∀ x ∈ xs, (f x).run = true → x ∈ ys) ∧
      ∀ y ∈ ys, y ∈ xs ∧ (f y).run = true⌝⦄ := by
  have : f = fun a => pure (f a).run := rfl
  rw [this, filterM_id xs fun a => (f a).run]
  mvcgen
  exact ⟨fun x hx hf => Array.mem_filter.mpr ⟨hx, hf⟩, fun y hy => Array.mem_filter.mp hy⟩

theorem range33_pref {pref suff : List Nat} {cur : Nat}
    (h : [:33].toList = pref ++ cur :: suff) : ∀ i, i < cur → i ∈ pref := by
  have hr : [:33].toList = List.range 33 := by decide
  rw [hr] at h
  have hc : (List.range 33)[pref.length]? = some cur := by rw [h]; simp
  rw [List.getElem?_range (by
    have := congrArg List.length h; simp at this; omega)] at hc
  cases hc
  intro i hi
  have : (List.range 33)[i]? = some i := by
    rw [List.getElem?_range (by have := congrArg List.length h; simp at this; omega)]
  rw [h, List.getElem?_append_left hi] at this
  exact List.mem_of_getElem? this

open Std.Do in
/-- The routes of a longest-prefix match are forwarding routes for a prefix that contains the
address, and no longer prefix that contains it has a forwarding route. -/
theorem lpm_sub {rib : Rib} {ip : Ip} {y : Route} (hy : y ∈ Bgp.lpm rib ip) :
    ∃ len, ∃ h : len < 33, y ∈ rib.routesAt (Prefix.make ip ⟨len, h⟩) ∧ y.nonForwarding = false ∧
      ∀ len', ∀ h' : len' < 33, len < len' →
        ∀ z ∈ rib.routesAt (Prefix.make ip ⟨len', h'⟩), z.nonForwarding = true := by
  revert y
  unfold Bgp.lpm Rib.longestPrefixMatch
  generalize hres : Id.run _ = res
  apply Id.of_wp_run_eq hres
  mvcgen [filterM_spec_id']
  invariants
  · Invariant.withEarlyReturnNewDo
      (onContinue := fun cur _ => ⌜∀ i ∈ cur.prefix, ∀ h : 32 - i < 33,
        ∀ z ∈ rib.routesAt (Prefix.make ip ⟨32 - i, h⟩), z.nonForwarding = true⌝)
      (onReturn := fun r _ => ⌜∀ y ∈ r, ∃ len, ∃ h : len < 33,
        y ∈ rib.routesAt (Prefix.make ip ⟨len, h⟩) ∧ y.nonForwarding = false ∧
        ∀ len', ∀ h' : len' < 33, len < len' →
          ∀ z ∈ rib.routesAt (Prefix.make ip ⟨len', h'⟩), z.nonForwarding = true⌝)
      (onExcept := ExceptConds.false)
  next =>
    rename_i pref cur suff hsplit b len hl routes hinv r hne hfr
    refine Or.inr ⟨_, rfl, trivial, fun y hy => ⟨32 - cur, hl, (hfr.2 y hy).1, ?_, ?_⟩⟩
    · have := (hfr.2 y hy).2
      cases hn : y.nonForwarding <;> simp_all
    · intro len' h' hlt z hz
      rcases hinv with ⟨_, hinv⟩ | ⟨_, _, hnil, _⟩
      · have hi := range33_pref hsplit (32 - len') (by omega)
        have := hinv (32 - len') hi (by omega) z (by
          have e : Prefix.make ip ⟨32 - (32 - len'), by omega⟩ = Prefix.make ip ⟨len', h'⟩ := by
            congr 1; exact Fin.ext (by simp; omega)
          rw [e]; exact hz)
        exact this
      · cases hnil
  next =>
    rename_i pref cur suff hsplit b len hl routes hinv r hne hfr
    refine Or.inl ⟨trivial, fun i hi h z hz => ?_⟩
    rcases List.mem_append.mp hi with hi | hi
    · rcases hinv with ⟨_, hinv⟩ | ⟨_, _, hnil, _⟩
      · exact hinv i hi h z hz
      · cases hnil
    · simp only [List.mem_singleton] at hi
      subst hi
      cases hz' : z.nonForwarding
      · have := hfr.1 z hz (by simp [hz'])
        simp at hne
        rw [hne] at this; simp at this
      · rfl
  next =>
    rename_i hn _
    exact absurd (by omega) hn
  next =>
    exact Or.inl ⟨trivial, by simp⟩
  next =>
    rename_i a ha hinv
    rcases hinv with ⟨h1, _⟩ | ⟨b, h1, _, h2⟩
    · rw [ha] at h1; cases h1
    · rw [ha] at h1; cases h1; exact fun hy => h2 _ hy
  next =>
    intro y hy; simp at hy

/--  for longest-prefix match in any lawful monad, when every route is allowed. -/
theorem filterAuxM_pure {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (q : α → Bool)
    (l acc : List α) :
    List.filterAuxM (m := m) (fun a => pure (q a)) l acc = pure ((l.filter q).reverse ++ acc) := by
  induction l generalizing acc with
  | nil => simp [List.filterAuxM]
  | cons a as ih =>
    simp only [List.filterAuxM, pure_bind]
    cases h : q a <;> simp [ih, h, cond]

theorem filterM_pure {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} (xs : Array α)
    (q : α → Bool) : xs.filterM (m := m) (fun a => pure (q a)) = pure (xs.filter q) := by
  rcases xs with ⟨l⟩
  rw [List.filterM_toArray]
  simp [List.filterM, filterAuxM_pure]

theorem forIn_list_pure {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type} (xs : List α)
    (init : β) (f : α → β → ForInStep β) :
    forIn (m := m) xs init (fun a b => pure (f a b)) =
      pure (Id.run (forIn (m := Id) xs init (fun a b => pure (f a b)))) := by
  induction xs generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.forIn_cons, pure_bind]
    cases f a init with
    | done b => simp
    | yield b => simp [ih]

/-- One step of the longest-prefix match, as a pure function. -/
def lpmStep (rib : Rib) (ip : Ip) (i : Nat) (_ : Option (Array Route) × Unit) :
    ForInStep (Option (Array Route) × Unit) :=
  if h : 32 - i < 33 then
    let usable := (rib.routesAt (Prefix.make ip ⟨32 - i, h⟩)).filter (!·.nonForwarding)
    if (!usable.isEmpty) = true then .done (some usable, ()) else .yield (none, ())
  else .yield (none, ())

theorem lpm_body {m : Type → Type} [Monad m] [LawfulMonad m] (rib : Rib) (ip : Ip) :
    rib.longestPrefixMatch (m := m) ip (fun _ => pure true) =
      (do
        let s ← forIn (List.range' 0 33) ((none : Option (Array Route)), ())
          (fun i s => (pure (lpmStep rib ip i s) : m _))
        match s.1 with
        | some r => pure r
        | none => pure #[]) := by
  unfold Rib.longestPrefixMatch
  have hb : ∀ r : Route, (if r.nonForwarding = true then (pure false : m Bool) else pure true) =
      pure (!r.nonForwarding) := by intro r; cases r.nonForwarding <;> rfl
  simp only [hb, filterM_pure, pure_bind, Std.Legacy.Range.forIn_eq_forIn_range']
  congr 1
  · apply congrArg
    funext i s
    unfold lpmStep
    split
    · split <;> simp_all
    · rfl
  · funext s
    split <;> simp_all

/-- A longest-prefix match that allows every route gives the same routes in any lawful monad. -/
theorem lpm_pure {m : Type → Type} [Monad m] [LawfulMonad m] (rib : Rib) (ip : Ip) :
    rib.longestPrefixMatch (m := m) ip (fun _ => pure true) = pure (Bgp.lpm rib ip) := by
  unfold Bgp.lpm
  rw [lpm_body (m := m), lpm_body (m := Id), forIn_list_pure]
  simp only [pure_bind]
  split <;> simp_all

end

/-! ## Main RIBs, read as RIBs -/

theorem mem_ofMainRib {rs : Array Route} {r : Route} (hr : r ∈ mainRib rs) :
    r ∈ Rib.best ((Rib.ofRoutes (mainRib rs)).offered.getD r.network #[]) := by
  have hnr : r.nonRouting = false := by
    have := (Array.mem_filter.mp (mem_dedup hr)).1
    simpa using (Array.mem_filter.mp this).2
  refine best_of_sameKey (ofRoutes_mem hr hnr) fun y hy => ?_
  obtain ⟨hym, hyn⟩ := ofRoutes_sub hy
  exact bestBy_sameKey hym hr hyn

/-- Every route of a main RIB is active. -/
theorem isActive_mainRib {rs : Array Route} {r : Route} (hr : r ∈ mainRib rs) :
    (Rib.ofRoutes (mainRib rs)).isActive r = true := by
  unfold Rib.isActive Rib.routesAt
  exact Array.contains_iff_mem.mpr (mem_ofMainRib hr)

/-- An address resolves in a main RIB that has a forwarding route for a prefix containing it. -/
theorem resolvable_mainRib {rs : Array Route} {r : Route} (hr : r ∈ mainRib rs)
    (hf : r.nonForwarding = false) {ip : Ip} {len : Nat} (hl : len < 33)
    (hnet : r.network = Prefix.make ip ⟨len, hl⟩) :
    Bgp.resolvable (Rib.ofRoutes (mainRib rs)) ip = true := by
  unfold Bgp.resolvable
  have := lpm_nonempty hl (rib := Rib.ofRoutes (mainRib rs)) (r := r)
    (by unfold Rib.routesAt; rw [← hnet]; exact mem_ofMainRib hr) hf
  simp [this]

end LeanBatfish.Model
