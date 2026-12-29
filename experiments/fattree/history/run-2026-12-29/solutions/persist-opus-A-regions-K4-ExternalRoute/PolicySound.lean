import experiments.fattree.runs.trial.PolicyAbs
import experiments.fattree.runs.trial.QSort
namespace Company.Trial
open LeanBatfish LeanBatfish.Policy Std.Do
set_option linter.deprecated.syntax false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem G_oj_left {a b : Option Bool} {s : State} (h : G a s) : G (oj a b) s := by
  obtain ⟨g, rfl, hg⟩ := h
  cases b with
  | none => exact ⟨g, rfl, hg⟩
  | some h' => exact ⟨g && h', rfl, fun e => hg (by simp at e; exact e.1)⟩

theorem G_oj_right {a b : Option Bool} {s : State} (h : G b s) : G (oj a b) s := by
  obtain ⟨g, rfl, hg⟩ := h
  cases a with
  | none => exact ⟨g, rfl, hg⟩
  | some h' => exact ⟨h' && g, rfl, fun e => hg (by simp at e; exact e.2)⟩

/-- `a` is at least as weak as `b`: whatever `G a` allows, `G b` allows. -/
def Le (a b : Option Bool) : Prop := ∀ s, G a s → G b s

theorem Le.refl (a : Option Bool) : Le a a := fun _ h => h
theorem Le.trans {a b c : Option Bool} (h1 : Le a b) (h2 : Le b c) : Le a c := fun s h => h2 s (h1 s h)
theorem le_oj_left (a b : Option Bool) : Le a (oj a b) := fun _ h => G_oj_left h

structure SLe (a b : SOut) : Prop where
  exT : Le a.exT b.exT
  exF : Le a.exF b.exF
  rtT : Le a.rtT b.rtT
  rtF : Le a.rtF b.rtF

theorem SLe.refl (a : SOut) : SLe a a := ⟨Le.refl _, Le.refl _, Le.refl _, Le.refl _⟩
theorem SLe.trans {a b c : SOut} (h1 : SLe a b) (h2 : SLe b c) : SLe a c :=
  ⟨h1.exT.trans h2.exT, h1.exF.trans h2.exF, h1.rtT.trans h2.rtT, h1.rtF.trans h2.rtF⟩

theorem seqOut_le {f : Statement → Bool → Option SOut} :
    ∀ (l : List Statement) (acc o : SOut), seqOut f l acc = some o → SLe acc o
  | [], acc, o, h => by simp [seqOut] at h; subst h; exact SLe.refl _
  | st :: rest, acc, o, h => by
    simp only [seqOut] at h
    split at h
    · simp at h; subst h; exact SLe.refl _
    · split at h
      · rename_i o' _
        refine SLe.trans ⟨le_oj_left _ _, le_oj_left _ _, le_oj_left _ _, le_oj_left _ _⟩
          (seqOut_le rest _ o h)
      · cases h

theorem seqOut_append {f : Statement → Bool → Option SOut} :
    ∀ (l₁ l₂ : List Statement) (acc o : SOut), seqOut f (l₁ ++ l₂) acc = some o →
      ∃ m, seqOut f l₁ acc = some m ∧ seqOut f l₂ m = some o
  | [], l₂, acc, o, h => ⟨acc, rfl, h⟩
  | st :: rest, l₂, acc, o, h => by
    simp only [List.cons_append, seqOut] at h ⊢
    split at h
    · rename_i hct; simp at h; subst h
      refine ⟨acc, by simp [hct], ?_⟩
      cases l₂ with
      | nil => rfl
      | cons _ _ => simp [seqOut, hct]
    · rename_i g hct
      split at h
      · rename_i o' ho'
        obtain ⟨m, h1, h2⟩ := seqOut_append rest l₂ _ o h
        exact ⟨m, by simp [hct, ho', h1], h2⟩
      · cases h

theorem satS_mono {a b : SOut} (h : SLe a b) {r : Result} {s : State} (hr : r.exit = true ∨ r.ret = true)
    (hs : SatS a r s) : SatS b r s := by
  unfold SatS at *
  rcases hr with hr | hr
  · simp only [hr, ite_true] at *; split <;> simp_all [h.exT s, h.exF s]
    all_goals first | exact h.exT s hs | exact h.exF s hs
  · cases he : r.exit
    · simp only [he, hr, Bool.false_eq_true, ite_false, ite_true] at *
      split
      · rename_i hv; simp only [hv, ite_true] at hs; exact h.rtT s hs
      · rename_i hv; simp only [hv] at hs; exact h.rtF s hs
    · simp only [he, ite_true] at *
      split
      · rename_i hv; simp only [hv, ite_true] at hs; exact h.exT s hs
      · rename_i hv; simp only [hv] at hs; exact h.exF s hs

abbrev Pre (c : Configuration) (F : Facts) (eo : Bool) (L : List Community) (A : AsPath × NextHop × Bool) (e : Bool) :
    Assertion (.arg Context (.arg State (.except String .pure))) :=
  fun ctx s => ⌜Base c F eo L A ctx s ∧ G (some e) s⌝

theorem G_some {e : Bool} {s : State} : G (some e) s ↔ (e = true → s.output.communities.contains extTag = true) := by
  simp [G]

theorem static_sound (c : Configuration) (F : Facts) (eo : Bool) (L : List Community) (A : AsPath × NextHop × Bool) (t : StaticStatementType)
    (e : Bool) (o : SOut) (h : aStatic e t = some o) :
    ⦃Pre c F eo L A e⦄ staticStatement t ⦃⇓? r ctx s => ⌜Base c F eo L A ctx s ∧ SatS o r s⌝⦄ := by
  cases t <;> simp [aStatic] at h <;> subst h <;> mvcgen [staticStatement] <;>
    simp_all [SatS, G, Base]

theorem forIn_list_spec {β : Type} (f : Statement → (Option β × Unit) → PolicyM (ForInStep (Option β × Unit)))
    (P : List Statement → Assertion (.arg Context (.arg State (.except String .pure))))
    (Q : (Option β × Unit) → Assertion (.arg Context (.arg State (.except String .pure))))
    (hnil : ∀ ctx s, (P [] ctx s).down → (Q (none, ()) ctx s).down)
    (hstep : ∀ st rest b, ⦃P (st :: rest)⦄ f st b ⦃⇓? r => match r with
        | .done b' => Q b'
        | .yield b' => spred(P rest ∧ ⌜b' = (none, ())⌝)⦄) :
    ∀ xs : List Statement, ⦃P xs⦄ forIn xs ((none : Option β), ()) f ⦃⇓? b => Q b⦄ := by
  intro xs
  induction xs with
  | nil =>
    simp only [List.forIn_nil]
    mvcgen
    rename_i ctx s h
    exact hnil ctx s h
  | cons st rest ih =>
    rw [List.forIn_cons]
    refine Triple.bind _ _ (hstep st rest _) ?_
    intro r
    cases r with
    | done b => exact Triple.pure _ (by intro ctx s h; exact h)
    | yield b =>
      intro ctx s h
      obtain ⟨h1, h2⟩ := h
      simp at h2
      subst h2
      exact ih ctx s h1

theorem seqOut_cons_inv {f : Statement → Bool → Option SOut} {st : Statement} {rest : List Statement}
    {m o : SOut} (h : seqOut f (st :: rest) m = some o) (hg : ∃ g, m.ct = some g) :
    ∃ g o1, m.ct = some g ∧ f st g = some o1 ∧ seqOut f rest (seqStep m o1) = some o := by
  obtain ⟨g, hg⟩ := hg
  simp only [seqOut, hg] at h
  split at h
  · rename_i o1 h1; exact ⟨g, o1, hg, h1, h⟩
  · cases h

theorem le_seqStep (m o1 : SOut) : SLe o1 (seqStep m o1) :=
  ⟨fun _ h => G_oj_right h, fun _ h => G_oj_right h, fun _ h => G_oj_right h, fun _ h => G_oj_right h⟩

theorem pre_ex {α : Type} {B : Context → State → Prop} {X : SOut → Prop} {P : SOut → State → Prop} {prog : PolicyM α}
    {Q : PostCond α (.arg Context (.arg State (.except String .pure)))}
    (h : ∀ m, X m → ⦃fun ctx s => ⌜B ctx s ∧ P m s⌝⦄ prog ⦃Q⦄) :
    ⦃fun ctx s => ⌜B ctx s ∧ ∃ m, X m ∧ P m s⌝⦄ prog ⦃Q⦄ := by
  intro ctx s hpre
  obtain ⟨hb, m, hm, hp⟩ := hpre
  exact h m hm ctx s ⟨hb, hp⟩

/-- The loop of `execAll` and `callPolicy`. -/
theorem loop_sound {β : Type} (c : Configuration) (F : Facts) (eo : Bool) (L : List Community) (A : AsPath × NextHop × Bool) (fuel : Nat)
    (hExec : ∀ st e o, aExec c F eo L fuel st e = some o →
      ⦃Pre c F eo L A e⦄ exec fuel st ⦃⇓? r ctx s => ⌜Base c F eo L A ctx s ∧ SatS o r s⌝⦄)
    (body : Result → PolicyM (ForInStep (Option β × Unit))) (g : Result → β) (o : SOut)
    (Qd : β → State → Prop) (hd : ∀ r s, SatS o r s → (r.exit = true ∨ r.ret = true) → Qd (g r) s)
    (hbody : ∀ r, ((r.exit = true ∨ r.ret = true) → body r = pure (.done (some (g r), ()))) ∧
      (r.exit = false → r.ret = false → body r = pure (.yield (none, ())))) :
    ∀ xs : List Statement,
    ⦃fun ctx s => ⌜Base c F eo L A ctx s ∧ ∃ m, seqOut (aExec c F eo L fuel) xs m = some o ∧ G m.ct s⌝⦄
      forIn xs ((none : Option β), ()) (fun st _ => do
        let r ← exec fuel st
        body r)
    ⦃⇓? b ctx s => ⌜Base c F eo L A ctx s ∧ match b.1 with
      | some x => Qd x s
      | none => G o.ct s⌝⦄ := by
  apply forIn_list_spec
  · intro ctx s h
    obtain ⟨hb, m, hm, hg⟩ := h
    simp [seqOut] at hm; subst hm
    exact ⟨hb, hg⟩
  · intro st rest b
    apply pre_ex
    intro m hm
    cases hct : m.ct with
    | none => intro ctx s h; exact absurd h.2 (by simp [G, hct])
    | some g0 =>
    obtain ⟨g0', o1, hct', h1, h2⟩ := seqOut_cons_inv hm ⟨g0, hct⟩
    rw [hct] at hct'; cases hct'
    have H := hExec st g0 o1 h1
    refine Triple.bind _ _ H (fun r => ?_)
    by_cases hx : r.exit = true ∨ r.ret = true
    · rw [(hbody r).1 hx]
      refine Triple.pure _ ?_
      intro ctx s h
      exact ⟨h.1, hd r _ (satS_mono ((le_seqStep m o1).trans (seqOut_le _ _ _ h2)) hx h.2) hx⟩
    · have hx' : r.exit = false ∧ r.ret = false := by
        cases h1 : r.exit <;> cases h2 : r.ret <;> simp_all
      rw [(hbody r).2 hx'.1 hx'.2]
      refine Triple.pure _ ?_
      intro ctx s h
      have hs := h.2
      unfold SatS at hs; simp [hx'] at hs
      simp only [SPred.and, SPred.pure]
      exact ⟨⟨h.1, seqStep m o1, h2, hs⟩, trivial⟩


theorem base_of {c : Configuration} {F : Facts} {eo : Bool} {L : List Community} {A : AsPath × NextHop × Bool} {ctx : Context} {s s' : State}
    (h : Base c F eo L A ctx s) (ho : s'.output = s.output) (h1 : s'.readFromIntermediate = s.readFromIntermediate)
    (h2 : s'.writeToIntermediate = s.writeToIntermediate) (h3 : s'.defaultAction = s.defaultAction)
    (h4 : s'.localDefaultAction = s.localDefaultAction) (h5 : s'.suppressed = s.suppressed) :
    Base c F eo L A ctx s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  exact ⟨a1, a2, a3, h1 ▸ a4, h2 ▸ a5, h3 ▸ a6, h4 ▸ a7, h5 ▸ a8, a9, ho ▸ a10, ho ▸ a11, ho ▸ a12, a13⟩

theorem G_of {x : Option Bool} {s s' : State} (h : G x s) (ho : s'.output = s.output) : G x s' := by
  obtain ⟨g, h1, h2⟩ := h; exact ⟨g, h1, ho ▸ h2⟩

theorem base_mod {c : Configuration} {F : Facts} {eo : Bool} {L : List Community} {A : AsPath × NextHop × Bool} {ctx : Context} {s : State}
    (h : Base c F eo L A ctx s) (f : BgpAttrs → BgpAttrs) (hf : ∀ b, (f b).communities = b.communities ∧ (f b).asPath = b.asPath)
    (i : Option Route) :
    Base c F eo L A ctx { s with output := s.output.modifyBgp f, intermediate := i } ∧
      (s.output.modifyBgp f).communities = s.output.communities := by
  have hc : (s.output.modifyBgp f).communities = s.output.communities := by
    unfold Route.modifyBgp Route.communities; cases s.output.bgp <;> simp [(hf _).1]
  have hp : (s.output.modifyBgp f).asPath = s.output.asPath := by
    unfold Route.modifyBgp Route.asPath; cases s.output.bgp <;> simp [(hf _).2]
  have hb : (s.output.modifyBgp f).bgp.isSome = s.output.bgp.isSome := by
    unfold Route.modifyBgp; cases s.output.bgp <;> simp
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ⟨fun x hx => hc ▸ a10.1 x hx, fun x hx => by rw [hc] at hx; exact a10.2 x hx⟩, by rw [hp]; exact a11, hb ▸ a12, a13⟩, hc⟩

theorem comm_modify (f : BgpAttrs → BgpAttrs) (hf : ∀ b, (f b).communities = b.communities) (r : Route) :
    (r.modifyBgp f).communities = r.communities := by
  unfold Route.modifyBgp Route.communities; cases r.bgp <;> simp [hf]

theorem path_modify (f : BgpAttrs → BgpAttrs) (hf : ∀ b, (f b).asPath = b.asPath) (r : Route) :
    (r.modifyBgp f).asPath = r.asPath := by
  unfold Route.modifyBgp Route.asPath; cases r.bgp <;> simp [hf]

theorem isSome_modify (f : BgpAttrs → BgpAttrs) (r : Route) :
    (r.modifyBgp f).bgp.isSome = r.bgp.isSome := by
  unfold Route.modifyBgp; cases r.bgp <;> simp

theorem base_of2 {c : Configuration} {F : Facts} {eo : Bool} {L : List Community} {A : AsPath × NextHop × Bool} {ctx : Context} {s s' : State}
    (h : Base c F eo L A ctx s) (hc : s'.output.communities = s.output.communities)
    (hp : s'.output.asPath = s.output.asPath) (hn : s'.output.nextHop = s.output.nextHop)
    (hg : s'.output.generated = s.output.generated)
    (hb : s'.output.bgp.isSome = s.output.bgp.isSome)
    (h1 : s'.readFromIntermediate = s.readFromIntermediate)
    (h2 : s'.writeToIntermediate = s.writeToIntermediate) (h3 : s'.defaultAction = s.defaultAction)
    (h4 : s'.localDefaultAction = s.localDefaultAction) (h5 : s'.suppressed = s.suppressed) :
    Base c F eo L A ctx s' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h
  exact ⟨a1, a2, a3, h1 ▸ a4, h2 ▸ a5, h3 ▸ a6, h4 ▸ a7, h5 ▸ a8, a9, ⟨fun x hx => hc ▸ a10.1 x hx, fun x hx => by rw [hc] at hx; exact a10.2 x hx⟩, by rw [hp, hn, hg]; exact a11, hb ▸ a12, a13⟩

theorem G_of2 {x : Option Bool} {s s' : State} (h : G x s) (ho : s'.output.communities = s.output.communities) : G x s' := by
  obtain ⟨g, h1, h2⟩ := h; exact ⟨g, h1, ho ▸ h2⟩

theorem eval_union (ctx : CommunityContext) (cs : Array Community) :
    CommunitySetExpr.eval ctx policyFuel (.union #[.input, .literal cs]) =
      pure (CommunitySet.ofArray (#[] ++ ctx.input.toArray ++ (CommunitySet.ofArray cs).toArray)) := by
  show CommunitySetExpr.eval ctx 256 _ = _
  rw [CommunitySetExpr.eval.eq_def]
  simp only [Array.mapM_eq_mapM_toList, List.mapM_cons, List.mapM_nil]
  rw [CommunitySetExpr.eval.eq_def, CommunitySetExpr.eval.eq_def]
  simp [bind, Except.bind, pure, Except.pure, Functor.map, Except.map]

theorem comm_set (r : Route) (V : CommunitySet) (hb : r.bgp.isSome = true) :
    (r.modifyBgp fun b => { b with communities := V }).communities = V := by
  unfold Route.modifyBgp Route.communities; cases h : r.bgp <;> simp_all

theorem contains_V {orig : CommunitySet} {cs : Array Community} {x : Community}
    (h : orig.contains x = true ∨ cs.contains x = true) :
    (CommunitySet.ofArray (#[] ++ orig.toArray ++ (CommunitySet.ofArray cs).toArray)).contains x = true := by
  apply contains_ofArray
  rcases h with h | h
  · simp only [CommunitySet.contains, Array.contains_iff_mem] at h; simp [h]
  · have := contains_ofArray (Array.contains_iff_mem.mp h)
    simp only [CommunitySet.contains, Array.contains_iff_mem] at this; simp [this]

structure CLe (a b : EOut) : Prop where
  exT : Le a.exT b.exT
  exF : Le a.exF b.exF
  vF : Le a.vF b.vF

theorem CLe.refl (a : EOut) : CLe a a := ⟨Le.refl _, Le.refl _, Le.refl _⟩
theorem CLe.trans {a b c : EOut} (h1 : CLe a b) (h2 : CLe b c) : CLe a c :=
  ⟨h1.exT.trans h2.exT, h1.exF.trans h2.exF, h1.vF.trans h2.vF⟩

theorem conjOut_le {f : BooleanExpr → Bool → Option EOut} :
    ∀ (l : List BooleanExpr) (acc o : EOut), conjOut f l acc = some o → CLe acc o
  | [], acc, o, h => by simp [conjOut] at h; subst h; exact CLe.refl _
  | st :: rest, acc, o, h => by
    simp only [conjOut] at h
    split at h
    · simp at h; subst h; exact CLe.refl _
    · split at h
      · exact CLe.trans ⟨le_oj_left _ _, le_oj_left _ _, le_oj_left _ _⟩ (conjOut_le rest _ o h)
      · cases h

theorem conjOut_cons_inv {f : BooleanExpr → Bool → Option EOut} {st : BooleanExpr} {rest : List BooleanExpr}
    {m o : EOut} (h : conjOut f (st :: rest) m = some o) (g : Bool) (hg : m.vT = some g) :
    ∃ o1, f st g = some o1 ∧ conjOut f rest (conjStep m o1) = some o := by
  simp only [conjOut, hg] at h
  split at h
  · rename_i o1 h1; exact ⟨o1, h1, h⟩
  · cases h

theorem le_conjStep (m o1 : EOut) : CLe o1 (conjStep m o1) :=
  ⟨fun _ h => G_oj_right h, fun _ h => G_oj_right h, fun _ h => G_oj_right h⟩

theorem forIn_list_specE {β : Type} (f : BooleanExpr → (Option β × Unit) → PolicyM (ForInStep (Option β × Unit)))
    (P : List BooleanExpr → Assertion (.arg Context (.arg State (.except String .pure))))
    (Q : (Option β × Unit) → Assertion (.arg Context (.arg State (.except String .pure))))
    (hnil : ∀ ctx s, (P [] ctx s).down → (Q (none, ()) ctx s).down)
    (hstep : ∀ st rest b, ⦃P (st :: rest)⦄ f st b ⦃⇓? r => match r with
        | .done b' => Q b'
        | .yield b' => spred(P rest ∧ ⌜b' = (none, ())⌝)⦄) :
    ∀ xs : List BooleanExpr, ⦃P xs⦄ forIn xs ((none : Option β), ()) f ⦃⇓? b => Q b⦄ := by
  intro xs
  induction xs with
  | nil =>
    simp only [List.forIn_nil]
    mvcgen
    rename_i ctx s h
    exact hnil ctx s h
  | cons st rest ih =>
    rw [List.forIn_cons]
    refine Triple.bind _ _ (hstep st rest _) ?_
    intro r
    cases r with
    | done b => exact Triple.pure _ (by intro ctx s h; exact h)
    | yield b =>
      intro ctx s h
      obtain ⟨h1, h2⟩ := h
      simp at h2
      subst h2
      exact ih ctx s h1

theorem pre_exE {α : Type} {B : Context → State → Prop} {X : EOut → Prop} {P : EOut → State → Prop} {prog : PolicyM α}
    {Q : PostCond α (.arg Context (.arg State (.except String .pure)))}
    (h : ∀ m, X m → ⦃fun ctx s => ⌜B ctx s ∧ P m s⌝⦄ prog ⦃Q⦄) :
    ⦃fun ctx s => ⌜B ctx s ∧ ∃ m, X m ∧ P m s⌝⦄ prog ⦃Q⦄ := by
  intro ctx s hpre
  obtain ⟨hb, m, hm, hp⟩ := hpre
  exact h m hm ctx s ⟨hb, hp⟩

theorem conj_loop_sound (c : Configuration) (F : Facts) (eo : Bool) (L : List Community) (A : AsPath × NextHop × Bool) (fuel : Nat)
    (hEval : ∀ ex e o, aEval c F eo L fuel ex e = some o →
      ⦃Pre c F eo L A e⦄ eval fuel ex ⦃⇓? r ctx s => ⌜Base c F eo L A ctx s ∧ SatE o r s⌝⦄)
    (body : Result → PolicyM (ForInStep (Option Result × Unit))) (o : EOut)
    (hbody : ∀ r, (r.exit = true → body r = pure (.done (some r, ()))) ∧
      (r.exit = false → r.value = false → body r = pure (.done (some { r with ret := false }, ()))) ∧
      (r.exit = false → r.value = true → body r = pure (.yield (none, ())))) :
    ∀ xs : List BooleanExpr,
    ⦃fun ctx s => ⌜Base c F eo L A ctx s ∧ ∃ m, conjOut (aEval c F eo L fuel) xs m = some o ∧ G m.vT s⌝⦄
      forIn xs ((none : Option Result), ()) (fun st _ => do
        let r ← eval fuel st
        body r)
    ⦃⇓? b ctx s => ⌜Base c F eo L A ctx s ∧ match b.1 with
      | some x => SatE o x s
      | none => G o.vT s⌝⦄ := by
  apply forIn_list_specE
  · intro ctx s h
    obtain ⟨hb, m, hm, hg⟩ := h
    simp [conjOut] at hm; subst hm
    exact ⟨hb, hg⟩
  · intro st rest b
    apply pre_exE
    intro m hm
    cases hct : m.vT with
    | none => intro ctx s h; exact absurd h.2 (by simp [G, hct])
    | some g0 =>
    obtain ⟨o1, h1, h2⟩ := conjOut_cons_inv hm g0 hct
    have H := hEval st g0 o1 h1
    have hle := (le_conjStep m o1).trans (conjOut_le _ _ _ h2)
    refine Triple.bind _ _ H (fun r => ?_)
    cases hx : r.exit
    · cases hv : r.value
      · rw [(hbody r).2.1 hx hv]
        refine Triple.pure _ ?_
        intro ctx s h
        refine ⟨h.1, ?_⟩
        have hs := h.2; unfold SatE at hs ⊢; simp [hx, hv] at hs ⊢
        exact hle.vF s hs
      · rw [(hbody r).2.2 hx hv]
        refine Triple.pure _ ?_
        intro ctx s h
        have hs := h.2
        unfold SatE at hs; simp [hx, hv] at hs
        simp only [SPred.and, SPred.pure]
        exact ⟨⟨h.1, conjStep m o1, h2, hs⟩, trivial⟩
    · rw [(hbody r).1 hx]
      refine Triple.pure _ ?_
      intro ctx s h
      refine ⟨h.1, ?_⟩
      have hs := h.2; unfold SatE at hs ⊢; simp only [hx, ite_true] at hs ⊢
      split <;> rename_i hv <;> simp only [hv, ite_true, Bool.false_eq_true, ite_false] at hs
      · exact hle.exT s hs
      · exact hle.exF s hs

theorem atom_sat (v : Option Bool) (a e : Bool) (s : State) (hg : G (some e) s) (hv : ∀ b, v = some b → a = b) :
    SatE (atomOut v e) { value := a } s := by
  unfold SatE atomOut
  cases v with
  | none => cases a <;> simp <;> exact hg
  | some b => cases b <;> cases a <;> simp at hv ⊢ <;> exact hg

theorem eval_input (ctx : CommunityContext) : CommunitySetExpr.eval ctx policyFuel .input = pure ctx.input := rfl

theorem pre_mono {α : Type} {p p' : Context → State → Prop}
    {Q : PostCond α (.arg Context (.arg State (.except String .pure)))} {x : PolicyM α}
    (h : ⦃fun ctx s => ⌜p' ctx s⌝⦄ x ⦃Q⦄) (hp : ∀ ctx s, p ctx s → p' ctx s) :
    ⦃fun ctx s => ⌜p ctx s⌝⦄ x ⦃Q⦄ := by
  intro ctx s hs; exact h ctx s (hp ctx s hs)

theorem sound (c : Configuration) (F : Facts) (eo : Bool) (L : List Community) (A : AsPath × NextHop × Bool) : ∀ fuel,
    (∀ stmts e o, aAll c F eo L fuel stmts e = some o →
      ⦃Pre c F eo L A e⦄ execAll fuel stmts ⦃⇓? res ctx s => ⌜Base c F eo L A ctx s ∧ SatA o res s⌝⦄) ∧
    (∀ p e o, aCall c F eo L fuel p e = some o →
      ⦃Pre c F eo L A e⦄ callPolicy fuel p ⦃⇓? r ctx s => ⌜Base c F eo L A ctx s ∧ SatE o r s⌝⦄) ∧
    (∀ st e o, aExec c F eo L fuel st e = some o →
      ⦃Pre c F eo L A e⦄ exec fuel st ⦃⇓? r ctx s => ⌜Base c F eo L A ctx s ∧ SatS o r s⌝⦄) ∧
    (∀ ex e o, aEval c F eo L fuel ex e = some o →
      ⦃Pre c F eo L A e⦄ eval fuel ex ⦃⇓? r ctx s => ⌜Base c F eo L A ctx s ∧ SatE o r s⌝⦄) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_⟩ <;>
      mvcgen [execAll, callPolicy, exec, eval]
  | succ fuel ih =>
    obtain ⟨hAll, hCall, hExec, hEval⟩ := ih
    refine ⟨fun stmts e o ho => ?_, fun p e o ho => ?_, fun st e o ho => ?_, fun ex e o ho => ?_⟩
    · simp only [aAll] at ho
      unfold execAll
      rw [← Array.forIn_toList]
      have LS := loop_sound c F eo L A fuel hExec
          (fun r => if (r.exit || r.ret) = true then pure (ForInStep.done (some (some r), ())) else pure (ForInStep.yield (none, ())))
          (fun r => some r) o
          (fun x s => SatA o x s) (fun r s hs hx => ⟨hs, hx⟩) (by
            intro r; constructor
            · intro hx; rcases hx with hx | hx <;> simp [hx]
            · intro h1 h2; simp [h1, h2]) stmts.toList
      have LS' := pre_mono LS (p := fun ctx s => Base c F eo L A ctx s ∧ G (some e) s) (fun ctx s h => ⟨h.1, _, ho, h.2⟩)
      apply Triple.bind _ _ LS'
      intro b
      rcases b with ⟨b1, _⟩
      cases b1 <;> (dsimp only; refine Triple.pure _ ?_; intro ctx s h; exact h)
    · simp only [aCall, Option.map_eq_some_iff] at ho
      obtain ⟨o, ho, rfl⟩ := ho
      unfold callPolicy
      rw [← Array.forIn_toList]
      have LS := loop_sound c F eo L A fuel hExec
          (fun r => if r.exit = true then pure (ForInStep.done (some r, ()))
            else if r.ret = true then pure (ForInStep.done (some { value := r.value, exit := r.exit, fallThrough := r.fallThrough }, ()))
            else pure (ForInStep.yield (none, ())))
          (fun r => if r.exit = true then r else { value := r.value, exit := r.exit, fallThrough := r.fallThrough }) o
          (fun x s => SatE (callOut o) x s) ?_ (by
            intro r; constructor
            · intro hx; by_cases h1 : r.exit = true <;> simp_all
            · intro h1 h2; simp [h1, h2]) p.statements.toList
      · have LS' := pre_mono LS (p := fun ctx s => Base c F eo L A ctx s ∧ G (some e) s) (fun ctx s h => ⟨h.1, _, ho, h.2⟩)
        apply Triple.bind _ _ LS'
        intro b
        rcases b with ⟨b1, _⟩
        cases b1
        · dsimp only
          mvcgen
          rename_i h
          refine ⟨h.1, ?_⟩
          simp only [SatE, callOut]
          simp [h.1.2.2.2.2.2.1]
          exact G_oj_right h.2
        · dsimp only; refine Triple.pure _ ?_; intro ctx s h; exact h
      · intro r s hs hx
        unfold SatS at hs
        simp only [SatE, callOut]
        by_cases h1 : r.exit = true
        · simp only [h1, ite_true] at hs ⊢; exact hs
        · have h2 : r.ret = true := by simpa [h1] using hx
          simp only [h1, h2, ite_true, Bool.false_eq_true, ite_false] at hs ⊢
          split <;> rename_i hv <;> simp only [hv, ite_true, Bool.false_eq_true, ite_false] at hs
          · exact hs
          · exact G_oj_left hs
    · cases st with
      | static t =>
        simp only [aExec] at ho
        unfold exec
        exact static_sound c F eo L A t e o ho
      | ifThen g ts fs =>
        simp only [aExec] at ho
        split at ho
        · cases ho
        · rename_i ge hge
          have key : ∀ (a b : Option SOut), (match a, b with
              | some ot, some of => some (ifOut ge ot of)
              | _, _ => none) = some o → ∃ ot of, a = some ot ∧ b = some of ∧ o = ifOut ge ot of := by
            intro a b h; cases a <;> cases b <;> simp at h; exact ⟨_, _, rfl, rfl, h.symm⟩
          obtain ⟨ot, of, hot, hof, rfl⟩ := key _ _ ho
          unfold exec
          refine Triple.bind _ _ (hEval g e ge hge) (fun gr => ?_)
          by_cases hx : gr.exit = true
          · simp only [hx, ite_true]
            refine Triple.pure _ ?_
            intro ctx s h
            refine ⟨h.1, ?_⟩
            have h2 := h.2
            unfold SatE at h2; unfold SatS ifOut
            simp only [hx, ite_true] at h2 ⊢
            split <;> rename_i hv <;> simp only [hv, ite_true, Bool.false_eq_true, ite_false] at h2
            · exact G_oj_left h2
            · exact G_oj_left h2
          · simp only [hx, Bool.false_eq_true, ite_false]
            have hle1 : SLe ot (ifOut ge ot of) :=
              ⟨fun _ h => G_oj_right (G_oj_left h), fun _ h => G_oj_right (G_oj_left h),
               fun _ h => G_oj_left h, fun _ h => G_oj_left h⟩
            have hle2 : SLe of (ifOut ge ot of) :=
              ⟨fun _ h => G_oj_right (G_oj_right h), fun _ h => G_oj_right (G_oj_right h),
               fun _ h => G_oj_right h, fun _ h => G_oj_right h⟩
            cases hv : gr.value
            · cases hvf : ge.vF with
              | none =>
                intro ctx s h; exfalso
                have h2 := h.2; unfold SatE at h2; simp [hx, hv, hvf, G] at h2
              | some y =>
                simp only [hvf] at hof
                have H := pre_mono (hAll fs y of hof) (p := fun ctx s => Base c F eo L A ctx s ∧ SatE ge gr s)
                  (fun ctx s h => ⟨h.1, by have h2 := h.2; unfold SatE at h2; simpa [hx, hv, hvf] using h2⟩)
                simp only [Bool.false_eq_true, ite_false]
                refine Triple.bind _ _ H (fun res => ?_)
                cases res with
                | some r =>
                  refine Triple.pure _ ?_; intro ctx s h
                  exact ⟨h.1, satS_mono hle2 h.2.2 h.2.1⟩
                | none =>
                  refine Triple.pure _ ?_; intro ctx s h
                  refine ⟨h.1, ?_⟩
                  unfold SatS; simp only [Bool.false_eq_true, ite_false]
                  exact G_oj_right h.2
            · cases hvt : ge.vT with
              | none =>
                intro ctx s h; exfalso
                have h2 := h.2; unfold SatE at h2; simp [hx, hv, hvt, G] at h2
              | some y =>
                simp only [hvt] at hot
                have H := pre_mono (hAll ts y ot hot) (p := fun ctx s => Base c F eo L A ctx s ∧ SatE ge gr s)
                  (fun ctx s h => ⟨h.1, by have h2 := h.2; unfold SatE at h2; simpa [hx, hv, hvt] using h2⟩)
                simp only [ite_true]
                refine Triple.bind _ _ H (fun res => ?_)
                cases res with
                | some r =>
                  refine Triple.pure _ ?_; intro ctx s h
                  exact ⟨h.1, satS_mono hle1 h.2.2 h.2.1⟩
                | none =>
                  refine Triple.pure _ ?_; intro ctx s h
                  refine ⟨h.1, ?_⟩
                  unfold SatS; simp only [Bool.false_eq_true, ite_false]
                  exact G_oj_left h.2
      | call name =>
        simp only [aExec] at ho
        unfold exec
        have hL : ⦃Pre c F eo L A e⦄ lookupPolicy name
            ⦃⇓? r ctx s => ⌜(Base c F eo L A ctx s ∧ G (some e) s) ∧ r = c.routingPolicies.find? name⌝⦄ := by
          mvcgen [lookupPolicy]
          rename_i h; exact ⟨h, by rw [h.1.1]⟩
        refine Triple.bind _ _ hL (fun r => ?_)
        split at ho
        · rename_i p hp
          simp only [Option.map_eq_some_iff] at ho
          obtain ⟨o', ho', rfl⟩ := ho
          cases r with
          | none => intro ctx s h; exfalso; have := h.2; rw [hp] at this; cases this
          | some p' =>
            by_cases hpp : p' = p
            · subst hpp
              have H := hCall p' e o' ho'
              mvcgen [H]
              · rename_i h _; exact ⟨base_of h.1.1 rfl rfl rfl rfl rfl rfl, G_of h.1.2 rfl⟩
              · rename_i r _ _ h _
                refine ⟨base_of h.1 rfl rfl rfl rfl rfl rfl, ?_⟩
                have h2 := h.2
                unfold SatE at h2; unfold SatS
                dsimp only
                cases hx : r.exit <;> cases hv : r.value <;> simp only [hx, hv, ite_true, Bool.false_eq_true, ite_false] at h2 ⊢
                · exact G_of (G_oj_right h2) rfl
                · exact G_of (G_oj_left h2) rfl
                · exact G_of h2 rfl
                · exact G_of h2 rfl
            · intro ctx s h; exfalso; have := h.2; rw [hp] at this; cases this; exact hpp rfl
        · rename_i hp
          cases ho
          cases r with
          | some p' => intro ctx s h; exfalso; have := h.2; rw [hp] at this; cases this
          | none =>
            mvcgen
            rename_i h _
            refine ⟨base_of h.1.1 rfl rfl rfl rfl rfl rfl, ?_⟩
            unfold SatS; exact G_of h.1.2 rfl
      | traceable inner =>
        simp only [aExec] at ho
        unfold exec
        have H := hAll inner e o ho
        mvcgen [H]
        all_goals first | (rename_i h; exact ⟨h.1, h.2.1⟩) | (rename_i h; exact ⟨h.1, by unfold SatS; simpa using h.2⟩)
        all_goals first | (rename_i h; exact ⟨h.1, h.2.1⟩) | (rename_i h; exact ⟨h.1, by unfold SatS; simpa using h.2⟩)
      | comment =>
        simp only [aExec] at ho; cases ho
        unfold exec
        mvcgen
        all_goals (rename_i h; exact ⟨h.1, by unfold SatS; exact h.2⟩)
      | setLocalPreference x =>
        simp only [aExec] at ho; cases ho
        unfold exec
        have hL := evalLong_frame (fun ctx s => Base c F eo L A ctx s ∧ G (some e) s) x
        mvcgen [hL, writeBgp, write]
        all_goals rename_i h _ _
        all_goals dsimp +zetaDelta only
        all_goals exact ⟨base_of2 h.1 (comm_modify _ (by intro; rfl) _) (path_modify _ (by intro; rfl) _) rfl rfl
          (isSome_modify _ _) rfl rfl rfl rfl rfl, by unfold SatS; exact G_of2 h.2 (comm_modify _ (by intro; rfl) _)⟩
      | setMetric x =>
        simp only [aExec] at ho; cases ho
        unfold exec
        have hL := evalLong_frame (fun ctx s => Base c F eo L A ctx s ∧ G (some e) s) x
        mvcgen [hL, writeBgp, write]
        all_goals rename_i h _
        all_goals exact ⟨base_of2 h.1 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, by unfold SatS; exact G_of2 h.2 rfl⟩
      | setCommunities x =>
        simp only [aExec] at ho
        split at ho
        · rename_i cs hcs
          split at ho
          rotate_left
          · cases ho
          rename_i hcsL
          cases ho
          unfold exec
          have hx : x = .union #[.input, .literal cs] := by
            cases x <;> simp [litUnion] at hcs
            rename_i es
            split at hcs
            · rename_i h; cases hcs; congr; exact Array.toList_inj.mp (by simpa using h)
            · cases hcs
          subst hx
          mvcgen [communityContext, readCommunities, writeBgp, write, liftEval]
          · have h := ‹Base c F eo L A _ _ ∧ G (some e) _›; exfalso; have := h.1.2.1; simp_all
          · have h := ‹Base c F eo L A _ _ ∧ G (some e) _›; exfalso; have := h.1.2.2.2.1; simp_all
          · have h := ‹Base c F eo L A _ _ ∧ G (some e) _›
            rw [eval_union]
            simp only [WP.pure]
            mvcgen [writeBgp, write]
            dsimp +zetaDelta only
            obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, hg⟩ := h
            refine ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_, ?_, a13⟩, ?_⟩
            · rw [comm_set _ _ a12]; exact contains_V (Or.inl hx)
            · rw [comm_set _ _ a12] at hx
              have hm := mem_of_contains_ofArray hx
              simp only [Array.mem_append, List.mem_toArray, List.not_mem_nil, false_or, Array.empty_append] at hm
              rcases hm with hm | hm
              · left; simpa [CommunitySet.contains] using hm
              · right
                have := mem_of_contains_ofArray (by simpa [CommunitySet.contains] using hm)
                simp only [List.all_eq_true, Array.all_eq_true'] at hcsL
                simpa using hcsL x this
            · rw [path_modify _ (by intro; rfl)]; exact a11
            · rw [isSome_modify]; exact a12
            · unfold SatS; refine ⟨_, rfl, fun hh => ?_⟩
              rw [comm_set _ _ a12]; apply contains_V
              simp only [Bool.or_eq_true] at hh
              rcases hh with hh | hh
              · exact Or.inl (a9 hh)
              · exact Or.inr hh
          · have h := ‹Base c F eo L A _ _ ∧ G (some e) _›; exfalso; have := h.1.2.2.1; simp_all [OutputKind.hasBgpAttributes]
        · cases ho
      | _ => simp [aExec] at ho
    · cases ex with
      | static t =>
        cases t <;> simp [aEval] at ho <;> subst ho <;> unfold eval <;> mvcgen <;>
          (rename_i h; exact ⟨h.1, by unfold SatE; simpa using h.2⟩)
      | call name =>
        simp only [aEval] at ho
        unfold eval
        have hL : ⦃Pre c F eo L A e⦄ lookupPolicy name
            ⦃⇓? r ctx s => ⌜(Base c F eo L A ctx s ∧ G (some e) s) ∧ r = c.routingPolicies.find? name⌝⦄ := by
          mvcgen [lookupPolicy]
          rename_i h; exact ⟨h, by rw [h.1.1]⟩
        refine Triple.bind _ _ hL (fun r => ?_)
        split at ho
        · rename_i p hp
          cases r with
          | none => intro ctx s h; exfalso; have := h.2; rw [hp] at this; cases this
          | some p' =>
            by_cases hpp : p' = p
            · subst hpp
              have H := hCall p' e o ho
              mvcgen [H]
              · rename_i h _; exact ⟨base_of h.1.1 rfl rfl rfl rfl rfl rfl, G_of h.1.2 rfl⟩
              · rename_i s0 _ r _ _ h _
                refine ⟨base_of h.1 rfl rfl rfl rfl ?_ rfl, ?_⟩
                · dsimp +zetaDelta only; rw [s0.1.1.2.2.2.2.2.2.1, h.1.2.2.2.2.2.2.1]
                · have h2 := h.2
                  unfold SatE at h2 ⊢
                  exact (by
                    cases hx : r.exit <;> cases hv : r.value <;> simp only [hx, hv, ite_true, Bool.false_eq_true, ite_false] at h2 ⊢ <;>
                      exact G_of h2 rfl)
            · intro ctx s h; exfalso; have := h.2; rw [hp] at this; cases this; exact hpp rfl
        · rename_i hp
          cases ho
          cases r with
          | some p' => intro ctx s h; exfalso; have := h.2; rw [hp] at this; cases this
          | none =>
            mvcgen
            rename_i h _
            refine ⟨base_of h.1.1 rfl rfl rfl rfl rfl rfl, ?_⟩
            unfold SatE; exact G_of h.1.2 rfl
      | conjunction es =>
        simp only [aEval] at ho
        unfold eval
        dsimp only
        rw [← Array.forIn_toList]
        have LS := conj_loop_sound c F eo L A fuel hEval
          (fun r => if r.exit = true then pure (ForInStep.done (some r, ()))
            else if (!r.value) = true then pure (ForInStep.done (some { r with ret := false }, ()))
            else pure (ForInStep.yield (none, ()))) o (by
              intro r; refine ⟨fun h => by simp [h], fun h1 h2 => by simp [h1, h2], fun h1 h2 => by simp [h1, h2]⟩)
          es.toList
        have LS' := pre_mono LS (p := fun ctx s => Base c F eo L A ctx s ∧ G (some e) s) (fun ctx s h => ⟨h.1, _, ho, h.2⟩)
        apply Triple.bind _ _ LS'
        intro b
        rcases b with ⟨b1, _⟩
        cases b1
        · dsimp only; refine Triple.pure _ ?_; intro ctx s h
          exact ⟨h.1, by unfold SatE; simpa using h.2⟩
        · dsimp only; refine Triple.pure _ ?_; intro ctx s h; exact h
      | not e' =>
        simp only [aEval, Option.map_eq_some_iff] at ho
        obtain ⟨o', ho', rfl⟩ := ho
        unfold eval
        have H := hEval e' e o' ho'
        refine Triple.bind _ _ H (fun r => ?_)
        refine Triple.pure _ ?_
        intro ctx s h
        refine ⟨h.1, ?_⟩
        have h2 := h.2
        unfold SatE at h2 ⊢
        cases hx : r.exit <;> cases hv : r.value <;> simp [hx, hv] at h2 ⊢ <;> exact h2
      | legacyMatchAsPath name =>
        simp only [aEval] at ho; cases ho
        unfold eval
        mvcgen [liftEval]
        · have h := ‹Base c F eo L A _ _ ∧ G (some e) _›
          have hn := ‹_ = (none : Option AsPathAccessList)›
          exact ⟨base_of h.1 rfl rfl rfl rfl rfl rfl, atom_sat _ _ _ _ (G_of h.2 rfl) (by
            intro b hb; obtain ⟨l, hl, _⟩ := h.1.2.2.2.2.2.2.2.2.2.2.2.2.1 name b hb
            rw [h.1.1] at hn; rw [hn] at hl; cases hl)⟩
        · have h := ‹Base c F eo L A _ _ ∧ G (some e) _›; exfalso; have := h.1.2.1; simp_all
        · have h := ‹Base c F eo L A _ _ ∧ G (some e) _›; exfalso; have := h.1.2.2.2.1; simp_all
        · have h := ‹Base c F eo L A _ _ ∧ G (some e) _›
          rename_i l hl _ _ _
          cases hx : l.permits _ with
          | error err => show (wp⟦(throw err : Except String Bool)⟧ _).down; simp; trivial
          | ok a =>
            show (wp⟦(pure a : Except String Bool)⟧ _).down
            simp only [WP.pure]
            refine ⟨h.1, atom_sat _ _ _ _ h.2 ?_⟩
            intro b hb
            obtain ⟨l', hl', hp⟩ := h.1.2.2.2.2.2.2.2.2.2.2.2.2.1 name b hb
            rw [h.1.1] at hl; rw [hl] at hl'; cases hl'
            rw [hx] at hp; cases hp; rfl
      | matchCommunities se me =>
        cases se <;> simp [aEval] at ho
        cases me <;> simp [aEval] at ho
        rename_i name
        subst ho
        unfold eval
        mvcgen [liftEval, communityContext, readCommunities]
        · have h := ‹Base c F eo L A _ _ ∧ G (some e) _›; exfalso; have := h.1.2.1; simp_all
        · have h := ‹Base c F eo L A _ _ ∧ G (some e) _›; exfalso; have := h.1.2.2.2.1; simp_all
        · have h := ‹Base c F eo L A _ _ ∧ G (some e) _›
          rw [eval_input]
          simp only [WP.pure]
          rename_i ctx0 s0 _ _ _
          cases hx : (CommunitySetMatchExpr.reference name).eval
              { config := ctx0.config, input := ctx0.original.communities } policyFuel ctx0.original.communities with
          | error err =>
            have : (liftEval (Except.error err : EvalM Bool) : PolicyM Bool) = throw err := rfl
            rw [this]; mvcgen
          | ok a =>
            have : (liftEval (Except.ok a : EvalM Bool) : PolicyM Bool) = pure a := rfl
            rw [this]; mvcgen
            refine ⟨h.1, atom_sat _ _ _ _ h.2 ?_⟩
            intro b hb
            have hp := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 name b hb
            rw [h.1.1] at hx; rw [hx] at hp; cases hp; rfl
      | matchPrefixSet ps =>
        cases ps <;> simp [aEval] at ho
        rename_i name
        subst ho
        unfold eval
        mvcgen
        · have h := ‹Base c F eo L A _ _ ∧ G (some e) _›
          rename_i l hl
          refine ⟨h.1, atom_sat _ _ _ _ h.2 ?_⟩
          intro b hb
          obtain ⟨l', hl', hp⟩ := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 name b hb
          rw [h.1.1] at hl; rw [hl] at hl'; cases hl'; exact hp
        · have h := ‹Base c F eo L A _ _ ∧ G (some e) _›
          have hn := ‹_ = (none : Option RouteFilterList)›
          exact ⟨base_of h.1 rfl rfl rfl rfl rfl rfl, atom_sat _ _ _ _ (G_of h.2 rfl) (by
            intro b hb; obtain ⟨l, hl, _⟩ := h.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 name b hb
            rw [h.1.1] at hn; rw [hn] at hl; cases hl)⟩
      | _ => simp [aEval] at ho


/-- A guarantee of `ext` in the outcomes that accept. -/
def accExt (o : EOut) : Bool :=
  (match o.exT with | some g => g | none => true) && (match o.vT with | some g => g | none => true)

/-- No outcome rejects. -/
def noReject (o : EOut) : Bool := o.exF.isNone && o.vF.isNone

theorem process_sound {c : Configuration} {F : Facts} {eo : Bool} {L : List Community} {ctx : Context}
    {policy : RoutingPolicy} {output : Route} {res : Outcome} {ao : EOut}
    (hrun : process ctx policy output = .ok res) (ha : aCall c F eo L policyFuel policy eo = some ao)
    (hc : ctx.config = c) (hu : ctx.useOutputAttributes = false) (hk : ctx.outputKind = .bgp)
    (hF : FactsOk c F ctx) (heo : eo = true → ctx.original.communities.contains extTag = true)
    (hout : ∀ x, ctx.original.communities.contains x = true → output.communities.contains x = true)
    (hout' : ∀ x, output.communities.contains x = true → ctx.original.communities.contains x = true ∨ x ∈ L)
    (hb : output.bgp.isSome = true) :
    (res.output.asPath, res.output.nextHop, res.output.generated) = (output.asPath, output.nextHop, output.generated) ∧
    ((∀ x, ctx.original.communities.contains x = true → res.output.communities.contains x = true) ∧
     (∀ x, res.output.communities.contains x = true → ctx.original.communities.contains x = true ∨ x ∈ L)) ∧
    (res.accepted = true → accExt ao = true → res.output.communities.contains extTag = true) ∧
    (noReject ao = true → res.accepted = true) ∧ res.output.bgp.isSome = true ∧
    (res.accepted = true → (ao.exT.isSome || ao.vT.isSome) = true) := by
  simp only [process, bind, Except.bind] at hrun
  split at hrun
  · cases hrun
  · rename_i r hr
    cases hrun
    have T := (sound c F eo L (output.asPath, output.nextHop, output.generated) policyFuel).2.1 policy eo ao ha
    have := triple_result T (s := { output }) (P := fun ctx s => Base c F eo L (output.asPath, output.nextHop, output.generated) ctx s ∧ G (some eo) s)
      ⟨⟨hc, hu, hk, rfl, rfl, rfl, rfl, rfl, heo, ⟨hout, hout'⟩, rfl, hb, hF⟩, ⟨eo, rfl, fun h => hout _ (heo h)⟩⟩ hr
    obtain ⟨hB, hS⟩ := this
    obtain ⟨_, _, _, _, _, _, _, hsup, _, hsub, hpath, hbs, _⟩ := hB
    refine ⟨hpath, hsub, ?_, ?_, hbs, ?_⟩
    · intro hacc hae
      simp only [Bool.and_eq_true] at hacc
      unfold SatE at hS
      unfold accExt at hae
      simp only [Bool.and_eq_true] at hae
      split at hS
      · simp only [hacc.1, ite_true] at hS
        obtain ⟨g, hg, hgi⟩ := hS
        rw [hg] at hae; exact hgi hae.1
      · simp only [hacc.1, ite_true] at hS
        obtain ⟨g, hg, hgi⟩ := hS
        rw [hg] at hae; exact hgi hae.2
    · intro hnr
      unfold noReject at hnr
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hnr
      simp only [hsup, Bool.and_eq_true]
      unfold SatE at hS
      refine ⟨?_, by decide⟩
      cases hv : r.1.value
      · exfalso
        split at hS <;> simp [hv, hnr.1, hnr.2, G] at hS
      · rfl

    · intro hacc
      simp only [Bool.and_eq_true] at hacc
      unfold SatE at hS
      split at hS
      · simp only [hacc.1, ite_true] at hS
        obtain ⟨g, hg, _⟩ := hS; simp [hg]
      · simp only [hacc.1, ite_true] at hS
        obtain ⟨g, hg, _⟩ := hS; simp [hg]

end Company.Trial
