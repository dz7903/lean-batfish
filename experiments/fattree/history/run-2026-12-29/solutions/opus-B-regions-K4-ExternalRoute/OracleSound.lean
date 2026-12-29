import experiments.fattree.runs.trial.Checks

/-!
# The oracles tell the truth

On a path `N ++ 64500 :: asns` with `N` ASes of the network and `asns` of class `t` (`PathOf`),
the regexes of the table have the values `regexVal` gives them (`regexVal_sound`, from the checks of
`Explore`), hence the AS-path lists those `listVal` gives; and the community matches have the values
`commVal` gives.
-/

namespace Company.Regions.K4.Trial

open LeanBatfish LeanBatfish.Model

def regexCheck (R : String) (kd : Kind) : Bool :=
  match kd with
  | .eq k => match Regex.parse R, Regex.parse (Company.classRegex k) with
    | .ok r1, .ok r2 => checkRegexes false r1 r2
    | _, _ => false
  | .sub k => match Regex.parse R, Regex.parse (Company.classRegex k) with
    | .ok r1, .ok r2 => checkRegexes true r1 r2
    | _, _ => false
  | .any => match Regex.parse R with
    | .ok r => r == .seq .empty (.rep (.chars .dot) 0 none)
    | _ => false
  | .internal => match Regex.parse R, Regex.parse "a" with
    | .ok r1, .ok ra => ra == .seq .empty (.chars (.single 'a')) && checkRegexes false ra r1
    | _, _ => false

def kindOK : Kind → Bool
  | .eq k => 1 ≤ k && k ≤ 6
  | .sub k => 1 ≤ k && k ≤ 6
  | _ => true

def tableOK : Bool :=
  table.all (fun (R, kd) => regexCheck R kd && kindOK kd) &&
  (List.range 6).all (fun u => regexCheck (Company.classRegex (u + 1)) (.eq (u + 1)))

/-- The ASes from outside: positive, not the network's, and of class `t` only. -/
def WanOK (t : Nat) (asns : List Nat) : Prop :=
  (∀ a ∈ asns, 0 < a ∧ a < 4200000000) ∧
  ∀ u, 1 ≤ u → u ≤ 6 → (regexFind (Company.classRegex u)
    (AsPath.render ((64500 :: asns).map AsSet.single).toArray) = .ok true ↔ u = t)

/-- A path of class `t` through ASes of the network. -/
def PathOf (t : Nat) (path : AsPath) : Prop :=
  ∃ Nl asns, path = ((Nl ++ 64500 :: asns).map AsSet.single).toArray ∧ (∀ a ∈ Nl, NetTok a) ∧ WanOK t asns

theorem regexFind_of_parse {R : String} {r : Regex} (h : Regex.parse R = .ok r) (s : String) :
    regexFind R s = .ok (r.find s) := by
  unfold regexFind; rw [h]; rfl

theorem regexFind_ok_of_parse {R : String} {r : Regex} (h : Regex.parse R = .ok r) (s : String) :
    ∃ b, regexFind R s = .ok b := ⟨_, regexFind_of_parse h s⟩

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {a : α} {b : β} : ∀ {l : List (α × β)},
    l.lookup a = some b → (a, b) ∈ l
  | [], h => by simp at h
  | (x, y) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hx; simp at hx; subst hx; cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem render_eq_of_check {imp : Bool} {r1 r2 : Regex} (hc : checkRegexes imp r1 r2 = true)
    {Nl asns : List Nat} (hN : ∀ a ∈ Nl, NetTok a) (ha : ∀ a ∈ asns, 0 < a ∧ a < 4200000000) :
    if imp then (!r1.find (AsPath.render ((Nl ++ 64500 :: asns).map AsSet.single).toArray) ||
      r2.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray)) = true else
    r1.find (AsPath.render ((Nl ++ 64500 :: asns).map AsSet.single).toArray) =
      r2.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray) :=
  find_rel_of_check hc Nl asns hN ha

theorem tableOK_mem (hT : tableOK = true) {R : String} {kd : Kind} (h : (R, kd) ∈ table) :
    regexCheck R kd = true ∧ kindOK kd = true := by
  simp only [tableOK, Bool.and_eq_true, List.all_eq_true] at hT
  have := hT.1 _ h
  simpa using this

/-- The classes of a path do not change when ASes of the network are prepended. -/
theorem classRegex_prepend (hT : tableOK = true) {u : Nat} (hu1 : 1 ≤ u) (hu6 : u ≤ 6)
    {Nl asns : List Nat} (hN : ∀ a ∈ Nl, NetTok a) (ha : ∀ a ∈ asns, 0 < a ∧ a < 4200000000) :
    regexFind (Company.classRegex u) (AsPath.render ((Nl ++ 64500 :: asns).map AsSet.single).toArray) =
      regexFind (Company.classRegex u) (AsPath.render ((64500 :: asns).map AsSet.single).toArray) := by
  simp only [tableOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hT
  have hc := hT.2 (u - 1) (by omega)
  rw [show u - 1 + 1 = u by omega] at hc
  simp only [regexCheck] at hc
  split at hc
  · rename_i r1 r2 h1 h2
    rw [regexFind_of_parse h1, regexFind_of_parse h1]
    have := render_eq_of_check hc hN ha
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    rw [this, ← regexFind_of_parse h2, ← regexFind_of_parse h1]
  · cases hc

theorem dotstar_find (s : String) : (Regex.seq .empty (.rep (.chars .dot) 0 none)).find s = true := by
  rw [find_iff_sem (by decide)]
  exact ⟨0, 0, Nat.zero_le _, 0, rfl, 0, Nat.le_refl _, by simp, rfl⟩

/-- **The regexes of the table** have on paths of class `t` the values `regexVal` gives. -/
theorem regexVal_sound (hT : tableOK = true) {t : Nat} {R : String} {b : Bool}
    (hv : regexVal false t R = some b) {path : AsPath} (hp : PathOf t path) :
    regexFind R (AsPath.render path) = .ok b := by
  obtain ⟨Nl, asns, rfl, hN, hw⟩ := hp
  have ha := hw.1
  unfold regexVal at hv
  split at hv
  · rename_i k hk
    cases hv
    obtain ⟨hc, hko⟩ := tableOK_mem hT (lookup_mem hk)
    simp only [kindOK, Bool.and_eq_true, decide_eq_true_eq] at hko
    simp only [regexCheck] at hc
    split at hc
    · rename_i r1 r2 h1 h2
      have := render_eq_of_check hc hN ha
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [regexFind_of_parse h1, this]
      have hcl := hw.2 k hko.1 hko.2
      rw [regexFind_of_parse h2] at hcl
      congr 1
      cases hb : r2.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray)
      · rw [hb] at hcl
        have : k ≠ t := fun h => by have := hcl.mpr h; cases this
        simp [this]
      · rw [hb] at hcl
        have := hcl.mp rfl
        simp [this]
    · cases hc
  · rename_i k hk
    obtain ⟨hc, hko⟩ := tableOK_mem hT (lookup_mem hk)
    simp only [kindOK, Bool.and_eq_true, decide_eq_true_eq] at hko
    split at hv
    · cases hv
    · rename_i hkt
      cases hv
      simp only [regexCheck] at hc
      split at hc
      · rename_i r1 r2 h1 h2
        have := render_eq_of_check hc hN ha
        simp only [↓reduceIte] at this
        rw [regexFind_of_parse h1]
        congr 1
        cases hb : r1.find (AsPath.render ((Nl ++ 64500 :: asns).map AsSet.single).toArray)
        · rfl
        · rw [hb] at this
          simp only [Bool.not_true, Bool.false_or] at this
          have hcl := hw.2 k hko.1 hko.2
          rw [regexFind_of_parse h2, this] at hcl
          exact absurd (hcl.mp rfl) (by simpa using hkt)
      · cases hc
  · rename_i hk
    cases hv
    obtain ⟨hc, _⟩ := tableOK_mem hT (lookup_mem hk)
    simp only [regexCheck] at hc
    split at hc
    · rename_i r hr
      simp only [beq_iff_eq] at hc
      subst hc
      rw [regexFind_of_parse hr, dotstar_find]
    · cases hc
  · simp at hv
  · cases hv

/-! ## AS-path lists -/

def permitsL (s : String) : List AsPathAccessListLine → EvalM Bool
  | [] => pure false
  | line :: ls => do
    let m ← regexFind line.regex s
    if m then pure (line.action == .permit) else permitsL s ls

theorem permits_eq (l : AsPathAccessList) (p : AsPath) : l.permits p = permitsL p.render l.lines.toList := by
  unfold AsPathAccessList.permits
  simp only [← Array.forIn_toList]
  generalize l.lines.toList = ls
  induction ls with
  | nil => rfl
  | cons line ls ih =>
    simp only [permitsL, List.forIn_cons, ← ih, bind_assoc]
    congr 1; funext m
    cases m <;> simp

theorem listGo_sound {rv : String → Option Bool} {s : String} :
    ∀ (ls : List AsPathAccessListLine) (b : Bool), listGo rv ls = some b →
      (∀ line ∈ ls, ∀ b', rv line.regex = some b' → regexFind line.regex s = .ok b') →
      permitsL s ls = .ok b
  | [], b, h, _ => by simp only [listGo, Option.some.injEq] at h; subst h; rfl
  | line :: ls, b, h, hrv => by
    simp only [listGo] at h
    split at h
    · rename_i hl
      cases h
      have := hrv line (List.mem_cons_self ..) true hl
      simp only [permitsL, this, bind, Except.bind, ↓reduceIte]; rfl
    · rename_i hl
      have := hrv line (List.mem_cons_self ..) false hl
      simp only [permitsL, this, bind, Except.bind, Bool.false_eq_true, ↓reduceIte]
      exact listGo_sound ls b h (fun l' hl' => hrv l' (List.mem_cons_of_mem _ hl'))
    · cases h

theorem listVal_sound (hT : tableOK = true) {t : Nat} {l : AsPathAccessList} {b : Bool}
    (hv : listVal (regexVal false t) l = some b) {path : AsPath} (hp : PathOf t path) :
    l.permits path = .ok b := by
  rw [permits_eq]
  exact listGo_sound _ b hv fun line _ b' h => regexVal_sound hT h hp

/-! ## Community matches -/

theorem anyM_is (cs : Array Community) (c0 : Community) (ctx : CommunityContext) (n : Nat) :
    cs.anyM (fun c => CommunityMatchExpr.eval ctx (n + 1) (.is c0) c) = .ok (cs.contains c0) := by
  simp only [CommunityMatchExpr.eval]
  have : (fun c => (pure (c == c0) : EvalM Bool)) = (pure <| (fun c => c == c0) ·) := rfl
  rw [this, Array.anyM_pure]
  congr 1
  rw [Bool.eq_iff_iff, Array.any_eq_true, Array.contains_iff]
  constructor
  · rintro ⟨i, hi, h⟩; simp at h; rw [← h]; exact Array.getElem_mem hi
  · intro h; obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem h; exact ⟨i, hi, by simp⟩

theorem atomVal_sound {down ext : Option Bool} {cs : CommunitySet} {cfg : Configuration}
    (hd : ∀ b, down = some b → cs.contains Company.downTag = b)
    (he : ∀ b, ext = some b → cs.contains Company.externalTag = b) (n : Nat) :
    ∀ (e : CommunitySetMatchExpr) (b : Bool), atomVal down ext e = some b →
      e.eval ⟨cfg, cs⟩ (n + 2) cs = .ok b := by
  intro e b h
  unfold atomVal at h
  split at h
  · rename_i c
    simp only [CommunitySetMatchExpr.eval]
    rw [anyM_is]
    split at h
    · rename_i hc; simp at hc; subst hc; exact congrArg _ (hd b h)
    · split at h
      · rename_i _ hc; simp at hc; subst hc; exact congrArg _ (he b h)
      · cases h
  · cases h

def aclL (cc : CommunityContext) (n : Nat) (s : CommunitySet) :
    List (LineAction × CommunitySetMatchExpr) → EvalM Bool
  | [] => pure false
  | (a, e) :: ls => do
    let m ← e.eval cc n s
    if m then pure (a == .permit) else aclL cc n s ls

theorem acl_eq (cc : CommunityContext) (n : Nat) (s : CommunitySet) (lines : Array (LineAction × CommunitySetMatchExpr)) :
    CommunitySetMatchExpr.eval cc (n + 1) (.acl lines) s = aclL cc n s lines.toList := by
  simp only [CommunitySetMatchExpr.eval]
  simp only [← Array.forIn_toList]
  generalize lines.toList = ls
  induction ls with
  | nil => rfl
  | cons x ls ih =>
    obtain ⟨a, e⟩ := x
    simp only [aclL, List.forIn_cons, ← ih, bind_assoc]
    congr 1; funext m
    cases m <;> simp

theorem aclGo_sound {down ext : Option Bool} {cs : CommunitySet} {cfg : Configuration}
    (hd : ∀ b, down = some b → cs.contains Company.downTag = b)
    (he : ∀ b, ext = some b → cs.contains Company.externalTag = b) (n : Nat) :
    ∀ (ls : List (LineAction × CommunitySetMatchExpr)) (b : Bool), aclGo down ext ls = some b →
      aclL ⟨cfg, cs⟩ (n + 2) cs ls = .ok b
  | [], b, h => by simp only [aclGo, Option.some.injEq] at h; subst h; rfl
  | (a, e) :: ls, b, h => by
    simp only [aclGo] at h
    split at h
    · rename_i hl
      cases h
      simp only [aclL, atomVal_sound hd he n e true hl, bind, Except.bind, ↓reduceIte]; rfl
    · rename_i hl
      simp only [aclL, atomVal_sound hd he n e false hl, bind, Except.bind, Bool.false_eq_true, ↓reduceIte]
      exact aclGo_sound hd he n ls b h
    · cases h

theorem commVal_sound {down ext : Option Bool} {cs : CommunitySet} {cfg : Configuration}
    (hd : ∀ b, down = some b → cs.contains Company.downTag = b)
    (he : ∀ b, ext = some b → cs.contains Company.externalTag = b) {name : String}
    {e : CommunitySetMatchExpr} (hf : cfg.communitySetMatchExprs.find? name = some e) {b : Bool}
    (h : commVal down ext e = some b) :
    CommunitySetMatchExpr.eval ⟨cfg, cs⟩ policyFuel (.reference name) cs = .ok b := by
  show CommunitySetMatchExpr.eval _ (255 + 1) _ _ = _
  rw [CommunitySetMatchExpr.eval]
  simp only [hf]
  unfold commVal at h
  split at h
  · rw [show (255 : Nat) = 254 + 1 from rfl, acl_eq]; exact aclGo_sound hd he 252 _ b h
  · exact atomVal_sound hd he 253 _ b h

end Company.Regions.K4.Trial
