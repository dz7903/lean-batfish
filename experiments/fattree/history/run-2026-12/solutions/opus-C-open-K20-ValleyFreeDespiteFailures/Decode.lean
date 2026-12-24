import experiments.fattree.runs.trial.DecodeVc

/-!
# Valley-free paths from the interfaces

A route in a router's interface is valley-free there: its AS path is read off its rendering one
AS at a time (`peel`, `last`), with the solver's facts of `DecodeVc`, and the tiers of its ASes
are those of the routers of the network (`tierOfAs`), checked by computation over the bounded
ranges the token regexes allow.
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

/-! ## No space in the rendering of a segment -/

/-- The string has no space. -/
def NoSp (s : String) : Prop := ' ' ∉ s.toList

theorem noSp_append {a b : String} (ha : NoSp a) (hb : NoSp b) : NoSp (a ++ b) := by
  intro h
  rw [String.toList_append, List.mem_append] at h
  exact h.elim ha hb

theorem noSp_intercalate {sep : String} (hsep : NoSp sep) :
    ∀ {l : List String}, (∀ x ∈ l, NoSp x) → NoSp (sep.intercalate l)
  | [], _ => by intro h; simp at h
  | [x], h => by simpa using h x (by simp)
  | x :: y :: l, h => by
    rw [String.intercalate_cons_cons]
    exact noSp_append (noSp_append (h x (by simp)) hsep)
      (noSp_intercalate hsep (fun z hz => h z (List.mem_cons_of_mem _ hz)))

theorem noSp_repr (n : Nat) : NoSp (toString n) := by
  intro hc
  have hc' : ' ' ∈ n.repr.toList := hc
  rw [Nat.toList_repr] at hc'
  have hd := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc'
  revert hd
  decide

theorem noSp_lit {s : String} (h : s.toList.all (· != ' ') = true) : NoSp s := by
  intro hc
  have := List.all_eq_true.mp h ' ' hc
  simp at this

theorem noSp_asSet (s : AsSet) : NoSp s.toString := by
  have hbody : NoSp (",".intercalate (s.asns.toList.map toString)) :=
    noSp_intercalate (noSp_lit (by decide)) (by
      intro y hy; simp only [List.mem_map] at hy; obtain ⟨n, _, rfl⟩ := hy; exact noSp_repr n)
  unfold AsSet.toString
  split
  · exact hbody
  all_goals exact noSp_append (noSp_append (noSp_lit (by decide)) hbody) (noSp_lit (by decide))

theorem contains_space_false {s : String} (h : NoSp s) : s.contains " " = false := by
  rw [String.contains_string_eq_false_iff]
  rintro ⟨u, v, huv⟩
  apply h
  rw [← huv]
  simp

theorem plain_right {a b : String} (h : Plain (a ++ b)) : Plain b := by
  intro c hc
  exact h c (by rw [String.toList_append]; exact List.mem_append_right _ hc)

/-! ## Renderings of short paths -/

theorem render_nil : AsPath.render (⟨[]⟩ : AsPath) = "" := rfl

theorem render_one (s : AsSet) : AsPath.render (⟨[s]⟩ : AsPath) = s.toString := by
  simp [AsPath.render]

theorem render_cons2 (s t : AsSet) (q : List AsSet) :
    AsPath.render (⟨s :: t :: q⟩ : AsPath) = s.toString ++ " " ++ AsPath.render ⟨t :: q⟩ := by
  simp [AsPath.render, String.intercalate_cons_cons]

theorem plain_asSet (s : AsSet) : Plain s.toString := by
  rw [← render_one]; exact AsPath.plain_render _

theorem toString_cases (s : AsSet) :
    (∃ a, s = AsSet.single a ∧ s.toString = toString a) ∨
    (∃ z, s.toString = "{" ++ z ∨ s.toString = "(" ++ z ∨ s.toString = "[" ++ z) := by
  obtain ⟨asns, conf⟩ := s
  unfold AsSet.toString
  dsimp only
  split
  · rename_i hsz
    left
    obtain ⟨a, ha⟩ := Array.size_eq_one_iff.mp hsz
    subst ha
    exact ⟨a, rfl, by simp⟩
  · right; exact ⟨_, Or.inl String.append_assoc⟩
  · right; exact ⟨_, Or.inr (Or.inl String.append_assoc)⟩
  · right; exact ⟨_, Or.inr (Or.inr String.append_assoc)⟩

/-- A segment whose rendering is a token is a single AS. -/
theorem single_of_token {T : Regex} (hnb : NoBracket T) {s : AsSet}
    (h : T.find s.toString = true) : ∃ a, s = AsSet.single a ∧ T.find (toString a) = true := by
  have hpl := plain_asSet s
  rcases toString_cases s with ⟨a, rfl, he⟩ | ⟨z, hz | hz | hz⟩
  · exact ⟨a, rfl, he ▸ h⟩
  all_goals
    rw [hz] at h hpl
    have := hnb z (plain_right hpl)
    simp_all

/-! ## Peeling -/

theorem length_le_size (p : AsPath) : p.length ≤ p.size := by
  unfold AsPath.length
  exact Array.size_filter_le

theorem peel {R T R' : Regex} (hp : PeelOk R T R') (hnb : NoBracket T) {p : AsPath} {n : Nat}
    (hR : R.find p.render = true) (hl : p.length = n + 2) :
    ∃ a q, p = #[AsSet.single a] ++ q ∧ T.find (toString a) = true ∧ R'.find q.render = true ∧
      q.length = n + 1 := by
  obtain ⟨l⟩ := p
  match l, hR, hl with
  | [], _, hl => have := length_le_size ⟨[]⟩; simp at this; omega
  | [s], _, hl => have := length_le_size ⟨[s]⟩; simp at this; omega
  | s :: t :: q, hR, hl =>
    rw [render_cons2] at hR
    obtain ⟨hT, hR'⟩ := hp _ _ (plain_asSet s) (AsPath.plain_render _)
      (contains_space_false (noSp_asSet s)) hR
    obtain ⟨a, rfl, ha⟩ := single_of_token hnb hT
    have he : (⟨AsSet.single a :: t :: q⟩ : AsPath) = #[AsSet.single a] ++ ⟨t :: q⟩ := by
      apply Array.toList_inj.mp; simp
    refine ⟨a, ⟨t :: q⟩, he, ha, hR', ?_⟩
    rw [he, AsPath.length_prepend] at hl
    omega

theorem last {T : Regex} (hl : LastOk T) (hnb : NoBracket T) {p : AsPath}
    (h : T.find p.render = true) : ∃ a, p = #[AsSet.single a] ∧ T.find (toString a) = true := by
  obtain ⟨l⟩ := p
  match l, h with
  | [], h => rw [render_nil, hl.2] at h; cases h
  | [s], h =>
    rw [render_one] at h
    obtain ⟨a, rfl, ha⟩ := single_of_token hnb h
    exact ⟨a, rfl, ha⟩
  | s :: t :: q, h =>
    rw [render_cons2, hl.1 _ _ (plain_asSet s) (AsPath.plain_render _)
      (contains_space_false (noSp_asSet s))] at h
    cases h


/-! ## Tiers of the ASes -/

/-- The tiers of the ASes allowed by each token, by computation over the bounded ranges. -/
theorem tiers_A_check : (List.range' 4200000100 19010).all
    (fun a => !(tA.find (toString a)) || tierOfAs network a == some 1) = true := by
  native_decide

theorem tiers_C_check : (List.range' 4200100000 100).all
    (fun a => tierOfAs network a == some 2) = true := by
  native_decide

theorem tiers_A0_check : (List.range' 4200000100 10).all
    (fun a => tierOfAs network a == some 1) = true := by
  native_decide

theorem tier_D : tierOfAs network 4200000101 = some 1 := by native_decide
theorem tier_O : tierOfAs network 4200000200 = some 0 := by native_decide

theorem of_range_all {lo n : Nat} {f : Nat → Bool} (h : (List.range' lo n).all f = true) {a : Nat}
    (h1 : lo ≤ a) (h2 : a < lo + n) : f a = true :=
  List.all_eq_true.mp h a (List.mem_range'_1.mpr ⟨h1, h2⟩)

theorem tier_A {a : Nat} (h : tA.find (toString a) = true) : tierOfAs network a = some 1 := by
  obtain ⟨h1, h2⟩ := bound_A a h
  have := of_range_all tiers_A_check h1 (by omega)
  simp only [h, Bool.not_true, Bool.false_or, beq_iff_eq] at this
  exact this

theorem tier_C {a : Nat} (h : tC.find (toString a) = true) : tierOfAs network a = some 2 := by
  obtain ⟨h1, h2⟩ := bound_C a h
  have := of_range_all tiers_C_check h1 (by omega)
  simpa using this

theorem tier_A0 {a : Nat} (h : tA0.find (toString a) = true) : tierOfAs network a = some 1 := by
  obtain ⟨h1, h2⟩ := bound_A0 a h
  have := of_range_all tiers_A0_check h1 (by omega)
  simpa using this

theorem tier_tD {a : Nat} (h : tD.find (toString a) = true) : tierOfAs network a = some 1 := by
  rw [bound_D a h]; exact tier_D

theorem tier_tO {a : Nat} (h : tO.find (toString a) = true) : tierOfAs network a = some 0 := by
  rw [bound_O a h]; exact tier_O

/-! ## Paths of single ASes and their tiers -/

/-- The path `p` is made of the single ASes `l`, whose tiers from the origin are `ts`. -/
def Tiered (p : AsPath) (ts : List Nat) : Prop :=
  ∃ l : List Nat, p = ⟨l.map AsSet.single⟩ ∧ l.reverse.mapM (tierOfAs network) = some ts

theorem tiered_cons {a : Nat} {t : Nat} {q : AsPath} {ts : List Nat}
    (ha : tierOfAs network a = some t) (hq : Tiered q ts) : Tiered (#[AsSet.single a] ++ q) (ts ++ [t]) := by
  obtain ⟨l, rfl, hl⟩ := hq
  refine ⟨a :: l, ?_, ?_⟩
  · apply Array.toList_inj.mp; simp
  · simp [List.reverse_cons, List.mapM_append, hl, ha]

theorem tiered_one {a : Nat} {t : Nat} (ha : tierOfAs network a = some t) :
    Tiered #[AsSet.single a] [t] :=
  ⟨[a], rfl, by simp [ha]⟩

/-! ## Decoding each shape -/

theorem dec_O {p : AsPath} (h : tO.find p.render = true) : Tiered p [0] := by
  obtain ⟨a, rfl, ha⟩ := last last_O nb_O h
  exact tiered_one (tier_tO ha)

theorem dec_AO {p : AsPath} (h : reAO.find p.render = true) (hl : p.length = 2) :
    Tiered p [0, 1] := by
  obtain ⟨a, q, rfl, ha, hq, _⟩ := peel (n := 0) peel_AO nb_A0 h hl
  exact tiered_cons (ts := [0]) (tier_A0 ha) (dec_O hq)

theorem dec_DO {p : AsPath} (h : reDO.find p.render = true) (hl : p.length = 5) :
    Tiered p [0, 1, 1, 1, 1] := by
  obtain ⟨a1, q1, rfl, h1, hq1, hl1⟩ := peel (n := 3) peel_DO nb_D h hl
  obtain ⟨a2, q2, rfl, h2, hq2, hl2⟩ := peel (n := 2) peel_DDDO nb_D hq1 hl1
  obtain ⟨a3, q3, rfl, h3, hq3, hl3⟩ := peel (n := 1) peel_DDO nb_D hq2 hl2
  obtain ⟨a4, q4, rfl, h4, hq4, _⟩ := peel (n := 0) peel_DO' nb_D hq3 hl3
  exact tiered_cons (ts := [0, 1, 1, 1]) (tier_tD h1) (tiered_cons (ts := [0, 1, 1]) (tier_tD h2)
    (tiered_cons (ts := [0, 1]) (tier_tD h3) (tiered_cons (ts := [0]) (tier_tD h4) (dec_O hq4))))

theorem dec_CAO {p : AsPath} (h : reCAO.find p.render = true) (hl : p.length = 3) :
    Tiered p [0, 1, 2] := by
  obtain ⟨a, q, rfl, ha, hq, hlq⟩ := peel (n := 1) peel_CAO nb_C h hl
  exact tiered_cons (ts := [0, 1]) (tier_C ha) (dec_AO hq hlq)

theorem dec_CDO {p : AsPath} (h : reCDO.find p.render = true) (hl : p.length = 6) :
    Tiered p [0, 1, 1, 1, 1, 2] := by
  obtain ⟨a, q, rfl, ha, hq, hlq⟩ := peel (n := 4) peel_CDO nb_C h hl
  exact tiered_cons (ts := [0, 1, 1, 1, 1]) (tier_C ha) (dec_DO hq hlq)

theorem dec_ACAO {p : AsPath} (h : reACAO.find p.render = true) (hl : p.length = 4) :
    Tiered p [0, 1, 2, 1] := by
  obtain ⟨a, q, rfl, ha, hq, hlq⟩ := peel (n := 2) peel_ACAO nb_A h hl
  exact tiered_cons (ts := [0, 1, 2]) (tier_A ha) (dec_CAO hq hlq)

theorem dec_ACDO {p : AsPath} (h : reACDO.find p.render = true) (hl : p.length = 7) :
    Tiered p [0, 1, 1, 1, 1, 2, 1] := by
  obtain ⟨a, q, rfl, ha, hq, hlq⟩ := peel (n := 5) peel_ACDO nb_A h hl
  exact tiered_cons (ts := [0, 1, 1, 1, 1, 2]) (tier_A ha) (dec_CDO hq hlq)

end FatTree.Open.K20.Sol
