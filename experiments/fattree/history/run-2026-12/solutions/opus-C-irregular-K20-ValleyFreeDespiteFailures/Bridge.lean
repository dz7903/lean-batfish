import experiments.fattree.runs.trial.Defs

/-!
# Valley-free paths from the interfaces

The interface of a role finds the rendering of a route's AS path with a regex (`re1` ... `re5`).
Its language is included in a union of *shapes* (`shapesCre`, checked by `Cre.incl`): a shape is
a list of positions, each one of a few sets of ASes of the same tier, separated by spaces. A
rendering of that form is the rendering of an AS path of one AS per segment, from those sets
(`render_parse`), so the tiers along the path are those of the shape, which climb and then
descend (checked by computation).
-/

namespace FatTree.Irregular.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Irregular.K20.network FatTree.Irregular.K20.snapshot

/-! ## Shapes -/

/-- The sets of ASes: 0 `edge0_0`, 1 the aggregation routers of pod 0, 2 the cores, `10 + p`
the aggregation routers of pod `p`. -/
def kindAses : Nat → List Nat
  | 0 => [4200000200]
  | 1 => asesOf 2
  | 2 => asesOf 3
  | k => asesOfPod (k - 10)

/-- The tier of the ASes of a set. -/
def kindTier : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 1

/-- The sets of ASes the shapes use. -/
def kinds : List Nat := [0, 1, 2] ++ (List.range 19).map (· + 11)

def rep (k n : Nat) : List Nat := List.replicate n k

/-- The shapes of the paths at a role, from the neighbor to the origin. -/
def shapes : Nat → List (List Nat)
  | 1 => [1, 2, 3, 4].map fun n => rep 1 n ++ [0]
  | 2 => [[0]]
  | 3 => [1, 2, 3, 4].map fun n => rep 1 n ++ [0]
  | 4 => [1, 2, 3, 4].map fun n => [2] ++ rep 1 n ++ [0]
  | k => ([1, 2, 3].flatMap fun m => [1, 2, 3, 4].map fun n => rep k m ++ [2] ++ rep 1 n ++ [0])

/-- The words of a set of ASes. -/
def wordsCre (l : List Nat) : Cre :=
  l.foldr (fun a acc => .union (.word ((toString a).toList.map Char.toNat)) acc) .none

/-- The renderings of a shape. -/
def seqCre : List Nat → Cre
  | [] => .none
  | [k] => wordsCre (kindAses k)
  | k :: ks => .concat (wordsCre (kindAses k)) (.concat (.word [32]) (seqCre ks))

def shapesCre (l : List (List Nat)) : Cre := l.foldr (fun s acc => .union (seqCre s) acc) .none

/-- The regex of a role. -/
def reOf : Nat → Regex
  | 1 => re1
  | 2 => re2
  | 3 => re3
  | 4 => re4
  | k => re5 (k - 10)

/-- The tier of a role. -/
def roleTier : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | _ => 0

/-- A list of tiers climbs and then descends, by computation. -/
def utd (l : List Nat) : Bool :=
  (List.range (l.length + 1)).any fun k =>
    decide ((l.take k).Pairwise (· ≤ ·)) && decide ((l.drop k).Pairwise (· ≥ ·))

theorem upThenDown_of_utd {l : List Nat} (h : utd l = true) : FatTree.UpThenDown l := by
  simp only [utd, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

/-- What is checked by computation about the regex of a role: it has no repetition, its anchors
are apart, its language is within its shapes, and the tiers of each shape, followed by the
role's own, climb and then descend. -/
def roleCheck (k : Nat) : Bool :=
  (reOf k).dropEmpty.repFree && (reOf k).dropEmpty.anchorsSafe &&
  Cre.incl (findCre (reOf k)) (shapesCre (shapes k)) &&
  (shapes k).all fun s => s.all kinds.contains && utd ((s.map kindTier).reverse ++ [roleTier k])

/-- The ASes of each set are of its tier. -/
def kindCheck : Bool :=
  kinds.all fun k => (kindAses k).all fun a => FatTree.tierOfAs network a == some (kindTier k)

/-- Each router's tier is its role's. -/
def routerTierCheck : Bool :=
  (List.range network.size).all fun i =>
    FatTree.tier network.routers[i]!.config.hostname == some (roleTier (role i)) && roles.contains (role i)

def bridgeChecks : Bool := roles.all (fun k => k == 0 || roleCheck k) && kindCheck && routerTierCheck

theorem bridgeChecks_ok : bridgeChecks = true := by native_decide

/-! ## Languages -/

/-- The ASes `as` stand at the positions of shape `s`. -/
def Fits (as s : List Nat) : Prop := as.length = s.length ∧ ∀ x ∈ as.zip s, x.1 ∈ kindAses x.2

theorem lang_wordsCre {l : List Nat} {w : List Char} (h : (wordsCre l).lang w) :
    ∃ a ∈ l, w = (toString a).toList := by
  induction l with
  | nil => exact h.elim
  | cons a l ih =>
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self .., Cre.map_toNat_inj.mp h⟩
    · obtain ⟨b, hb, rfl⟩ := ih h
      exact ⟨b, List.mem_cons_of_mem _ hb, rfl⟩

theorem lang_seqCre : ∀ {s : List Nat} {w : List Char}, (seqCre s).lang w →
    ∃ as : List Nat, Fits as s ∧ w = [' '].intercalate (as.map fun a => (toString a).toList)
  | [], _, h => h.elim
  | [k], w, h => by
    obtain ⟨a, ha, rfl⟩ := lang_wordsCre h
    exact ⟨[a], ⟨rfl, by simpa using ha⟩, by simp⟩
  | k :: k' :: ks, w, h => by
    obtain ⟨u, v, rfl, hu, v1, v2, rfl, hsp, hv2⟩ := h
    obtain ⟨a, ha, rfl⟩ := lang_wordsCre hu
    have hsp : v1 = [' '] := Cre.map_toNat_inj.mp hsp
    subst hsp
    obtain ⟨as, ⟨hlen, has⟩, rfl⟩ := lang_seqCre hv2
    refine ⟨a :: as, ⟨by simp [hlen], ?_⟩, ?_⟩
    · intro x hx
      simp only [List.zip_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ha
      · exact has x hx
    · cases as with
      | nil => simp at hlen
      | cons b bs => simp [List.intercalate_cons_cons]

theorem lang_shapesCre {l : List (List Nat)} {w : List Char} (h : (shapesCre l).lang w) :
    ∃ s ∈ l, (seqCre s).lang w := by
  induction l with
  | nil => exact h.elim
  | cons s l ih =>
    rcases h with h | h
    · exact ⟨s, List.mem_cons_self .., h⟩
    · obtain ⟨t, ht, h⟩ := ih h
      exact ⟨t, List.mem_cons_of_mem _ ht, h⟩

/-! ## Parsing a rendering -/

theorem digits_repr (a : Nat) : ∀ c ∈ (toString a).toList, c.isDigit = true := by
  intro c hc
  rw [show toString a = a.repr from rfl, Nat.toList_repr] at hc
  exact Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) hc

theorem repr_ne_nil (a : Nat) : (toString a).toList ≠ [] := by
  intro h
  have : toString a = "" := String.toList_inj.mp (by simpa using h)
  exact Nat.repr_ne_empty this

theorem mem_intercalate {c : Char} {sep : List Char} :
    ∀ {l : List (List Char)}, c ∈ sep.intercalate l → c ∈ sep ∨ ∃ x ∈ l, c ∈ x
  | [], h => by simp at h
  | [a], h => Or.inr ⟨a, by simp, by simpa using h⟩
  | a :: b :: l, h => by
    rw [List.intercalate_cons_cons] at h
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    · exact Or.inr ⟨a, by simp, h⟩
    · exact Or.inl h
    · rcases mem_intercalate h with h | ⟨x, hx, hcx⟩
      · exact Or.inl h
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hcx⟩

/-- Lists separated by a character they do not contain are told apart. -/
theorem intercalate_inj {c : Char} : ∀ {as bs : List (List Char)},
    (∀ x ∈ as, c ∉ x ∧ x ≠ []) → (∀ x ∈ bs, c ∉ x ∧ x ≠ []) →
    [c].intercalate as = [c].intercalate bs → as = bs
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, hb, h => by
    exfalso
    have hne := (hb b (List.mem_cons_self ..)).2
    cases bs with
    | nil => simp at h; exact hne h
    | cons b' bs => simp [List.intercalate_cons_cons] at h
  | a :: as, [], ha, _, h => by
    exfalso
    have hne := (ha a (List.mem_cons_self ..)).2
    cases as with
    | nil => simp at h; exact hne h
    | cons a' as => simp [List.intercalate_cons_cons] at h
  | a :: as, b :: bs, ha, hb, h => by
    have ha' := ha a (List.mem_cons_self ..)
    have hb' := hb b (List.mem_cons_self ..)
    have hrest_a : ∀ x ∈ as, c ∉ x ∧ x ≠ [] := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    have hrest_b : ∀ x ∈ bs, c ∉ x ∧ x ≠ [] := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    -- The first words: what comes before the first `c`.
    have key : ∀ (x y u v : List Char), c ∉ x → c ∉ y →
        x ++ (if u = [] then [] else c :: u) = y ++ (if v = [] then [] else c :: v) →
        x = y ∧ u = v := by
      intro x y u v hx hy hxy
      induction x generalizing y with
      | nil =>
        cases y with
        | nil =>
          refine ⟨rfl, ?_⟩
          by_cases hu : u = [] <;> by_cases hv : v = [] <;> simp_all
        | cons d y =>
          exfalso
          by_cases hu : u = []
          · simp [hu] at hxy
          · simp only [List.nil_append, hu, ↓reduceIte, List.cons_append, List.cons.injEq] at hxy
            exact hy (by rw [← hxy.1]; exact List.mem_cons_self ..)
      | cons d x ih =>
        cases y with
        | nil =>
          exfalso
          by_cases hv : v = []
          · simp [hv] at hxy
          · simp only [List.nil_append, hv, ↓reduceIte, List.cons_append, List.cons.injEq] at hxy
            exact hx (by rw [hxy.1]; exact List.mem_cons_self ..)
        | cons e y =>
          simp only [List.cons_append, List.cons.injEq] at hxy
          obtain ⟨rfl, hxy⟩ := hxy
          have := ih y (fun h => hx (List.mem_cons_of_mem _ h)) (fun h => hy (List.mem_cons_of_mem _ h)) hxy
          exact ⟨by rw [this.1], this.2⟩
    have hform : ∀ (a : List Char) (as : List (List Char)), (∀ x ∈ as, x ≠ []) →
        [c].intercalate (a :: as) =
          a ++ (if [c].intercalate as = [] then [] else c :: [c].intercalate as) := by
      intro a as hne
      cases as with
      | nil => simp
      | cons a' as =>
        have : [c].intercalate (a' :: as) ≠ [] := by
          cases as with
          | nil => simpa using hne a' (List.mem_cons_self ..)
          | cons a'' as =>
            simp only [List.intercalate_cons_cons, ne_eq, List.append_eq_nil_iff]
            exact fun h => hne a' (List.mem_cons_self ..) h.1.1
        simp [List.intercalate_cons_cons, this]
    rw [hform a as (fun x hx => (hrest_a x hx).2), hform b bs (fun x hx => (hrest_b x hx).2)] at h
    obtain ⟨rfl, hr⟩ := key _ _ _ _ ha'.1 hb'.1 h
    rw [intercalate_inj hrest_a hrest_b hr]

/-- A segment of an AS path that renders as a number is that one AS. -/
theorem seg_of_toString {s : AsSet} {a : Nat} (h : s.toString.toList = (toString a).toList) :
    s.asns.toList = [a] ∧ s.confederation = false := by
  have hd := digits_repr a
  have hne := repr_ne_nil a
  obtain ⟨d, ds, hds⟩ := List.exists_cons_of_ne_nil hne
  have hdig := hd d (by rw [hds]; exact List.mem_cons_self ..)
  unfold AsSet.toString at h
  split at h
  · rename_i hc hsz
    obtain ⟨⟨l⟩, conf⟩ := s
    simp only at hc hsz ⊢
    match l, hsz with
    | [b], _ =>
      simp only [List.map_cons, List.map_nil, String.intercalate_singleton] at h
      have : toString b = toString a := String.toList_inj.mp h
      exact ⟨by simp [Nat.repr_inj.mp this], hc⟩
  all_goals
    exfalso
    rw [hds] at h
    simp only [String.toList_append] at h
    have h1 := congrArg List.head? h
    simp at h1
    rw [← h1] at hdig
    revert hdig
    decide

/-- The characters of a segment's rendering are no spaces. -/
theorem seg_no_space (s : AsSet) : ' ' ∉ s.toString.toList := by
  have hbody : ' ' ∉ (",".intercalate (s.asns.toList.map toString)).toList := by
    intro hx
    rw [String.toList_intercalate] at hx
    rcases mem_intercalate hx with h | ⟨x, hx, hcx⟩
    · revert h; decide
    · simp only [List.map_map, List.mem_map, Function.comp] at hx
      obtain ⟨a, _, rfl⟩ := hx
      have := digits_repr a _ hcx
      revert this; decide
  unfold AsSet.toString
  split
  · exact hbody
  all_goals
    simp only [String.toList_append, List.mem_append, not_or]
    exact ⟨⟨by decide, hbody⟩, by decide⟩

/-- A rendering of the form of a shape is the rendering of the path of its ASes. -/
theorem render_parse {p : AsPath} {as : List Nat}
    (h : p.render.toList = [' '].intercalate (as.map fun a => (toString a).toList)) :
    p.toList.map (fun s => (s.asns.toList, s.confederation)) = as.map fun a => ([a], false) := by
  have hr : p.render.toList = [' '].intercalate (p.toList.map fun s => s.toString.toList) := by
    simp only [AsPath.render, String.toList_intercalate, List.map_map]
    rfl
  rw [hr] at h
  have heq := intercalate_inj
    (fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨s, _, rfl⟩ := hx
      exact ⟨seg_no_space s, fun h => AsSet.toString_ne_empty s (String.toList_inj.mp (by simpa using h))⟩)
    (fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨a, _, rfl⟩ := hx
      exact ⟨fun h => by have := digits_repr a _ h; revert this; decide, repr_ne_nil a⟩) h
  clear h hr
  generalize p.toList = l at heq ⊢
  induction l generalizing as with
  | nil => cases as <;> simp_all
  | cons s l ih =>
    cases as with
    | nil => simp at heq
    | cons a as =>
      simp only [List.map_cons, List.cons.injEq] at heq ⊢
      obtain ⟨h1, h2⟩ := seg_of_toString heq.1
      exact ⟨by rw [h1, h2], ih heq.2⟩

/-! ## Valley-free -/

/-- The tier of an AS segment, as `pathTiers` reads it. -/
def segTier (x : List Nat × Bool) : Option Nat :=
  match x.1, x.2 with
  | [a], false => FatTree.tierOfAs network a
  | _, _ => none

theorem mapM_fits : ∀ {as s : List Nat}, Fits as s →
    (∀ k a, a ∈ kindAses k → k ∈ kinds → FatTree.tierOfAs network a = some (kindTier k)) →
    (∀ k ∈ s, k ∈ kinds) →
    (as.map fun a => ([a], false)).reverse.mapM segTier = some (s.map kindTier).reverse
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp [Fits] at h
  | _ :: _, [], h, _, _ => by simp [Fits] at h
  | a :: as, k :: s, ⟨hlen, hz⟩, ht, hk => by
    have h1 : Fits as s := ⟨by simpa using hlen, fun x hx => hz x (by simp [hx])⟩
    have ih := mapM_fits h1 ht (fun k hk' => hk k (List.mem_cons_of_mem _ hk'))
    have ha : a ∈ kindAses k := hz (a, k) (by simp)
    simp only [List.map_cons, List.reverse_cons, List.mapM_append, ih]
    simp [segTier, ht k a ha (hk k (List.mem_cons_self ..))]

/-- The tiers of a path of `edge0_0`'s routes: just `edge0_0`'s. -/
theorem vf_nil (i : Fin network.size) (r : Route) (hp : r.asPath = #[])
    (ht : FatTree.tier (FatTree.hostOf network i) = some 0) : FatTree.ValleyFree network i r := by
  refine ⟨[0], ?_, [0], [], by simp, by simp, by simp⟩
  simp [FatTree.pathTiers, hp, ht]

theorem segTier_eq : (fun s : AsSet => match s.asns.toList, s.confederation with
    | [a], false => FatTree.tierOfAs network a
    | _, _ => none) = segTier ∘ (fun s => (s.asns.toList, s.confederation)) := by
  funext s; rfl

theorem vf_of_find {k : Nat} (hk : roleCheck k = true)
    (hkind : ∀ k a, a ∈ kindAses k → k ∈ kinds → FatTree.tierOfAs network a = some (kindTier k))
    (i : Fin network.size) (ht : FatTree.tier (FatTree.hostOf network i) = some (roleTier k))
    (r : Route) (a : BgpAttrs) (hrb : r.bgp = some a)
    (hf : (reOf k).find a.asPath.render = true) : FatTree.ValleyFree network i r := by
  simp only [roleCheck, Bool.and_eq_true, List.all_eq_true] at hk
  obtain ⟨⟨⟨hrep, hsafe⟩, hincl⟩, hshapes⟩ := hk
  have hl := lang_of_find (AsPath.plain_render _) hrep hsafe hf
  obtain ⟨s, hs, hls⟩ := lang_shapesCre (Cre.incl_sound hincl _ hl)
  obtain ⟨as, hfits, hw⟩ := lang_seqCre hls
  have hparse := render_parse hw
  have hsh := hshapes s hs
  try simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hsh
  refine ⟨(s.map kindTier).reverse ++ [roleTier k], ?_, upThenDown_of_utd hsh.2⟩
  have hp : r.asPath = a.asPath := by simp [Route.asPath, hrb]
  have key : ∀ (f : AsSet → Option Nat), (∀ s, f s = segTier (s.asns.toList, s.confederation)) →
      ∀ l : List AsSet, l.mapM f = (l.map fun s => (s.asns.toList, s.confederation)).mapM segTier := by
    intro f hf l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.mapM_cons, List.map_cons, ih, hf]
  simp only [FatTree.pathTiers, hp]
  rw [key _ ?_ _, List.map_reverse, hparse, mapM_fits hfits hkind (fun k hk => by simpa using hsh.1 k hk)]
  · simp [ht]
  · intro s; rfl

set_option maxHeartbeats 4000000 in
theorem vf_of_iface (i : Fin network.size) (r : Route) (hr : Iface (role i) r) :
    FatTree.ValleyFree network i r := by
  have hb := bridgeChecks_ok
  simp only [bridgeChecks, Bool.and_eq_true] at hb
  obtain ⟨⟨hroles, hkinds⟩, htiers⟩ := hb
  have hkind : ∀ k a, a ∈ kindAses k → k ∈ kinds →
      FatTree.tierOfAs network a = some (kindTier k) := by
    intro k a ha hk
    simp only [kindCheck, List.all_eq_true, beq_iff_eq] at hkinds
    exact hkinds k hk a ha
  simp only [routerTierCheck, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem] at htiers
  have hti := htiers i i.isLt
  rw [getElem!_pos network.routers i.val i.isLt] at hti
  obtain ⟨ht, hrl⟩ := hti
  have ht' : FatTree.tier (FatTree.hostOf network i) = some (roleTier (role i)) := ht
  have hrole : ∀ k ∈ roles, k ≠ 0 → roleCheck k = true := by
    intro k hk h0
    simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hroles
    exact (hroles k hk).resolve_left h0
  generalize hk : role i = k at hr ht' hrl
  rcases k with _ | k
  · refine vf_nil i r ?_ ht'
    rcases hr with ⟨_, hn, _⟩ | ⟨_, _, a, ha, he, _⟩
    · simp [Route.asPath, hn]
    · simp [Route.asPath, ha, (AsPath.render_eq_empty_iff _).mp he]
  · have hc := hrole (k + 1) hrl (by omega)
    rcases k with _ | _ | _ | _ | k
    · obtain ⟨_, _, a, ha, hf⟩ := hr
      exact vf_of_find hc hkind i ht' r a ha hf
    all_goals
      obtain ⟨_, _, a, ha, hf, _⟩ := hr
      exact vf_of_find hc hkind i ht' r a ha hf

end FatTree.Irregular.K20.Trial
