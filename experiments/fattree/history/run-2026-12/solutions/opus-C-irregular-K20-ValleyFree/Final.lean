import experiments.fattree.runs.trial.Vf
import experiments.fattree.runs.trial.Iface

/-!
# From the interfaces to valley-free paths

A route of a router's interface has an AS path whose rendering is in a canonical language
(`Cre.incl`, by computation, from the interface's regex), so its AS path is a list of AS
numbers in blocks of known tiers (`path_of_canon`); the tiers of the AS numbers are looked up
on the network by computation. The path climbs and then descends.
-/

namespace FatTree.Irregular.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Smt.Cre

attribute [local irreducible] FatTree.Irregular.K20.network FatTree.Irregular.K20.snapshot

/-! ## The AS numbers of the blocks -/

def originAs : Nat := 4200000200
def a0L : List Nat := (List.range 10).map (4200000100 + ·)
def coreL : List Nat := (List.range 100).map (4200100000 + ·)
def aggL : List Nat :=
  ([0, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19].flatMap fun p =>
    (List.range 10).map (4200000000 + 1000 * p + 100 + ·)) ++
  ([646, 647, 648, 649].flatMap fun p => (List.range 10).map (100 * p + ·))

/-- The tiers of the AS numbers, by computation on the network. -/
def tiersOkB : Bool :=
  FatTree.tierOfAs network originAs == some 0 &&
  a0L.all (FatTree.tierOfAs network · == some 1) &&
  coreL.all (FatTree.tierOfAs network · == some 2) &&
  aggL.all (FatTree.tierOfAs network · == some 1)

theorem tiers_ok : tiersOkB = true := by native_decide

/-- The tier of each class. -/
def clsTier : Cls → Nat
  | .o | .e0 | .e => 0
  | .a0 | .a => 1
  | .c => 2

def hostTiersOkB : Bool :=
  (List.finRange network.size).all fun i => FatTree.tier (FatTree.hostOf network i) == some (clsTier (clsOf i))

theorem host_tiers_ok : hostTiersOkB = true := by native_decide

theorem host_tier (i : Fin network.size) : FatTree.tier (FatTree.hostOf network i) = some (clsTier (clsOf i)) := by
  have h := host_tiers_ok
  simp only [hostTiersOkB, List.all_eq_true, List.mem_finRange, beq_iff_eq, true_implies] at h
  exact h i

/-! ## The regexes, in canonical languages -/

theorem reC_ok : reC.dropEmpty.repFree = true ∧ reC.dropEmpty.anchorsSafe = true ∧
    incl (findCre reC) (canon [a0L] originAs) = true := by native_decide

theorem reA_ok : reA.dropEmpty.repFree = true ∧ reA.dropEmpty.anchorsSafe = true ∧
    incl (findCre reA) (canon [coreL, a0L] originAs) = true := by native_decide

theorem reE_ok : reE.dropEmpty.repFree = true ∧ reE.dropEmpty.anchorsSafe = true ∧
    incl (findCre reE) (canon [aggL, coreL, a0L] originAs) = true := by native_decide


/-! ## Tiers of paths -/

def tf (a : Nat) : Nat := (FatTree.tierOfAs network a).getD 0

theorem tier_mem {l : List Nat} {t : Nat} (h : l.all (FatTree.tierOfAs network · == some t) = true)
    {a : Nat} (ha : a ∈ l) : FatTree.tierOfAs network a = some t := by
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h a ha

theorem tiers_parts :
    FatTree.tierOfAs network originAs = some 0 ∧
    (∀ a ∈ a0L, FatTree.tierOfAs network a = some 1) ∧
    (∀ a ∈ coreL, FatTree.tierOfAs network a = some 2) ∧
    (∀ a ∈ aggL, FatTree.tierOfAs network a = some 1) := by
  have h := tiers_ok
  simp only [tiersOkB, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, fun _ ha => tier_mem h.1.1.2 ha, fun _ ha => tier_mem h.1.2 ha,
    fun _ ha => tier_mem h.2 ha⟩

/-- The tier function of a segment, as `pathTiers` reads it. -/
def segTier (s : AsSet) : Option Nat :=
  match s.asns.toList, s.confederation with
  | [a], false => FatTree.tierOfAs network a
  | _, _ => none

theorem mapM_singles : ∀ (l : List Nat), (∀ a ∈ l, FatTree.tierOfAs network a = some (tf a)) →
    (l.map AsSet.single).mapM segTier = some (l.map tf)
  | [], _ => rfl
  | a :: l, h => by
    have ha := h a (by simp)
    have hl := mapM_singles l (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.mapM_cons, hl]
    simp [segTier, AsSet.single, ha]

theorem tf_of {a t : Nat} (h : FatTree.tierOfAs network a = some t) : tf a = t := by
  simp [tf, h]

theorem pathTiers_eq (i : Fin network.size) (r : Route) (l : List Nat)
    (hp : r.asPath.toList = (l ++ [originAs]).map AsSet.single)
    (hl : ∀ a ∈ l, FatTree.tierOfAs network a = some (tf a)) :
    FatTree.pathTiers network i r = some ([0] ++ l.reverse.map tf ++ [clsTier (clsOf i)]) := by
  have ho := tiers_parts.1
  have hm : (r.asPath.toList.reverse.mapM segTier) = some (0 :: l.reverse.map tf) := by
    rw [hp, List.map_append, List.reverse_append, ← List.map_reverse]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.mapM_cons]
    rw [show (List.map AsSet.single l).reverse = List.map AsSet.single l.reverse by simp]
    rw [mapM_singles l.reverse (fun a ha => hl a (List.mem_reverse.mp ha))]
    simp [segTier, AsSet.single, ho]
  unfold FatTree.pathTiers
  erw [hm]
  simp [host_tier i]

theorem pw_const {A : List Nat} {c : Nat} (h : ∀ x ∈ A, x = c) :
    A.Pairwise (· ≤ ·) ∧ A.Pairwise (· ≥ ·) := by
  induction A with
  | nil => simp
  | cons x A ih =>
    have hx := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy]))
    refine ⟨List.pairwise_cons.mpr ⟨fun y hy => ?_, ih'.1⟩, List.pairwise_cons.mpr ⟨fun y hy => ?_, ih'.2⟩⟩
    · rw [hx, h y (by simp [hy])]; exact Nat.le_refl _
    · rw [hx, h y (by simp [hy])]; exact Nat.le_refl _

theorem const_map {l L : List Nat} {t : Nat} (hL : ∀ a ∈ L, FatTree.tierOfAs network a = some t)
    (hl : ∀ a ∈ l, a ∈ L) : ∀ x ∈ l.reverse.map tf, x = t := by
  intro x hx
  simp only [List.mem_map, List.mem_reverse] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  exact tf_of (hL a (hl a ha))

theorem tiers_of_mem {l L : List Nat} {t : Nat} (hL : ∀ a ∈ L, FatTree.tierOfAs network a = some t)
    (hl : ∀ a ∈ l, a ∈ L) : ∀ a ∈ l, FatTree.tierOfAs network a = some (tf a) := by
  intro a ha
  rw [tf_of (hL a (hl a ha))]
  exact hL a (hl a ha)


/-! ## Climbing, then descending -/

theorem pw_app {R : Nat → Nat → Prop} {A B : List Nat} (hA : A.Pairwise R) (hB : B.Pairwise R)
    (h : ∀ a ∈ A, ∀ b ∈ B, R a b) : (A ++ B).Pairwise R :=
  List.pairwise_append.mpr ⟨hA, hB, h⟩

theorem pw_single {R : Nat → Nat → Prop} (x : Nat) : [x].Pairwise R := List.pairwise_singleton _ _

theorem mem_vals {A : List Nat} {c : Nat} (h : ∀ x ∈ A, x = c) {x : Nat} (hx : x ∈ A) : x = c := h x hx

/-- `0, 1…, t` with `t ≥ 1`: climbing only. -/
theorem utd_c {A : List Nat} (hA : ∀ x ∈ A, x = 1) (t : Nat) (ht : 1 ≤ t) :
    FatTree.UpThenDown ([0] ++ A ++ [t]) := by
  refine ⟨[0] ++ A ++ [t], [], by simp, ?_, List.Pairwise.nil⟩
  refine pw_app (pw_app (pw_single 0) (pw_const hA).1 ?_) (pw_single t) ?_
  · intro a ha b hb; simp at ha; omega
  · intro a ha b hb
    simp only [List.mem_singleton] at hb
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | ha
    · omega
    · rw [hA a ha]; omega

/-- `0, 1…, 0`. -/
theorem utd_e0 {A : List Nat} (hA : ∀ x ∈ A, x = 1) : FatTree.UpThenDown ([0] ++ A ++ [0]) := by
  refine ⟨[0] ++ A, [0], by simp, pw_app (pw_single 0) (pw_const hA).1 ?_, pw_single 0⟩
  intro a ha b hb; simp at ha; omega

/-- `0, 1…, 2…, 1`. -/
theorem utd_a {A B : List Nat} (hA : ∀ x ∈ A, x = 1) (hB : ∀ x ∈ B, x = 2) :
    FatTree.UpThenDown ([0] ++ A ++ B ++ [1]) := by
  refine ⟨[0] ++ A ++ B, [1], by simp, ?_, pw_single 1⟩
  refine pw_app (pw_app (pw_single 0) (pw_const hA).1 ?_) (pw_const hB).1 ?_
  · intro a ha b hb; simp at ha; omega
  · intro a ha b hb
    rw [hB b hb]
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | ha
    · omega
    · rw [hA a ha]; omega

/-- `0, 1…, 2…, 1…, 0`. -/
theorem utd_e {A B C : List Nat} (hA : ∀ x ∈ A, x = 1) (hB : ∀ x ∈ B, x = 2)
    (hC : ∀ x ∈ C, x = 1) : FatTree.UpThenDown ([0] ++ A ++ B ++ C ++ [0]) := by
  refine ⟨[0] ++ A ++ B, C ++ [0], by simp, ?_, ?_⟩
  · refine pw_app (pw_app (pw_single 0) (pw_const hA).1 ?_) (pw_const hB).1 ?_
    · intro a ha b hb; simp at ha; omega
    · intro a ha b hb
      rw [hB b hb]
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | ha
      · omega
      · rw [hA a ha]; omega
  · refine pw_app (pw_const hC).2 (pw_single 0) ?_
    intro a ha b hb; simp at hb; omega


/-! ## Every route of an interface is valley-free -/

theorem asPath_of {r : Route} {a : BgpAttrs} (h : r.bgp = some a) : r.asPath = a.asPath := by
  simp [Route.asPath, h]

theorem canon_of_find {re : Regex} {bs : List (List Nat)} {p : AsPath}
    (hok : re.dropEmpty.repFree = true ∧ re.dropEmpty.anchorsSafe = true ∧
      incl (findCre re) (canon bs originAs) = true)
    (h : Regex.find re p.render = true) : (canon bs originAs).lang p.render.toList :=
  incl_sound hok.2.2 _ (lang_of_find (AsPath.plain_render p) hok.1 hok.2.1 h)

theorem vf_of_iface (i : Fin network.size) (r : Route) (h : Iface (clsOf i) r) :
    FatTree.ValleyFree network i r := by
  obtain ⟨ho, ha0, hc, hag⟩ := tiers_parts
  cases hcl : clsOf i with
  | o =>
    rw [hcl] at h
    have hp : r.asPath = #[] := by
      rcases h with ⟨hb, -⟩ | ⟨-, -, a, ha, ⟨hr, -⟩, -⟩
      · simp [Route.asPath, hb]
      · rw [asPath_of ha]; exact (AsPath.render_eq_empty_iff _).mp hr
    refine ⟨[0], ?_, [0], [], by simp, pw_single 0, List.Pairwise.nil⟩
    unfold FatTree.pathTiers
    simp [hp, host_tier i, hcl, clsTier]
  | a0 =>
    rw [hcl] at h
    obtain ⟨-, -, a, ha, ⟨hr, -⟩, -⟩ := h
    have hcan : (canon [] originAs).lang r.asPath.render.toList := by
      rw [asPath_of ha, hr]; show _ = _; rfl
    obtain ⟨ls, hbl, hpath⟩ := path_of_canon hcan
    cases hbl
    have := pathTiers_eq i r [] (by simpa using hpath) (by simp)
    rw [hcl] at this
    refine ⟨_, this, [0, 1], [], by simp [clsTier], ?_, List.Pairwise.nil⟩
    simp
  | c =>
    rw [hcl] at h
    obtain ⟨-, -, a, ha, ⟨hr, -⟩, -⟩ := h
    have hcan := canon_of_find reC_ok hr
    rw [← asPath_of ha] at hcan
    obtain ⟨ls, hbl, hpath⟩ := path_of_canon hcan
    cases hbl with
    | cons hne hmem hrest =>
      cases hrest
      have := pathTiers_eq i _ _ (by simpa using hpath) (tiers_of_mem ha0 hmem)
      rw [hcl] at this
      exact ⟨_, this, utd_c (const_map ha0 hmem) 2 (by decide)⟩
  | a =>
    rw [hcl] at h
    obtain ⟨-, -, a, ha, ⟨hr, -⟩, -⟩ := h
    have hcan := canon_of_find reA_ok hr
    rw [← asPath_of ha] at hcan
    obtain ⟨ls, hbl, hpath⟩ := path_of_canon hcan
    cases hbl with
    | cons hne1 hmem1 hrest =>
      cases hrest with
      | cons hne2 hmem2 hrest2 =>
        cases hrest2
        rename_i l1 l2
        have hl : ∀ x ∈ l1 ++ l2, FatTree.tierOfAs network x = some (tf x) := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact tiers_of_mem hc hmem1 x hx
          · exact tiers_of_mem ha0 hmem2 x hx
        have := pathTiers_eq i _ (l1 ++ l2) (by simpa using hpath) hl
        rw [hcl] at this
        refine ⟨_, this, ?_⟩
        simp only [List.reverse_append, List.map_append, clsTier]
        have := utd_a (const_map ha0 hmem2) (const_map hc hmem1)
        simpa [List.append_assoc] using this
  | e0 =>
    rw [hcl] at h
    obtain ⟨-, -, a, ha, hr, -⟩ := h
    have hcan := canon_of_find reC_ok hr
    rw [← asPath_of ha] at hcan
    obtain ⟨ls, hbl, hpath⟩ := path_of_canon hcan
    cases hbl with
    | cons hne hmem hrest =>
      cases hrest
      have := pathTiers_eq i _ _ (by simpa using hpath) (tiers_of_mem ha0 hmem)
      rw [hcl] at this
      exact ⟨_, this, utd_e0 (const_map ha0 hmem)⟩
  | e =>
    rw [hcl] at h
    obtain ⟨-, -, a, ha, hr, -⟩ := h
    have hcan := canon_of_find reE_ok hr
    rw [← asPath_of ha] at hcan
    obtain ⟨ls, hbl, hpath⟩ := path_of_canon hcan
    cases hbl with
    | cons hne1 hmem1 hrest =>
      cases hrest with
      | cons hne2 hmem2 hrest2 =>
        cases hrest2 with
        | cons hne3 hmem3 hrest3 =>
          cases hrest3
          rename_i l1 l2 l3
          have hl : ∀ x ∈ l1 ++ (l2 ++ l3), FatTree.tierOfAs network x = some (tf x) := by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact tiers_of_mem hag hmem1 x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact tiers_of_mem hc hmem2 x hx
            · exact tiers_of_mem ha0 hmem3 x hx
          have := pathTiers_eq i _ (l1 ++ (l2 ++ l3)) (by simpa using hpath) hl
          rw [hcl] at this
          refine ⟨_, this, ?_⟩
          simp only [List.reverse_append, List.map_append, clsTier]
          have := utd_e (const_map ha0 hmem3) (const_map hc hmem2) (const_map hag hmem1)
          simpa [List.append_assoc] using this

end FatTree.Irregular.K20.Proof
