import experiments.fattree.runs.trial.Rx
import experiments.fattree.spec.Spec
import LeanBatfishLib.Lemmas.Policy.NoFailure

/-!
# What is known of the AS-path lists on the paths of the network

A path of the network is network ASes in front of an announced path of class `t` (`Shape`). The
regexes of the configurations are sorted by the class they recognize; those of other classes do
not match (`know_sound`), and AS-path lists are evaluated from that (`aspK_sound`).
-/

namespace Trial

open LeanBatfish Rx Company

def bS : String := "(,|\\{|\\}|^|$| )"

def s1a : String := bS ++ "64500" ++ bS ++ "(174|3257)" ++ bS
def s1b : String := bS ++ "64500" ++ bS ++ "174" ++ bS
def s1c : String := bS ++ "64500" ++ bS ++ "3257" ++ bS
def s1d : String := bS ++ "64500 (174|3257)( [0-9 ]*)?$"
def s2a : String := bS ++ "[0-9][0-9][0-9][0-9][0-9][0-9]+$"
def s2b : String := bS ++ "[1-9][0-9]*[0-9][0-9][0-9][0-9][0-9]$"
def s3a : String := bS ++ "2914" ++ bS ++ "6939" ++ bS
def s3b : String := bS ++ "6939" ++ bS ++ "2914" ++ bS
def s3c : String := "[^0-9](2914 6939|6939 2914)( |$)"
def s3d : String := bS ++ "(2914 6939|6939 2914)" ++ bS
def s4a : String := bS ++ "7018 ."
def s4b : String := bS ++ "7018" ++ bS ++ "[0-9]+" ++ bS
def s4c : String := bS ++ "7018( [0-9]+)+$"
def sD (k : Nat) : String := bS ++ String.join (List.replicate k "[0-9]") ++ "$"
def sI : String := bS ++ "42[0-9][0-9][0-9][0-9][0-9][0-9][0-9][0-9]" ++ bS
def sDot : String := ".*"
def sPlus : String := bS ++ "[0-9]+$"

theorem p1a : parsesTo s1a R1a = true := by native_decide
theorem p1b : parsesTo s1b R1b = true := by native_decide
theorem p1c : parsesTo s1c R1c = true := by native_decide
theorem p1d : parsesTo s1d R1d = true := by native_decide
theorem p2a : parsesTo s2a R2a = true := by native_decide
theorem p2b : parsesTo s2b R2b = true := by native_decide
theorem p3a : parsesTo s3a R3a = true := by native_decide
theorem p3b : parsesTo s3b R3b = true := by native_decide
theorem p3c : parsesTo s3c R3c = true := by native_decide
theorem p3d : parsesTo s3d R3d = true := by native_decide
theorem p4a : parsesTo s4a R4a = true := by native_decide
theorem p4b : parsesTo s4b R4b = true := by native_decide
theorem p4c : parsesTo s4c R4c = true := by native_decide
theorem pD1 : parsesTo (sD 1) (DR 1) = true := by native_decide
theorem pD2 : parsesTo (sD 2) (DR 2) = true := by native_decide
theorem pD3 : parsesTo (sD 3) (DR 3) = true := by native_decide
theorem pD4 : parsesTo (sD 4) (DR 4) = true := by native_decide
theorem pD5 : parsesTo (sD 5) (DR 5) = true := by native_decide
theorem pI : parsesTo sI RI = true := by native_decide
theorem pDot : parsesTo sDot Rdot = true := by native_decide
theorem pC1 : parsesTo (classRegex 1) C1R = true := by native_decide
theorem pC2 : parsesTo (classRegex 2) C2R = true := by native_decide
theorem pC3 : parsesTo (classRegex 3) C3R = true := by native_decide
theorem pC4 : parsesTo (classRegex 4) C4R = true := by native_decide

/-- The announced part of a path is of class `t`. -/
def ClassOk (t : Nat) (asns : List Nat) : Prop :=
  ∀ u, 1 ≤ u → u ≤ 4 →
    (regexFind (classRegex u) (AsPath.render ((64500 :: asns).map AsSet.single).toArray) = .ok true ↔ u = t)

/-- A path of the network: network ASes (written with a leading `4`) in front of an announced path. -/
def Shape (t : Nat) (wan : Bool) (path : AsPath) : Prop :=
  ∃ pre asns, path = ((pre ++ 64500 :: asns).map AsSet.single).toArray ∧
    (∀ a ∈ pre, (dg a)[0]? = some '4') ∧ (∀ a ∈ asns, a < 4200000000) ∧ ClassOk t asns ∧
    (wan = true → pre = [])

def cls1 : List String := [s1a, s1b, s1c, s1d]
def cls2 : List String := [s2a, s2b]
def cls3 : List String := [s3a, s3b, s3c, s3d]
def cls4 : List String := [s4a, s4b, s4c]
def digsL : List String := [sD 1, sD 2, sD 3, sD 4, sD 5]

def know (wan : Bool) (t : Nat) (ρ : String) : Option Bool :=
  if ρ == sDot then some true
  else if cls1.contains ρ then (if t == 1 then none else some false)
  else if cls2.contains ρ then (if t == 2 then none else some false)
  else if cls3.contains ρ then (if t == 3 then none else some false)
  else if cls4.contains ρ then (if t == 4 then none else some false)
  else if digsL.contains ρ then (if t == 2 then some false else none)
  else if wan && ρ == sI then some false
  else none

end Trial

namespace Trial

open LeanBatfish Rx Company

theorem shape_split {t : Nat} {wan : Bool} {path : AsPath} (h : Shape t wan path) :
    ∃ π w asns, (AsPath.render path).toList = π ++ w ∧ PiOk π ∧ WOk w ∧
      (AsPath.render ((64500 :: asns).map AsSet.single).toArray).toList = w ∧ ClassOk t asns ∧
      (∀ a ∈ asns, a < 4200000000) ∧ (wan = true → path = ((64500 :: asns).map AsSet.single).toArray) := by
  obtain ⟨pre, asns, rfl, hpre, hasns, hc, hw⟩ := h
  refine ⟨piOf (pre.map dg), _, asns, render_split pre asns, ?_, wOk_of asns, render_base asns, hc, hasns, ?_⟩
  · apply piOk_of
    intro t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact ⟨tokOk_dg a, hpre a ha⟩
  · intro hwan; rw [hw hwan]; rfl

theorem class_of {t : Nat} {asns : List Nat} (hc : ClassOk t asns) {u : Nat} (hu1 : 1 ≤ u) (hu4 : u ≤ 4)
    {R : Regex} (hp : parsesTo (classRegex u) R) (hf : R.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray) = true) :
    u = t := by
  have := regexFind_of hp (AsPath.render ((64500 :: asns).map AsSet.single).toArray)
  rw [hf] at this
  exact (hc u hu1 hu4).mp this

theorem find_false {ρ : String} {R : Regex} (hp : parsesTo ρ R) {s : String} (h : R.find s = true → False) :
    regexFind ρ s = .ok false := by
  rw [regexFind_of hp]
  cases e : R.find s
  · rfl
  · exact (h e).elim

theorem know_sound {wan : Bool} {t : Nat} {ρ : String} {b : Bool} (hk : know wan t ρ = some b)
    {path : AsPath} (hs : Shape t wan path) : regexFind ρ (AsPath.render path) = .ok b := by
  obtain ⟨π, w, asns, hsplit, hπ, hw, hbase, hc, hasns, hwan⟩ := shape_split hs
  have ha : Alpha (AsPath.render path).toList := by rw [hsplit]; exact alpha_app hπ hw
  have haw : Alpha (AsPath.render ((64500 :: asns).map AsSet.single).toArray).toList := by
    rw [hbase]; exact hw.alpha
  have c1 : Pos1 w → t = 1 := fun h =>
    (class_of hc (by omega) (by omega) pC1 ((find_C1 haw).mpr (by rw [hbase]; exact h))).symm
  have c2 : Pos2 w → t = 2 := fun h =>
    (class_of hc (by omega) (by omega) pC2 ((find_C2 haw).mpr (by rw [hbase]; exact h))).symm
  have c3 : Pos3 w → t = 3 := fun h =>
    (class_of hc (by omega) (by omega) pC3 ((find_C3 haw).mpr (by rw [hbase]; exact h))).symm
  have c4 : Pos4 w → t = 4 := fun h =>
    (class_of hc (by omega) (by omega) pC4 (find_C4.mpr (by rw [hbase]; exact h))).symm
  unfold know at hk
  split at hk
  · rename_i h; simp at h hk; subst h; subst hk; rw [regexFind_of pDot, find_Rdot]
  split at hk
  · rename_i h
    split at hk
    · cases hk
    · rename_i ht
      simp at hk; subst hk
      simp only [beq_iff_eq] at ht
      simp only [cls1, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact find_false p1a fun hf => ht (c1 ((pos1_split hπ hw).mp (hsplit ▸ find_R1a ha hf)))
      · exact find_false p1b fun hf => ht (c1 ((pos1_split hπ hw).mp (hsplit ▸ find_R1b ha hf)))
      · exact find_false p1c fun hf => ht (c1 ((pos1_split hπ hw).mp (hsplit ▸ find_R1c ha hf)))
      · exact find_false p1d fun hf => ht (c1 ((pos1_split hπ hw).mp (hsplit ▸ find_R1d ha hf)))
  split at hk
  · rename_i h
    split at hk
    · cases hk
    · rename_i ht
      simp at hk; subst hk
      simp only [beq_iff_eq] at ht
      simp only [cls2, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq] at h
      rcases h with rfl | rfl
      · exact find_false p2a fun hf => ht (c2 (posX2_split hπ hw (hsplit ▸ find_R2a ha hf)))
      · exact find_false p2b fun hf => ht (c2 (posX2_split hπ hw (hsplit ▸ find_R2b ha hf)))
  split at hk
  · rename_i h
    split at hk
    · cases hk
    · rename_i ht
      simp at hk; subst hk
      simp only [beq_iff_eq] at ht
      simp only [cls3, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact find_false p3a fun hf => ht (c3 (posX3_split hπ hw (hsplit ▸ find_R3a ha hf)))
      · exact find_false p3b fun hf => ht (c3 (posX3_split hπ hw (hsplit ▸ find_R3b ha hf)))
      · exact find_false p3c fun hf => ht (c3 ((pos3_split hπ hw).mp (hsplit ▸ find_R3c ha hf)))
      · exact find_false p3d fun hf => ht (c3 (posX3_split hπ hw (hsplit ▸ find_R3d ha hf)))
  split at hk
  · rename_i h
    split at hk
    · cases hk
    · rename_i ht
      simp at hk; subst hk
      simp only [beq_iff_eq] at ht
      simp only [cls4, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq] at h
      rcases h with rfl | rfl | rfl
      · exact find_false p4a fun hf => ht (c4 (posX4_split hπ hw (hsplit ▸ find_R4a ha hf)))
      · exact find_false p4b fun hf => ht (c4 (posX4_split hπ hw (hsplit ▸ find_R4b ha hf)))
      · exact find_false p4c fun hf => ht (c4 (posX4_split hπ hw (hsplit ▸ find_R4c ha hf)))
  split at hk
  · rename_i h
    split at hk
    · rename_i ht
      simp at hk; subst hk
      simp only [beq_iff_eq] at ht
      have hp2 : Pos2 w := by
        have := (hc 2 (by omega) (by omega)).mpr ht.symm
        rw [regexFind_of pC2] at this
        have hh : C2R.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray) = true := by
          cases e : C2R.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray)
          · rw [e] at this; cases this
          · rfl
        rw [← hbase]; exact (find_C2 haw).mp hh
      simp only [digsL, List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact find_false pD1 fun hf => digEnd_split hπ hw (by omega) (hsplit ▸ (find_DR ha (by omega)).mp hf) hp2
      · exact find_false pD2 fun hf => digEnd_split hπ hw (by omega) (hsplit ▸ (find_DR ha (by omega)).mp hf) hp2
      · exact find_false pD3 fun hf => digEnd_split hπ hw (by omega) (hsplit ▸ (find_DR ha (by omega)).mp hf) hp2
      · exact find_false pD4 fun hf => digEnd_split hπ hw (by omega) (hsplit ▸ (find_DR ha (by omega)).mp hf) hp2
      · exact find_false pD5 fun hf => digEnd_split hπ hw (by omega) (hsplit ▸ (find_DR ha (by omega)).mp hf) hp2
    · cases hk
  split at hk
  · rename_i h
    simp at hk; subst hk
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hw1, rfl⟩ := h
    rw [hwan hw1, regexFind_of pI, RI_false asns hasns]
  · cases hk

end Trial

namespace Trial

open LeanBatfish Rx Company

def permitsKnow (K : String → Option Bool) : List AsPathAccessListLine → Option Bool
  | [] => some false
  | L :: ls =>
    match K L.regex with
    | some true => some (L.action == .permit)
    | some false => permitsKnow K ls
    | none => none

theorem permits_know {K : String → Option Bool} {path : AsPath}
    (hK : ∀ ρ b, K ρ = some b → regexFind ρ path.render = .ok b) :
    ∀ (lines : List AsPathAccessListLine) (name : String) (b : Bool), permitsKnow K lines = some b →
      (⟨name, ⟨lines⟩⟩ : AsPathAccessList).permits path = .ok b := by
  intro lines name b h
  unfold AsPathAccessList.permits
  simp only
  rw [← Array.forIn_toList]
  simp only
  induction lines with
  | nil => simp [permitsKnow] at h; subst h; rfl
  | cons L ls ih =>
    simp only [permitsKnow] at h
    simp only [List.forIn_cons]
    split at h
    · rename_i hv
      rw [hK _ _ hv]
      simp at h; subst h; rfl
    · rename_i hv
      rw [hK _ _ hv]
      exact ih h
    · cases h

theorem permits_hit {path : AsPath} : ∀ (lines : List AsPathAccessListLine) (name : String) (k : Nat)
    (hk : k < lines.length),
    (∀ j (hj : j < k), lines[j].action = .deny ∧ ∃ b, regexFind lines[j].regex path.render = .ok b) →
    lines[k].action = .deny → regexFind lines[k].regex path.render = .ok true →
    (⟨name, ⟨lines⟩⟩ : AsPathAccessList).permits path = .ok false := by
  intro lines name k hk hpre hd hm
  unfold AsPathAccessList.permits
  simp only
  rw [← Array.forIn_toList]
  simp only
  induction lines generalizing k with
  | nil => simp at hk
  | cons L ls ih =>
    simp only [List.forIn_cons]
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hd hm
      rw [hm]; simp [hd]; rfl
    | succ k =>
      obtain ⟨hd0, b, hb⟩ := hpre 0 (by omega)
      simp only [List.getElem_cons_zero] at hd0 hb
      rw [hb]
      cases b
      · exact ih k (by simp at hk; omega) (fun j hj => hpre (j + 1) (by omega)) hd hm
      · simp [hd0]; rfl

def hubRegexes : List String := [sD 1, sD 2, sD 3, sD 4, sD 5, sPlus]
def isHub (l : AsPathAccessList) : Bool :=
  l.lines.toList.map (·.regex) == hubRegexes &&
    l.lines.toList.map (·.action) == [.deny, .deny, .deny, .deny, .deny, .permit]

theorem hub_false {l : AsPathAccessList} (hl : isHub l = true) {t : Nat} {wan : Bool} (ht : t ≠ 2)
    {path : AsPath} (hs : Shape t wan path) : l.permits path = .ok false := by
  obtain ⟨π, w, asns, hsplit, hπ, hw, hbase, hc, hasns, hwan⟩ := shape_split hs
  have ha : Alpha (AsPath.render path).toList := by rw [hsplit]; exact alpha_app hπ hw
  have haw : Alpha (AsPath.render ((64500 :: asns).map AsSet.single).toArray).toList := by
    rw [hbase]; exact hw.alpha
  have hnp : ¬ Pos2 w := fun h =>
    ht (class_of hc (by omega) (by omega) pC2 ((find_C2 haw).mpr (by rw [hbase]; exact h))).symm
  obtain ⟨k, hk1, hk5, hdig⟩ := digEnd_of_not_pos2 hπ hw hnp
  have hfind : (DR k).find (AsPath.render path) = true := (find_DR ha (by omega)).mpr (hsplit ▸ hdig)
  obtain ⟨name, ⟨lines⟩⟩ := l
  simp only [isHub, Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨h1, h2⟩ := hl
  have hlen : lines.length = 6 := by simpa [hubRegexes] using congrArg List.length h1
  have hr : ∀ j (hj : j < lines.length), lines[j].regex = hubRegexes[j]'(by simp [hubRegexes]; omega) := by
    intro j hj
    have := congrArg (·[j]?) h1
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj] at this
    rw [List.getElem?_eq_getElem (by simp [hubRegexes]; omega)] at this
    simpa using this
  have hact : ∀ j (hj : j < lines.length), j < 5 → lines[j].action = .deny := by
    intro j hj h5
    have := congrArg (·[j]?) h2
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj] at this
    match j, h5 with
    | 0, _ => simpa using this
    | 1, _ => simpa using this
    | 2, _ => simpa using this
    | 3, _ => simpa using this
    | 4, _ => simpa using this
  have hok : ∀ j (hj : j < lines.length), j < 5 → ∃ b, regexFind lines[j].regex path.render = .ok b := by
    intro j hj h5
    rw [hr j hj]
    match j, h5 with
    | 0, _ => exact ⟨_, regexFind_of pD1 _⟩
    | 1, _ => exact ⟨_, regexFind_of pD2 _⟩
    | 2, _ => exact ⟨_, regexFind_of pD3 _⟩
    | 3, _ => exact ⟨_, regexFind_of pD4 _⟩
    | 4, _ => exact ⟨_, regexFind_of pD5 _⟩
  refine permits_hit _ name (k - 1) (by omega) (fun j hj => ⟨hact j (by omega) (by omega), hok j (by omega) (by omega)⟩)
    (hact _ (by omega) (by omega)) ?_
  rw [hr _ (by omega)]
  match k, hk1, hk5, hfind with
  | 1, _, _, hf => rw [show hubRegexes[1 - 1] = sD 1 from rfl, regexFind_of pD1, hf]
  | 2, _, _, hf => rw [show hubRegexes[2 - 1] = sD 2 from rfl, regexFind_of pD2, hf]
  | 3, _, _, hf => rw [show hubRegexes[3 - 1] = sD 3 from rfl, regexFind_of pD3, hf]
  | 4, _, _, hf => rw [show hubRegexes[4 - 1] = sD 4 from rfl, regexFind_of pD4, hf]
  | 5, _, _, hf => rw [show hubRegexes[5 - 1] = sD 5 from rfl, regexFind_of pD5, hf]

end Trial

namespace Trial

open LeanBatfish Rx Company Policy

theorem permits_allpermit {path : AsPath} : ∀ (lines : List AsPathAccessListLine) (name : String),
    (∀ x ∈ lines, x.action = .permit ∧ ∃ b, regexFind x.regex path.render = .ok b) →
    (∃ x ∈ lines, regexFind x.regex path.render = .ok true) →
    (⟨name, ⟨lines⟩⟩ : AsPathAccessList).permits path = .ok true := by
  intro lines name hall hk
  unfold AsPathAccessList.permits
  simp only
  rw [← Array.forIn_toList]
  simp only
  induction lines with
  | nil => simp at hk
  | cons L ls ih =>
    simp only [List.forIn_cons]
    obtain ⟨hp, b, hb⟩ := hall L (List.mem_cons_self ..)
    rw [hb]
    cases b
    · apply ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      obtain ⟨x, hx, hxm⟩ := hk
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [hb] at hxm; cases hxm
      · exact ⟨x, hx, hxm⟩
    · simp [hp]; rfl

def coverOk (rs : List String) (t : Nat) : Bool :=
  match t with
  | 1 => rs.contains s1b && rs.contains s1c
  | 2 => rs.contains s2a
  | 3 => rs.contains s3a && rs.contains s3b
  | _ => rs.contains s4a

def isKnownList (l : AsPathAccessList) (t : Nat) : Bool :=
  l.lines.toList.all (·.action == .permit) && aplOk l && coverOk (l.lines.toList.map (·.regex)) t

theorem mem_regex {lines : List AsPathAccessListLine} {s : String} (h : (lines.map (·.regex)).contains s = true) :
    ∃ x ∈ lines, x.regex = s := by
  simp only [List.contains_iff_mem, List.mem_map] at h
  obtain ⟨x, hx, e⟩ := h
  exact ⟨x, hx, e⟩

theorem known_true {l : AsPathAccessList} {t : Nat} (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hl : isKnownList l t = true)
    {wan : Bool} {path : AsPath} (hs : Shape t wan path) : l.permits path = .ok true := by
  obtain ⟨π, w, asns, hsplit, hπ, hw, hbase, hc, hasns, hwan⟩ := shape_split hs
  have ha : Alpha (AsPath.render path).toList := by rw [hsplit]; exact alpha_app hπ hw
  have haw : Alpha (AsPath.render ((64500 :: asns).map AsSet.single).toArray).toList := by
    rw [hbase]; exact hw.alpha
  have hfind : ∀ R, parsesTo (classRegex t) R →
      R.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray) = true := by
    intro R hR
    have := (hc t ht1 ht4).mpr rfl
    rw [regexFind_of hR] at this
    cases e : R.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray)
    · rw [e] at this; cases this
    · rfl
  obtain ⟨name, ⟨lines⟩⟩ := l
  simp only [isKnownList, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hl
  obtain ⟨⟨hperm, hok⟩, hcov⟩ := hl
  simp only [aplOk, Array.all_eq_true'] at hok
  apply permits_allpermit lines name (fun x hx => ⟨hperm x hx,
    regexFind_ok (hok x (by simpa using hx)) _⟩)
  have hrw : ∀ {x : AsPathAccessListLine} {s : String} {R : Regex}, x.regex = s → parsesTo s R →
      R.find (AsPath.render path) = true → regexFind x.regex path.render = .ok true := by
    intro x s R e hp hf; rw [e, regexFind_of hp, hf]
  match t, ht1, ht4, hcov, hfind with
  | 1, _, _, hcov, hfind =>
    simp only [coverOk, Bool.and_eq_true] at hcov
    obtain ⟨x1, hx1, e1⟩ := mem_regex hcov.1
    obtain ⟨x2, hx2, e2⟩ := mem_regex hcov.2
    have h1 := (pos1_split hπ hw).mpr (by rw [← hbase]; exact (find_C1 haw).mp (hfind _ pC1))
    rw [← hsplit] at h1
    obtain ⟨q, hq, hl, h | h⟩ := h1
    · exact ⟨x1, hx1, hrw e1 p1b (R1b_of ha hq hl h.1 h.2)⟩
    · exact ⟨x2, hx2, hrw e2 p1c (R1c_of ha hq hl h.1 h.2)⟩
  | 2, _, _, hcov, hfind =>
    simp only [coverOk] at hcov
    obtain ⟨x1, hx1, e1⟩ := mem_regex hcov
    have h1 := (pos2_split hπ hw).mpr (by rw [← hbase]; exact (find_C2 haw).mp (hfind _ pC2))
    rw [← hsplit] at h1
    exact ⟨x1, hx1, hrw e1 p2a (R2a_of ha h1)⟩
  | 3, _, _, hcov, hfind =>
    simp only [coverOk, Bool.and_eq_true] at hcov
    obtain ⟨x1, hx1, e1⟩ := mem_regex hcov.1
    obtain ⟨x2, hx2, e2⟩ := mem_regex hcov.2
    have h1 := (pos3_split hπ hw).mpr (by rw [← hbase]; exact (find_C3 haw).mp (hfind _ pC3))
    rw [← hsplit] at h1
    obtain ⟨p, hp, h | h, he⟩ := h1
    · exact ⟨x1, hx1, hrw e1 p3a (R3a_of ha hp h he)⟩
    · exact ⟨x2, hx2, hrw e2 p3b (R3b_of ha hp h he)⟩
  | 4, _, _, hcov, hfind =>
    simp only [coverOk] at hcov
    obtain ⟨x1, hx1, e1⟩ := mem_regex hcov
    have h1 := (pos4_split hπ hw).mpr (by rw [← hbase]; exact find_C4.mp (hfind _ pC4))
    rw [← hsplit] at h1
    exact ⟨x1, hx1, hrw e1 p4a (R4a_of ha h1)⟩

end Trial

namespace Trial

open LeanBatfish Rx Company

theorem class_full {t : Nat} {wan : Bool} {path : AsPath} (hs : Shape t wan path) :
    ∀ u, 1 ≤ u → u ≤ 4 → (regexFind (classRegex u) path.render = .ok true ↔ u = t) := by
  obtain ⟨π, w, asns, hsplit, hπ, hw, hbase, hc, hasns, hwan⟩ := shape_split hs
  have ha : Alpha (AsPath.render path).toList := by rw [hsplit]; exact alpha_app hπ hw
  have haw : Alpha (AsPath.render ((64500 :: asns).map AsSet.single).toArray).toList := by
    rw [hbase]; exact hw.alpha
  intro u hu1 hu4
  rw [← hc u hu1 hu4]
  match u, hu1, hu4 with
  | 1, _, _ =>
    rw [regexFind_of pC1, regexFind_of pC1]
    have : C1R.find path.render = C1R.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray) := by
      rw [Bool.eq_iff_iff, find_C1 ha, find_C1 haw, hsplit, hbase]; exact pos1_split hπ hw
    rw [this]
  | 2, _, _ =>
    rw [regexFind_of pC2, regexFind_of pC2]
    have : C2R.find path.render = C2R.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray) := by
      rw [Bool.eq_iff_iff, find_C2 ha, find_C2 haw, hsplit, hbase]; exact pos2_split hπ hw
    rw [this]
  | 3, _, _ =>
    rw [regexFind_of pC3, regexFind_of pC3]
    have : C3R.find path.render = C3R.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray) := by
      rw [Bool.eq_iff_iff, find_C3 ha, find_C3 haw, hsplit, hbase]; exact pos3_split hπ hw
    rw [this]
  | 4, _, _ =>
    rw [regexFind_of pC4, regexFind_of pC4]
    have : C4R.find path.render = C4R.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray) := by
      rw [Bool.eq_iff_iff, find_C4, find_C4, hsplit, hbase]; exact pos4_split hπ hw
    rw [this]

end Trial
