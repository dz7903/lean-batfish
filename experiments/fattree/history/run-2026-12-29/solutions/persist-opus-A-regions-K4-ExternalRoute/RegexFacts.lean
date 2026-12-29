import experiments.fattree.runs.trial.RegexPath
import LeanBatfishLib
import experiments.fattree.spec.Spec

/-!
# Facts about the regexes on the network's AS paths

`check_sound` turns a successful `checkAll` on parsed regexes into a fact about `Regex.find` on
every rendering of a path `pre ++ [64500] ++ asns`: the classes of the paths do not depend on
`pre` (`class_prepend`), and the meaning of each AS-path access list of the network
(`AclM`, `acl_sound`).
-/

namespace Company.Trial

open LeanBatfish Rx

/-- A path of the network: network ASes, then the WAN's AS and positive ASes below `4200000000`. -/
def pathOf (pre asns : List Nat) : AsPath := ((pre ++ 64500 :: asns).map AsSet.single).toArray

def PreOk (pre : List Nat) : Prop := ∀ a ∈ pre, 4200000000 ≤ a ∧ a < 4300000000
def AsnsOk (asns : List Nat) : Prop := ∀ a ∈ asns, 0 < a ∧ a < 4200000000

def parseAll (ss : List String) : Option (List Regex) := ss.mapM fun s => (Regex.parse s).toOption

def findStr (s : String) (z : String) : Bool :=
  match Regex.parse s with
  | .ok r => r.find z
  | .error _ => false

def checkStrs (zs ws : List String) (P : Bool → List Bool → List Bool → Bool) : Bool :=
  match parseAll zs, parseAll ws with
  | some rz, some rw => rz.all Sup && rw.all Sup && checkAll rz rw P
  | _, _ => false

theorem parseAll_spec : ∀ {ss : List String} {rs : List Regex}, parseAll ss = some rs →
    rs.length = ss.length ∧ ∀ i (h1 : i < ss.length) (h2 : i < rs.length), Regex.parse ss[i] = .ok rs[i]
  | [], rs, h => by simp [parseAll] at h; subst h; simp
  | s :: ss, rs, h => by
    simp only [parseAll, List.mapM_cons] at h
    cases hs : (Regex.parse s).toOption with
    | none => simp [hs] at h
    | some r =>
      cases hss : parseAll ss with
      | none => simp [parseAll] at hss; simp [hs, hss] at h
      | some rs' =>
        simp only [parseAll] at hss
        simp [hs, hss] at h
        subst h
        obtain ⟨hl, hi⟩ := parseAll_spec (ss := ss) (by simpa [parseAll] using hss)
        refine ⟨by simp [hl], fun i h1 h2 => ?_⟩
        cases i with
        | zero =>
          simp
          cases hp : Regex.parse s <;> simp [hp, Except.toOption] at hs; subst hs; rfl
        | succ i => simpa using hi i (by simpa using h1) (by simpa using h2)

theorem findStr_eq {s : String} {r : Regex} (h : Regex.parse s = .ok r) (z : String) : findStr s z = r.find z := by
  simp [findStr, h]

theorem render_ok (pre asns : List Nat) :
    ∀ c ∈ (AsPath.render (pathOf pre asns)).toList, okChar c = true := by
  intro c hc
  rw [pathOf, render_toList] at hc
  rcases tokChars_ok _ c hc with h | rfl
  · simp only [okChar, Bool.or_eq_true]; right; simpa [isDigitC] using h
  · rfl

theorem check_sound {zs ws : List String} {P : Bool → List Bool → List Bool → Bool}
    (h : checkStrs zs ws P = true) (pre asns : List Nat) (hpre : PreOk pre) (hasns : AsnsOk asns) :
    P (!pre.isEmpty) (zs.map fun s => findStr s (AsPath.render (pathOf pre asns)))
      (ws.map fun s => findStr s (AsPath.render (pathOf [] asns))) = true := by
  unfold checkStrs at h
  split at h
  · rename_i rz rw hz hw
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hsz, hsw⟩, hc⟩ := h
    obtain ⟨hlz, hiz⟩ := parseAll_spec hz
    obtain ⟨hlw, hiw⟩ := parseAll_spec hw
    obtain ⟨halpha, hacc, hpn, hzs, hws⟩ := run_path rz rw pre asns hpre hasns
    have := checkAll_sound hc _ halpha hacc
    simp only at this
    rw [hpn, hzs, hws] at this
    have ez : (zs.map fun s => findStr s (AsPath.render (pathOf pre asns))) =
        rz.map (fun r => simFinal r ((tokChars (pre ++ 64500 :: asns)).foldl (simStep r) simInit)) := by
      apply List.ext_getElem (by simp [hlz])
      intro i h1 h2
      simp only [List.getElem_map]
      rw [findStr_eq (hiz i (by simpa using h1) (by simpa using h2)),
        find_sim _ (hsz _ (List.getElem_mem _)) _ (render_ok pre asns)]
      rw [pathOf, render_toList]
    have ew : (ws.map fun s => findStr s (AsPath.render (pathOf [] asns))) =
        rw.map (fun r => simFinal r ((tokChars (64500 :: asns)).foldl (simStep r) simInit)) := by
      apply List.ext_getElem (by simp [hlw])
      intro i h1 h2
      simp only [List.getElem_map]
      rw [findStr_eq (hiw i (by simpa using h1) (by simpa using h2)),
        find_sim _ (hsw _ (List.getElem_mem _)) _ (render_ok [] asns)]
      rw [pathOf, render_toList]; rfl
    rw [ez, ew]; exact this
  · cases h

theorem regexFind_eq {s : String} (z : String) (h : ∃ r, Regex.parse s = .ok r) :
    regexFind s z = .ok (findStr s z) := by
  obtain ⟨r, hr⟩ := h
  simp [regexFind, findStr, hr, pure, Except.pure]

end Company.Trial

namespace Company.Trial

open LeanBatfish Rx

theorem class_check (u : Nat) (h : checkStrs [classRegex u] [classRegex u] (fun _ z w => z == w) = true)
    (pre asns : List Nat) (hpre : PreOk pre) (hasns : AsnsOk asns) :
    findStr (classRegex u) (AsPath.render (pathOf pre asns)) = findStr (classRegex u) (AsPath.render (pathOf [] asns)) := by
  have := check_sound h pre asns hpre hasns
  simpa using this

inductive AclM
  | isC (u : Nat)
  | notC (u : Nat)
  | internal
  | known
  | anyOf (sets : List (Nat × List Nat))
  deriving Repr, DecidableEq

def firstMatch : List (Bool × Bool) → Bool
  | [] => false
  | (a, m) :: rest => if m then a else firstMatch rest

def verifyAcl (lines : List (Bool × String)) : AclM → Bool
  | .isC u => checkStrs (lines.map (·.2) ++ [classRegex u]) []
      (fun _ z _ => firstMatch ((lines.map (·.1)).zip z) == z.getD lines.length false)
  | .notC u => checkStrs (lines.map (·.2) ++ [classRegex u]) []
      (fun _ z _ => firstMatch ((lines.map (·.1)).zip z) == !z.getD lines.length false)
  | .internal => checkStrs (lines.map (·.2)) [] (fun pn z _ => pn || !firstMatch ((lines.map (·.1)).zip z))
  | .known => [1, 2, 3, 4, 5, 6].all fun t => checkStrs (lines.map (·.2) ++ [classRegex t]) []
      (fun _ z _ => !z.getD lines.length false || firstMatch ((lines.map (·.1)).zip z))
  | .anyOf sets => lines.all (·.1) && sets.all fun (t, S) => S.all (· < lines.length) &&
      checkStrs ((S.map fun k => (lines.getD k (false, "")).2) ++ [classRegex t]) []
        (fun _ z _ => !z.getD S.length false || (z.take S.length).any id)

def findMeaning (lines : List (Bool × String)) : Option AclM :=
  ([1, 2, 3, 4, 5, 6].map AclM.isC ++ [1, 2, 3, 4, 5, 6].map AclM.notC ++ [AclM.internal, AclM.known]).find?
    (verifyAcl lines)

end Company.Trial
