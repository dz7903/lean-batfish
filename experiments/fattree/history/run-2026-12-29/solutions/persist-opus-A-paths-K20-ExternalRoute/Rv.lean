import experiments.fattree.runs.trial.Link2
import experiments.fattree.runs.trial.LangProof

/-!
# Possible values of the snapshot's regexes on rendered paths

A table of facts about each regex string, each verified by an exploration (`verifyInfo`), gives
the values a regex may take on a path of a class at a depth (`rvR`, `rvOf_sound`). Class
regexes give the same answer on a path and on its WAN part (`presv_sound`).
-/

namespace FT

open LeanBatfish

/-- A WAN path of class `t` only. -/
def WanClass (t : Nat) (asns : List Nat) : Prop :=
  ∀ u, 1 ≤ u → u ≤ 8 →
    (regexFind (FatTree.classRegex u) (AsPath.render ((64500 :: asns).map AsSet.single).toArray) = .ok true ↔ u = t)

structure RInfo where
  implU : List Nat
  allT : Bool
  allF0 : Bool

def implP : List Bool → List Bool → Bool := fun a b => !a.headD false || b.headD false
def allTP : List Bool → List Bool → Bool := fun a _ => a.headD false
def allFP : List Bool → List Bool → Bool := fun a _ => !a.headD true

def verifyInfo (R : String) (info : RInfo) : Bool :=
  match Regex.parse R with
  | .ok Rr =>
    info.implU.all (fun u => 1 ≤ u && u ≤ 8 && match Regex.parse (FatTree.classRegex u) with
      | .ok C => exploreCheck dFU 0 dW 0 [Rr] [C] implP
      | .error _ => false) &&
    (!info.allT || exploreCheck dFU 0 dW 0 [Rr] [] allTP) &&
    (!info.allF0 || exploreCheck (dF 0) 0 dW 0 [Rr] [] allFP)
  | .error _ => false

def rvR (T : List (String × RInfo)) (d t : Nat) (R : String) : List Bool :=
  match T.lookup R with
  | some info =>
    if 2 < d then [true, false]
    else if info.allT then [true]
    else if (d == 0 && info.allF0) || info.implU.any (· != t) then [false]
    else [true, false]
  | none => []

/-- The paths routes for the prefix may have at depth `d`. -/
def PathOk (below : List Nat) (t d : Nat) (path : AsPath) : Prop :=
  ∃ fab asns, path = ((fab ++ 64500 :: asns).map AsSet.single).toArray ∧ fab.length = d ∧ d ≤ 2 ∧
    (∀ a ∈ fab, a ∈ below ∧ fabTok a = true) ∧ (∀ a ∈ asns, 0 < a ∧ a < 4200000000) ∧ WanClass t asns

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p ps ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.lookup] at h
    split at h
    · rename_i hk; simp at hk h; subst hk h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem rvOf_sound (T : List (String × RInfo)) (hT : T.all (fun e => verifyInfo e.1 e.2) = true)
    (below : List Nat) (t d : Nat) (path : AsPath) (hp : PathOk below t d path) (R : String)
    (info : RInfo) (hR : T.lookup R = some info) :
    ∃ v ∈ rvR T d t R, regexFind R path.render = .ok v := by
  obtain ⟨fab, asns, rfl, hlen, hd2, hfab, hasns, hcls⟩ := hp
  have hmem : (R, info) ∈ T := lookup_mem hR
  have hv := (List.all_eq_true.mp hT) _ hmem
  simp only at hv
  unfold verifyInfo at hv
  split at hv
  · rename_i Rr hRr
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨⟨himpl, hallT⟩, hallF⟩ := hv
    have hfind : regexFind R (AsPath.render ((fab ++ 64500 :: asns).map AsSet.single).toArray) =
        .ok (Rr.find (AsPath.render ((fab ++ 64500 :: asns).map AsSet.single).toArray)) := by
      simp [regexFind, hRr, pure, Except.pure]
    have hfa : Accepts dFU 0 (fabChars fab) := fab_accept fab (by omega) (fun a ha => (hfab a ha).2)
    refine ⟨_, ?_, hfind⟩
    unfold rvR
    rw [hR]
    simp only [show ¬ (2 < d) by omega, ite_false]
    split
    · rename_i hT'
      rcases hallT with h | h
      · rw [h] at hT'; cases hT'
      · have := paths_explore [Rr] [] allTP dFU 0 h fab asns hfa hasns
        simp [allTP] at this
        simp [this]
    · split
      · rename_i _ hcond
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, bne_iff_ne,
          ne_eq] at hcond
        rcases hcond with ⟨hd0, hF⟩ | ⟨u, hu, hut⟩
        · rcases hallF with h | h
          · rw [h] at hF; cases hF
          · subst hd0
            have hf0 : fab = [] := List.eq_nil_of_length_eq_zero hlen
            subst hf0
            have := paths_explore [Rr] [] allFP (dF 0) 0 h [] asns ⟨0, rfl, rfl⟩ hasns
            simp [allFP] at this
            simp [this]
        · have hu' := himpl u hu
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hu'
          obtain ⟨⟨hu1, hu8⟩, hC⟩ := hu'
          split at hC
          · rename_i C hCp
            have := paths_explore [Rr] [C] implP dFU 0 hC fab asns hfa hasns
            have hc := (hcls u hu1 hu8)
            generalize AsPath.render ((fab ++ 64500 :: asns).map AsSet.single).toArray = s at this ⊢
            generalize AsPath.render ((64500 :: asns).map AsSet.single).toArray = w at this hc
            simp only [implP, List.map_cons, List.map_nil, List.headD_cons, Bool.or_eq_true,
              Bool.not_eq_true'] at this
            have hCf : C.find w = false := by
              cases hcf : C.find w
              · rfl
              · exfalso; apply hut; apply hc.mp
                unfold regexFind; rw [hCp]; simp only [pure, Except.pure, hcf]
            rw [hCf] at this
            simp at this
            simp [this]
          · cases hC
      · simp
  · cases hv

theorem rvOf_sound_any (T : List (String × RInfo)) (hT : T.all (fun e => verifyInfo e.1 e.2) = true)
    (t d : Nat) (hd : 2 < d) (path : AsPath) (R : String) (info : RInfo) (hR : T.lookup R = some info) :
    ∃ v ∈ rvR T d t R, regexFind R path.render = .ok v := by
  have hmem : (R, info) ∈ T := lookup_mem hR
  have hv := (List.all_eq_true.mp hT) _ hmem
  simp only at hv
  unfold verifyInfo at hv
  split at hv
  · rename_i Rr hRr
    refine ⟨Rr.find path.render, ?_, by simp [regexFind, hRr, pure, Except.pure]⟩
    unfold rvR; rw [hR]; simp only [hd, ite_true]; cases Rr.find path.render <;> simp
  · cases hv

def presvCheck : Bool :=
  (List.range 8).all fun i => match Regex.parse (FatTree.classRegex (i+1)) with
    | .ok C => exploreCheck dFU 0 dW 0 [C] [C] (fun a b => a.headD false == b.headD false)
    | .error _ => false

theorem presv_sound (hc : presvCheck = true) (u : Nat) (hu1 : 1 ≤ u) (hu8 : u ≤ 8) (fab asns : List Nat)
    (hlen : fab.length ≤ 2) (htok : ∀ a ∈ fab, fabTok a = true) (hasns : ∀ a ∈ asns, 0 < a ∧ a < 4200000000) :
    regexFind (FatTree.classRegex u) (AsPath.render ((fab ++ 64500 :: asns).map AsSet.single).toArray) =
      regexFind (FatTree.classRegex u) (AsPath.render ((64500 :: asns).map AsSet.single).toArray) := by
  unfold presvCheck at hc
  have := (List.all_eq_true.mp hc) (u - 1) (List.mem_range.mpr (by omega))
  rw [show u - 1 + 1 = u by omega] at this
  split at this
  · rename_i C hC
    have h := paths_explore [C] [C] _ dFU 0 this fab asns (fab_accept fab hlen htok) hasns
    simp at h
    simp [regexFind, hC, h, pure, Except.pure]
  · cases this

end FT

namespace FT

open LeanBatfish

/-! ## Whole AS-path lists -/

def listKey (l : AsPathAccessList) : List (Bool × String) :=
  l.lines.toList.map fun line => (line.action == .permit, line.regex)

/-- The verdict of a list from the answers of its regexes. -/
def permVec : List Bool → List Bool → Bool
  | a :: as, v :: vs => if v then a else permVec as vs
  | _, _ => false

def parseAll : List String → Option (List Regex)
  | [] => some []
  | s :: ss => match Regex.parse s with
    | .ok r => (parseAll ss).map (r :: ·)
    | .error _ => none

def verifyList (regs : List (String × RInfo)) (key : List (Bool × String)) (ts : List Nat) : Bool :=
  key.all (·.1) && (parseAll (key.map (·.2))).isSome &&
  ts.all fun t => 1 ≤ t && t ≤ 8 &&
    match parseAll ((key.map (·.2)).filter (fun R => match regs.lookup R with
        | some i => i.implU.contains t
        | none => false)), Regex.parse (FatTree.classRegex t) with
    | some Rs, .ok C => exploreCheck dFU 0 dW 0 Rs [C] (fun a b => !b.headD false || a.any id)
    | _, _ => false

structure Tab where
  regs : List (String × RInfo)
  lists : List (List (Bool × String) × List Nat)

def tabOK (T : Tab) : Bool :=
  T.regs.all (fun e => verifyInfo e.1 e.2) && T.lists.all (fun e => verifyList T.regs e.1 e.2)

def listTrue (T : Tab) (t : Nat) (l : AsPathAccessList) : Bool :=
  match T.lists.lookup (listKey l) with
  | some ts => ts.contains t
  | none => false

def rvOf (T : Tab) (d t : Nat) : RV := ⟨rvR T.regs d t, fun l => decide (d ≤ 2) && listTrue T t l⟩

theorem parseAll_spec : ∀ (ss : List String) (Rs : List Regex), parseAll ss = some Rs →
    Rs.length = ss.length ∧ ∀ (i : Nat) (h1 : i < ss.length) (h2 : i < Rs.length), Regex.parse ss[i] = .ok Rs[i] := by
  intro ss
  induction ss with
  | nil => intro Rs h; simp [parseAll] at h; subst h; simp
  | cons s ss ih =>
    intro Rs h
    simp only [parseAll] at h
    split at h
    · rename_i r hr
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨Rs', hRs', rfl⟩ := h
      obtain ⟨hlen, hget⟩ := ih Rs' hRs'
      refine ⟨by simp [hlen], ?_⟩
      intro i h1 h2
      cases i with
      | zero => simpa using hr
      | succ i => simpa using hget i (by simpa using h1) (by simpa using h2)
    · cases h

theorem forIn_permVec (s : String) : ∀ (lines : List AsPathAccessListLine) (Rs : List Regex),
    parseAll (lines.map (·.regex)) = some Rs →
    permVec (lines.map (·.action == .permit)) (Rs.map (·.find s)) = true →
    (forIn lines ((none, ()) : Option Bool × Unit) (fun line _ => do
        if (← regexFind line.regex s) = true then
          pure (ForInStep.done (some (line.action == .permit), ()))
        else pure (ForInStep.yield (none, ()))) : EvalM _) = .ok (some true, ()) := by
  intro lines
  induction lines with
  | nil => intro Rs _ h; simp [permVec] at h
  | cons line rest ih =>
    intro Rs hp hv
    simp only [List.map_cons, parseAll] at hp
    split at hp
    · rename_i R hR
      simp only [Option.map_eq_some_iff] at hp
      obtain ⟨Rs', hRs', rfl⟩ := hp
      have hf : regexFind line.regex s = .ok (R.find s) := by
        simp [regexFind, hR, pure, Except.pure]
      simp only [List.map_cons, permVec] at hv
      cases hfind : R.find s with
      | true =>
        rw [hfind] at hv; simp only [ite_true] at hv
        simp [List.forIn_cons, hf, hfind, hv, bind, Except.bind, pure, Except.pure]
      | false =>
        rw [hfind] at hv; simp only [Bool.false_eq_true, ite_false] at hv
        have := ih Rs' hRs' hv
        simp only [List.forIn_cons, hf, hfind]
        simpa [bind, Except.bind, pure, Except.pure] using this
    · cases hp

theorem forIn_true (s : String) : ∀ (lines : List AsPathAccessListLine),
    (∀ line ∈ lines, line.action = .permit) → (∀ line ∈ lines, ∃ v, regexFind line.regex s = .ok v) →
    (∃ line ∈ lines, regexFind line.regex s = .ok true) →
    (forIn lines ((none, ()) : Option Bool × Unit) (fun line _ => do
        if (← regexFind line.regex s) = true then
          pure (ForInStep.done (some (line.action == .permit), ()))
        else pure (ForInStep.yield (none, ()))) : EvalM _) = .ok (some true, ()) := by
  intro lines
  induction lines with
  | nil => intro _ _ h; simp at h
  | cons line rest ih =>
    intro hp hd hw
    obtain ⟨v, hv⟩ := hd line List.mem_cons_self
    cases v with
    | true =>
      simp [List.forIn_cons, hv, hp line List.mem_cons_self, bind, Except.bind, pure, Except.pure]
    | false =>
      have hw' : ∃ x ∈ rest, regexFind x.regex s = .ok true := by
        obtain ⟨x, hx, hxt⟩ := hw
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [hv] at hxt; cases hxt
        · exact ⟨x, hx, hxt⟩
      have := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) (fun x hx => hd x (List.mem_cons_of_mem _ hx)) hw'
      simp only [List.forIn_cons, hv]
      simpa [bind, Except.bind, pure, Except.pure] using this

theorem mem_parseAll : ∀ {ss : List String} {Rs : List Regex}, parseAll ss = some Rs → ∀ {R : Regex}, R ∈ Rs →
    ∃ s ∈ ss, Regex.parse s = .ok R := by
  intro ss
  induction ss with
  | nil => intro Rs h R hR; simp [parseAll] at h; subst h; simp at hR
  | cons s ss ih =>
    intro Rs h R hR
    simp only [parseAll] at h
    split at h
    · rename_i r hr
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨Rs', hRs', rfl⟩ := h
      rcases List.mem_cons.mp hR with rfl | hR
      · exact ⟨s, List.mem_cons_self, hr⟩
      · obtain ⟨s', hs', h'⟩ := ih hRs' hR
        exact ⟨s', List.mem_cons_of_mem _ hs', h'⟩
    · cases h

theorem parse_of_parseAll {ss : List String} {Rs : List Regex} (h : parseAll ss = some Rs) :
    ∀ s ∈ ss, ∃ R, Regex.parse s = .ok R := by
  obtain ⟨hlen, hget⟩ := parseAll_spec ss Rs h
  intro s hs
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  exact ⟨_, hget i hi (by omega)⟩

theorem listTrue_sound (T : Tab) (hT : tabOK T = true) (t : Nat) (l : AsPathAccessList)
    (hl : listTrue T t l = true) (below : List Nat) (d : Nat) (path : AsPath)
    (hp : PathOk below t d path) : l.permits path = .ok true := by
  unfold listTrue at hl
  split at hl
  · rename_i ts hts
    unfold tabOK at hT
    simp only [Bool.and_eq_true, List.all_eq_true] at hT
    have hv := hT.2 _ (lookup_mem hts)
    simp only at hv
    unfold verifyList at hv
    simp only [Bool.and_eq_true, List.all_eq_true, Option.isSome_iff_exists] at hv
    obtain ⟨⟨hperm, ⟨Rall, hRall⟩⟩, hts'⟩ := hv
    have ht := hts' t (by simpa using hl)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨⟨h1, h8⟩, hC⟩ := ht
    split at hC
    · rename_i Rs C hRs hCp
      obtain ⟨fab, asns, rfl, hlen, hd2, hfab, hasns, hcls⟩ := hp
      have hx := paths_explore Rs [C] _ dFU 0 hC fab asns
        (fab_accept fab (by omega) (fun a ha => (hfab a ha).2)) hasns
      have hCt : C.find (AsPath.render ((64500 :: asns).map AsSet.single).toArray) = true := by
        have := (hcls t h1 h8).mpr rfl
        unfold regexFind at this; rw [hCp] at this
        simpa [pure, Except.pure] using this
      generalize AsPath.render ((64500 :: asns).map AsSet.single).toArray = w at hx hCt
      generalize hs : AsPath.render ((fab ++ 64500 :: asns).map AsSet.single).toArray = s at hx
      simp only [List.map_cons, List.map_nil, List.headD_cons, hCt, Bool.not_true, Bool.false_or,
        List.any_eq_true, List.mem_map, id_eq] at hx
      obtain ⟨_, ⟨R, hR, rfl⟩, hRt⟩ := hx
      obtain ⟨W, hwmem, hpi⟩ := mem_parseAll hRs hR
      have hwkey := (List.mem_filter.mp hwmem).1
      simp only [listKey, List.map_map, List.mem_map, Function.comp] at hwkey
      obtain ⟨line, hline, hlre⟩ := hwkey
      unfold AsPathAccessList.permits
      rw [hs]
      simp only
      rw [← Array.forIn_toList]
      have := forIn_true s l.lines.toList
        (by
          intro x hx
          have := hperm (x.action == .permit, x.regex) (by simp [listKey]; exact ⟨x, Array.mem_toList_iff.mp hx, rfl, rfl⟩)
          simpa using this)
        (by
          intro x hx
          obtain ⟨R, hR⟩ := parse_of_parseAll hRall x.regex (by simp [listKey]; exact ⟨x, Array.mem_toList_iff.mp hx, rfl⟩)
          exact ⟨R.find s, by simp [regexFind, hR, pure, Except.pure]⟩)
        ⟨line, hline, by rw [hlre]; simp [regexFind, hpi, hRt, pure, Except.pure]⟩
      rw [this]
      rfl
    · cases hC
  · cases hl

end FT
