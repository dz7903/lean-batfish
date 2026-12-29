import experiments.fattree.runs.trial.RegexFacts
import experiments.fattree.runs.trial.PolicySound

/-!
# What the policies' guards say about the routes of the prefix

Lemmas to compute the value of the atomic guards of the network's policies: AS-path access
lists (`permits_eq`), the community-set match expressions (`csm_eval`), and the prefix list of
the network's own blocks (`permits_own`).
-/

namespace Company.Trial

open LeanBatfish

def aclLines (l : AsPathAccessList) : List (Bool × String) :=
  l.lines.toList.map fun ln => (ln.action == .permit, ln.regex)

def fmOpt : List (Bool × Bool) → Option Bool
  | [] => none
  | (a, m) :: rest => if m then some a else fmOpt rest

theorem forIn_acl (s : String) : ∀ (lines : List AsPathAccessListLine),
    (∀ ln ∈ lines, ∃ r, Regex.parse ln.regex = .ok r) →
    forIn lines ((none : Option Bool), ()) (fun line (_ : Option Bool × Unit) => (do
        let d ← regexFind line.regex s
        if d = true then pure (ForInStep.done (some (line.action == LineAction.permit), ()))
        else pure (ForInStep.yield (none, ())) : EvalM _)) =
    .ok (fmOpt (lines.map fun ln => (ln.action == .permit, findStr ln.regex s)), ())
  | [], _ => rfl
  | ln :: rest, h => by
    rw [List.forIn_cons, regexFind_eq s (h ln List.mem_cons_self)]
    have ih := forIn_acl s rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, fmOpt]
    cases hf : findStr ln.regex s
    · simp only [Bool.false_eq_true, ite_false]
      simpa [bind, Except.bind, pure, Except.pure] using ih
    · simp [bind, Except.bind, pure, Except.pure]

theorem fm_eq : ∀ l : List (Bool × Bool), (fmOpt l).getD false = firstMatch l
  | [] => rfl
  | (a, m) :: rest => by simp only [fmOpt, firstMatch]; cases m <;> simp [fm_eq rest]

theorem permits_eq (l : AsPathAccessList) (p : AsPath)
    (h : ∀ ln ∈ l.lines.toList, ∃ r, Regex.parse ln.regex = .ok r) :
    l.permits p = .ok (firstMatch ((aclLines l).map fun x => (x.1, findStr x.2 p.render))) := by
  unfold AsPathAccessList.permits
  dsimp only
  rw [← Array.forIn_toList, forIn_acl p.render l.lines.toList h]
  rw [← fm_eq]
  simp only [aclLines, List.map_map, Function.comp_def, bind, Except.bind]
  cases fmOpt _ <;> rfl

/-! ## Communities -/

/-- The value of a community-set match expression of the forms the network uses, from the
known membership of some communities. -/
def csmVal (known : Community → Option Bool) : CommunitySetMatchExpr → Option Bool
  | .hasCommunity (.is c) => known c
  | .acl lines => lines.toList.foldr (fun (a, e) rest =>
      match e with
      | .hasCommunity (.is c) => match known c with
        | some true => some (a == .permit)
        | some false => rest
        | none => none
      | _ => none) (some false)
  | _ => none

theorem anyM_is (cs : CommunitySet) (c0 : Community) :
    cs.toArray.anyM (fun c => (pure (c == c0) : EvalM Bool)) = .ok (cs.contains c0) := by
  simp only [CommunitySet.contains]
  rw [← Array.anyM_toList]
  have : cs.toArray.contains c0 = cs.toArray.toList.contains c0 := by simp
  rw [this]
  induction cs.toArray.toList with
  | nil => rfl
  | cons a l ih =>
    simp only [List.anyM, List.contains_cons]
    cases h : (a == c0)
    · have : (c0 == a) = false := by simp at h ⊢; exact fun e => h e.symm
      simp only [pure, Except.pure, bind, Except.bind, this, Bool.false_or]
      exact ih
    · have : (c0 == a) = true := by simp at h ⊢; exact h.symm
      simp [pure, Except.pure, bind, Except.bind, this]

theorem csm_sound (known : Community → Option Bool) (comms : CommunitySet)
    (hk : ∀ c b, known c = some b → comms.contains c = b) (ctx : CommunityContext) (fuel : Nat) :
    ∀ e b, csmVal known e = some b → CommunitySetMatchExpr.eval ctx (fuel + 3) e comms = .ok b := by
  intro e b he
  match e with
  | .hasCommunity (.is c) =>
    simp only [csmVal] at he
    simp only [CommunitySetMatchExpr.eval, CommunityMatchExpr.eval]
    rw [anyM_is, hk c b he]
  | .acl lines =>
    simp only [CommunitySetMatchExpr.eval, CommunityMatchExpr.eval]
    rw [← Array.forIn_toList]
    simp only [csmVal] at he
    revert he
    generalize lines.toList = ls
    intro he
    induction ls generalizing b with
    | nil => simp at he; subst he; rfl
    | cons x rest ih =>
      obtain ⟨a, e'⟩ := x
      simp only [List.foldr_cons] at he
      rw [List.forIn_cons]
      split at he
      · rename_i c
        dsimp only
        rw [anyM_is]
        split at he
        · rename_i hc; rw [hk c true hc]; simp at he; subst he; simp [bind, Except.bind, pure, Except.pure]
        · rename_i hc; rw [hk c false hc]
          have := ih b he
          simpa [bind, Except.bind, pure, Except.pure] using this
        · cases he
      · cases he
  | .hasCommunity (.inSet _) | .hasCommunity (.matchAll _) | .hasCommunity (.matchAny _)
  | .hasCommunity (.not _) | .hasCommunity (.regex _ _) | .hasCommunity (.reference _)
  | .hasCommunity .allStandard | .hasCommunity .allExtended | .hasCommunity .allLarge
  | .hasCommunity (.acl _) | .hasCommunity (.standardHigh _) | .hasCommunity (.standardLow _)
  | .hasCommunity .routeTargetExtended | .hasCommunity .siteOfOriginExtended
  | .hasCommunity .vpnDistinguisherExtended | .hasCommunity (.opaqueExtended _ _)
  | .hasCommunity (.extendedGlobalAdmin _) | .hasCommunity (.extendedGlobalAdminHigh _)
  | .hasCommunity (.extendedGlobalAdminLow _) | .hasCommunity (.extendedLocalAdmin _)
  | .hasSize _ | .matchAll _ | .matchAny _ | .not _ | .regex _ _ | .reference _ =>
    simp [csmVal] at he

/-! ## The network's own blocks -/

theorem and_of_or_not (x a nm : UInt32) (h : (x ||| ~~~nm) = ((a &&& ~~~(~~~nm)) ||| ~~~nm)) :
    (x &&& nm) = (a &&& nm) := by
  apply UInt32.toBitVec_inj.mp
  have h := congrArg UInt32.toBitVec h
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not] at *
  ext i hi
  have e := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and] at *
  simp only [BitVec.getElem_and]
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  cases hx : x.toBitVec.getLsbD i <;> cases ha : a.toBitVec.getLsbD i <;>
    cases hn : nm.toBitVec.getLsbD i <;> simp_all

def ownCheck (l : RouteFilterList) : Bool :=
  l.permitRanges.all fun r => ownBlocks.any fun q =>
    r.subset (NetRange.under q 0 32) && (q.addr.bits &&& netmask q.len) == q.addr.bits

theorem permits_own {l : RouteFilterList} {p : Prefix} (hp : External p) (hc : ownCheck l = true) :
    l.permits p = false := by
  cases h : l.permits p
  · rfl
  · exfalso
    obtain ⟨r, hr, hm⟩ := RouteFilterList.permits_bound h
    simp only [ownCheck, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨q, hq, hsub, hbits⟩ := hc r hr
    have hm' := NetRange.mem_of_subset hm hsub
    simp only [NetRange.mem, NetRange.under, IpWildcard.containsIp, IpWildcard.ofPrefix, IpWildcard.make,
      SubRange.contains, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm'
    obtain ⟨hw, hl1, _⟩ := hm'
    have hand := and_of_or_not _ _ _ hw
    have := hp q hq
    simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne] at this
    rcases this with h1 | h1
    · exact h1 (by simp at hl1 ⊢; omega)
    · exact h1 (by rw [hand, hbits])

/-! ## Access lists -/

/-- The path's AS after `64500` are of class `t` only. -/
def OfClassW (t : Nat) (asns : List Nat) : Prop :=
  ∀ u, 1 ≤ u → u ≤ 6 → (findStr (classRegex u) (AsPath.render (pathOf [] asns)) = true ↔ u = t)

def aclVal (t : Nat) (wan : Bool) : AclM → Option Bool
  | .isC u => if u ∈ [1, 2, 3, 4, 5, 6] then some (u == t) else none
  | .notC u => if u ∈ [1, 2, 3, 4, 5, 6] then some (u != t) else none
  | .internal => if wan then some false else none
  | .known => some true
  | .anyOf sets => if (sets.map (·.1)).contains t then some true else none

/-- The checks of the classes, done once. -/
def classChecks : Bool :=
  [1, 2, 3, 4, 5, 6].all fun u => checkStrs [classRegex u] [classRegex u] (fun _ z w => z == w)

theorem zip_fm (lines : List (Bool × String)) (Z c' : String) :
    firstMatch ((lines.map (·.1)).zip ((lines.map (fun x => x.2) ++ [c']).map fun s => findStr s Z)) =
      firstMatch (lines.map fun x => (x.1, findStr x.2 Z)) := by
  induction lines with
  | nil => rfl
  | cons x rest ih => simp only [List.map_cons, List.cons_append, List.zip_cons_cons, firstMatch]; rw [← ih]

theorem getD_last (lines : List (Bool × String)) (Z c : String) :
    ((lines.map (·.2) ++ [c]).map fun s => findStr s Z).getD lines.length false = findStr c Z := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem zip_fm' (lines : List (Bool × String)) (Z : String) :
    firstMatch ((lines.map (·.1)).zip ((lines.map (·.2)).map fun s => findStr s Z)) =
      firstMatch (lines.map fun x => (x.1, findStr x.2 Z)) := by
  induction lines with
  | nil => rfl
  | cons x rest ih => simp only [List.map_cons, List.zip_cons_cons, firstMatch]; rw [← ih]

theorem fm_true (lines : List (Bool × String)) (Z : String) (hp : ∀ x ∈ lines, x.1 = true)
    (h : ∃ x ∈ lines, findStr x.2 Z = true) : firstMatch (lines.map fun x => (x.1, findStr x.2 Z)) = true := by
  induction lines with
  | nil => simp at h
  | cons y rest ih =>
    simp only [List.map_cons, firstMatch]
    split
    · exact hp y List.mem_cons_self
    · rename_i hy
      apply ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      obtain ⟨x, hx, hxf⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd hxf hy
      · exact ⟨x, hx, hxf⟩

theorem acl_sound {lines : List (Bool × String)} {m : AclM} (hv : verifyAcl lines m = true)
    (hcl : classChecks = true) {t : Nat} (ht1 : 1 ≤ t) (ht6 : t ≤ 6) {wan : Bool}
    {pre asns : List Nat} (hpre : PreOk pre) (hasns : AsnsOk asns) (hcls : OfClassW t asns)
    (hwan : wan = true → pre = []) {b : Bool} (hb : aclVal t wan m = some b) :
    firstMatch (lines.map fun x => (x.1, findStr x.2 (AsPath.render (pathOf pre asns)))) = b := by
  have cls : ∀ u, u ∈ [1, 2, 3, 4, 5, 6] → findStr (classRegex u) (AsPath.render (pathOf pre asns)) = (u == t) := by
    intro u hu
    have hc : checkStrs [classRegex u] [classRegex u] (fun _ z w => z == w) = true := by
      simp only [classChecks, List.all_eq_true] at hcl; exact hcl u hu
    rw [class_check u hc pre asns hpre hasns]
    have hu' : 1 ≤ u ∧ u ≤ 6 := by simp at hu; omega
    have := hcls u hu'.1 hu'.2
    cases h : findStr (classRegex u) (AsPath.render (pathOf [] asns))
    · have : u ≠ t := fun e => by simp [this.mpr e] at h
      simp [this]
    · simp [this.mp h]
  match m with
  | .isC u =>
    simp only [aclVal] at hb
    split at hb
    · rename_i hu
      simp only [Option.some.injEq] at hb; subst hb
      have := check_sound hv pre asns hpre hasns
      simp only [beq_iff_eq] at this
      rw [zip_fm lines _ (classRegex u), getD_last] at this
      rw [this, cls u hu]
    · cases hb
  | .notC u =>
    simp only [aclVal] at hb
    split at hb
    · rename_i hu
      simp only [Option.some.injEq] at hb; subst hb
      have := check_sound hv pre asns hpre hasns
      simp only [beq_iff_eq] at this
      rw [zip_fm lines _ (classRegex u), getD_last] at this
      rw [this, cls u hu]; simp [bne]
    · cases hb
  | .internal =>
    simp only [aclVal] at hb
    split at hb
    · rename_i hw
      simp only [Option.some.injEq] at hb; subst hb
      have hp0 := hwan hw
      subst hp0
      have := check_sound hv [] asns hpre hasns
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at this
      rw [← zip_fm']; exact this
    · cases hb
  | .known =>
    simp only [aclVal, Option.some.injEq] at hb; subst hb
    have ht : t ∈ [1, 2, 3, 4, 5, 6] := by simp; omega
    have hv' : checkStrs (lines.map (·.2) ++ [classRegex t]) []
        (fun _ z _ => !z.getD lines.length false || firstMatch ((lines.map (·.1)).zip z)) = true := by
      simp only [verifyAcl, List.all_eq_true] at hv; exact hv t ht
    have := check_sound hv' pre asns hpre hasns
    rw [zip_fm lines _ (classRegex t), getD_last, cls t ht] at this
    simpa using this
  | .anyOf sets =>
    simp only [aclVal] at hb
    split at hb
    · rename_i hts
      simp only [Option.some.injEq] at hb; subst hb
      simp only [verifyAcl, Bool.and_eq_true, List.all_eq_true] at hv
      obtain ⟨hperm, hsets⟩ := hv
      obtain ⟨⟨t', S⟩, hmem, rfl⟩ : ∃ x ∈ sets, x.1 = t := by simpa using hts
      have h2 := hsets _ hmem
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hlt, hchk⟩ := h2
      have ht : t' ∈ [1, 2, 3, 4, 5, 6] := by simp; omega
      have := check_sound hchk pre asns hpre hasns
      simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil] at this
      rw [show ((S.map fun k => findStr (lines.getD k (false, "")).2 (AsPath.render (pathOf pre asns))) ++
          [findStr (classRegex t') (AsPath.render (pathOf pre asns))]).getD S.length false =
          findStr (classRegex t') (AsPath.render (pathOf pre asns)) by simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]] at this
      rw [cls t' ht] at this
      simp only [Prod.fst, beq_self_eq_true, Bool.not_true, Bool.false_or] at this
      rw [List.take_left' (by simp)] at this
      obtain ⟨bb, hb1, hb2⟩ := List.any_eq_true.mp this
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb1
      have hkl : k < lines.length := hlt k hk
      apply fm_true _ _ (fun x hx => by simpa using hperm x hx)
      refine ⟨lines[k], List.getElem_mem hkl, ?_⟩
      simpa [List.getD_eq_getElem?_getD, hkl] using hb2
    · cases hb

/-! ## The facts of a configuration -/

def knownComm (wan : Bool) (c : Community) : Option Bool :=
  if wan then (if c == externalTag || c == downTag then some false else none)
  else (if c == externalTag then some true else none)

def factsFor (table : List (List (Bool × String) × AclM)) (c : Configuration) (t : Nat) (wan : Bool) : Facts where
  asl name := match c.asPathAccessLists.find? name with
    | some l => if (aclLines l).all (fun x => (Regex.parse x.2).toOption.isSome) then
        (table.lookup (aclLines l)).bind (aclVal t wan) else none
    | none => none
  csm name := (c.communitySetMatchExprs.find? name).bind (csmVal (knownComm wan))
  pfx name := match c.routeFilterLists.find? name with
    | some l => if ownCheck l then some false else none
    | none => none

/-- What the facts need of the original route. -/
def RouteOk (t : Nat) (wan : Bool) (p : Prefix) (r : Route) : Prop :=
  External p ∧ r.network = p ∧
  (∃ pre asns, r.asPath = pathOf pre asns ∧ PreOk pre ∧ AsnsOk asns ∧ OfClassW t asns ∧ (wan = true → pre = [])) ∧
  (∀ c b, knownComm wan c = some b → r.communities.contains c = b)

theorem lookup_mem {table : List (List (Bool × String) × AclM)} {k : List (Bool × String)} {m : AclM}
    (h : table.lookup k = some m) : (k, m) ∈ table := by
  induction table with
  | nil => simp at h
  | cons x rest ih =>
    obtain ⟨k', m'⟩ := x
    simp only [List.lookup_cons] at h
    split at h
    · rename_i hk; simp at h hk; subst h; subst hk; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem factsOk_of {table : List (List (Bool × String) × AclM)} (htab : table.all (fun x => verifyAcl x.1 x.2) = true)
    (hcl : classChecks = true) {c : Configuration} {t : Nat} (ht1 : 1 ≤ t) (ht6 : t ≤ 6) {wan : Bool}
    {p : Prefix} {ctx : Policy.Context} (hc : ctx.config = c) (hr : RouteOk t wan p ctx.original) :
    FactsOk c (factsFor table c t wan) ctx := by
  refine ⟨?_, ?_, ?_⟩
  · intro name b hb
    simp only [factsFor] at hb
    split at hb
    · rename_i l hl
      split at hb
      · rename_i hparse
        refine ⟨l, hl, ?_⟩
        rw [permits_eq]
        · obtain ⟨m, hm, hb'⟩ := Option.bind_eq_some_iff.mp hb
          have hv : verifyAcl (aclLines l) m = true := by
            simp only [List.all_eq_true] at htab; exact htab _ (lookup_mem hm)
          obtain ⟨pre, asns, hpath, hpre, hasns, hcls, hwp⟩ := hr.2.2.1
          rw [hpath]
          exact congrArg Except.ok (acl_sound hv hcl ht1 ht6 hpre hasns hcls hwp hb')
        · intro ln hln
          simp only [List.all_eq_true, aclLines, List.mem_map] at hparse
          have := hparse _ ⟨ln, hln, rfl⟩
          simp only at this
          cases hp : Regex.parse ln.regex with
          | ok r => exact ⟨r, rfl⟩
          | error e => simp [hp, Except.toOption] at this
      · cases hb
    · cases hb
  · intro name b hb
    simp only [factsFor] at hb
    obtain ⟨e, he, hb'⟩ := Option.bind_eq_some_iff.mp hb
    show CommunitySetMatchExpr.eval _ (255 + 1) _ _ = _
    unfold CommunitySetMatchExpr.eval
    simp only [he]
    exact csm_sound _ _ hr.2.2.2 _ 252 e b hb'
  · intro name b hb
    simp only [factsFor] at hb
    split at hb
    · rename_i l hl
      split at hb
      · rename_i ho
        simp at hb; subst hb
        refine ⟨l, hl, ?_⟩
        rw [hr.2.1]; exact permits_own hr.1 ho
      · cases hb
    · cases hb

end Company.Trial
