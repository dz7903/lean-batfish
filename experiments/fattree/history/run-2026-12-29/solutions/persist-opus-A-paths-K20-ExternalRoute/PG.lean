import experiments.fattree.runs.trial.Facts
import experiments.fattree.spec.Spec

/-!
# Possible values of the guards

Community guards from the membership of the fabric's marks (`cmRef_sound`), prefix guards on
prefixes outside the fabric (`rflOut_sound`), AS-path guards from possible values of their
regexes (`plAbs_sound`).
-/

namespace FT

open LeanBatfish LeanBatfish.Policy

/-! ## Communities -/

def memOf (down ext : Bool) (c : Community) : Option Bool :=
  if c = FatTree.downTag then some down
  else if c = FatTree.externalTag then some ext
  else if c = Bgp.noExport then some false
  else if c = Bgp.noAdvertise then some false
  else none

def cmIs (mem : Community → Option Bool) : CommunitySetMatchExpr → Option Bool
  | .hasCommunity (.is x) => mem x
  | _ => none

def aclAbs (mem : Community → Option Bool) : List (LineAction × CommunitySetMatchExpr) → Option Bool
  | [] => some false
  | (a, e) :: rest => match cmIs mem e with
    | some true => some (a == .permit)
    | some false => aclAbs mem rest
    | none => none

def cmShape (mem : Community → Option Bool) : CommunitySetMatchExpr → Option Bool
  | .hasCommunity (.is x) => mem x
  | .acl lines => aclAbs mem lines.toList
  | _ => none

def cmRef (c : Configuration) (mem : Community → Option Bool) (name : String) : Option Bool :=
  match c.communitySetMatchExprs.find? name with
  | some e => cmShape mem e
  | none => none

theorem any_eq_contains (cs : CommunitySet) (x : Community) :
    cs.toArray.any (fun c => c == x) = cs.contains x := by
  apply Bool.eq_iff_iff.mpr
  rw [Array.any_eq_true, contains_iff]
  constructor
  · rintro ⟨i, hi, h⟩; simp at h; rw [← h]; exact Array.getElem_mem hi
  · intro h
    obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.mp h
    exact ⟨i, hi, by simp [he]⟩

theorem eval_hasIs (cc : CommunityContext) (n : Nat) (x : Community) (cs : CommunitySet) :
    CommunitySetMatchExpr.eval cc (n+2) (.hasCommunity (.is x)) cs = .ok (cs.contains x) := by
  unfold CommunitySetMatchExpr.eval
  simp only
  have : (fun c => CommunityMatchExpr.eval cc (n+1) (.is x) c) = (fun c => (pure (c == x) : EvalM Bool)) := by
    funext c; unfold CommunityMatchExpr.eval; rfl
  rw [this, Array.anyM_pure, any_eq_contains]
  rfl

theorem cmIs_sound (cc : CommunityContext) (mem : Community → Option Bool) (cs : CommunitySet)
    (hmem : ∀ x b, mem x = some b → cs.contains x = b) (e : CommunitySetMatchExpr) (v : Bool)
    (h : cmIs mem e = some v) (n : Nat) : CommunitySetMatchExpr.eval cc (n+2) e cs = .ok v := by
  unfold cmIs at h
  split at h
  · rw [eval_hasIs, hmem _ _ h]
  · cases h

theorem cmRef_sound (c : Configuration) (mem : Community → Option Bool) (cs : CommunitySet)
    (hmem : ∀ x b, mem x = some b → cs.contains x = b) (name : String) (v : Bool)
    (h : cmRef c mem name = some v) :
    CommunitySetMatchExpr.eval ⟨c, cs⟩ 256 (.reference name) cs = .ok v := by
  unfold cmRef at h
  split at h
  · rename_i e he
    unfold CommunitySetMatchExpr.eval
    simp only [he]
    unfold cmShape at h
    split at h
    · rw [eval_hasIs, hmem _ _ h]
    · rename_i lines
      unfold CommunitySetMatchExpr.eval
      simp only
      rw [← Array.forIn_toList]
      generalize lines.toList = l at h
      induction l generalizing v with
      | nil => simp [aclAbs] at h; subst h; rfl
      | cons x rest ih =>
        obtain ⟨a, e'⟩ := x
        simp only [aclAbs] at h
        split at h
        · rename_i hb
          simp only [Option.some.injEq] at h; subst h
          simp [List.forIn_cons, cmIs_sound _ mem cs hmem e' true hb 252, bind, Except.bind, pure, Except.pure]
        · rename_i hb
          have := ih v h
          simp only [List.forIn_cons, cmIs_sound _ mem cs hmem e' false hb 252]
          simpa [bind, Except.bind, pure, Except.pure] using this
        · cases h
    · cases h
  · cases h

/-! ## Prefixes outside the fabric -/

theorem and_eq_of_or_eq (a b m nm : UInt32) (h : (a ||| m) = (b ||| m)) (hm : (m &&& nm) = 0) :
    (a &&& nm) = (b &&& nm) := by
  have h' := congrArg (· &&& nm) h
  rw [← UInt32.toBitVec_inj] at h' hm ⊢
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.and_or_distrib_right] at h' hm ⊢
  rw [hm] at h'
  simpa using h'

/-- Every permit line of the list lies within a block of the fabric. -/
def rflOut (l : RouteFilterList) : Bool :=
  l.lines.all fun line => line.action != .permit || FatTree.fabricBlocks.any fun q =>
    q.len.val ≤ line.lengthRange.lo && (line.ipWildcard.wildcardMask &&& netmask q.len) == 0 &&
      (line.ipWildcard.ip.bits &&& netmask q.len) == q.addr.bits

theorem rflOut_sound (l : RouteFilterList) (hl : rflOut l = true) (p : Prefix) (hp : FatTree.External p) :
    l.permits p = false := by
  unfold RouteFilterList.permits
  split
  · rename_i line hf
    have hmem := Array.mem_of_find?_eq_some hf
    have hsat := Array.find?_some hf
    simp only [Bool.and_eq_true] at hsat
    unfold rflOut at hl
    simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
    rcases hl line hmem with h | ⟨q, hq, ⟨hlen, hm⟩, hip⟩
    · cases ha : line.action <;> simp_all
    · exfalso
      have hc : q.containsPrefix p = true := by
        unfold Prefix.containsPrefix Prefix.containsIp
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        have hlr := hsat.2
        unfold SubRange.contains at hlr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlr
        refine ⟨by rw [Fin.le_def]; omega, ?_⟩
        have hci := hsat.1
        unfold IpWildcard.containsIp at hci
        simp only [beq_iff_eq] at hci
        rw [and_eq_of_or_eq _ _ _ _ hci hm, hip]
      rw [hp q hq] at hc; cases hc
  · rfl

/-! ## AS paths -/

def plAbs (rv : String → List Bool) : List AsPathAccessListLine → List Bool
  | [] => [false]
  | line :: rest => (if true ∈ rv line.regex then [line.action == .permit] else []) ++
      (if false ∈ rv line.regex then plAbs rv rest else [])

theorem plAbs_sound (rv : String → List Bool) (l : AsPathAccessList) (path : AsPath)
    (h : ∀ line ∈ l.lines, ∃ v ∈ rv line.regex, regexFind line.regex path.render = .ok v) :
    ∃ v ∈ plAbs rv l.lines.toList, l.permits path = .ok v := by
  unfold AsPathAccessList.permits
  simp only
  rw [← Array.forIn_toList]
  have h' : ∀ line ∈ l.lines.toList, ∃ v ∈ rv line.regex, regexFind line.regex path.render = .ok v :=
    fun line hl => h line (Array.mem_toList_iff.mp hl)
  generalize l.lines.toList = ls at h'
  induction ls with
  | nil => exact ⟨false, by simp [plAbs], rfl⟩
  | cons line rest ih =>
    obtain ⟨v, hv, hf⟩ := h' line List.mem_cons_self
    obtain ⟨w, hw, hrest⟩ := ih (fun x hx => h' x (List.mem_cons_of_mem _ hx))
    cases v with
    | true =>
      refine ⟨line.action == .permit, ?_, ?_⟩
      · simp [plAbs, hv]
      · simp [List.forIn_cons, hf, bind, Except.bind, pure, Except.pure]
    | false =>
      refine ⟨w, ?_, ?_⟩
      · simp [plAbs, hv, hw]
      · simp only [List.forIn_cons, hf]
        simpa [bind, Except.bind, pure, Except.pure] using hrest

end FT
