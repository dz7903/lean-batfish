import experiments.fattree.runs.trial.Good
import experiments.fattree.runs.trial.ChecksProof

/-!
# The session facts, from `QsortMem` and the computed checks
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

attribute [local irreducible] network

def GoodS (S : List Nat) (v : Fin n) (r : Route) : Prop :=
  InClass (cls S (isCoreB v)) (tierRank v) r

theorem cls_congr {S S' : List Nat} (h : ∀ t, t ∈ S ↔ t ∈ S') : cls S = cls S' := by
  funext core x
  unfold cls
  congr 1
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨t, ht, h'⟩ => ⟨t, (h t).mp ht, h'⟩, fun ⟨t, ht, h'⟩ => ⟨t, (h t).mpr ht, h'⟩⟩

theorem cls_other {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) {x : Community}
    (hx : ∀ t ∈ List.range' 1 8, (x == tenantTag t) = false) (h1 : (x == externalTag) = false)
    (h2 : (x == downTag) = false) (core : Bool) : cls S core x = false := by
  have := annν_other hS hx
  unfold cls; unfold annν at this
  simp [h1, h2, this]

theorem tt_ext : ∀ t ∈ List.range' 1 8, (tenantTag t == externalTag) = false := by decide
theorem tt_down : ∀ t ∈ List.range' 1 8, (tenantTag t == downTag) = false := by decide

theorem cls_tenant {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) {t : Nat} (ht : 1 ≤ t ∧ t ≤ 8)
    (core : Bool) : cls S core (tenantTag t) = decide (t ∈ S) := by
  have hm : t ∈ List.range' 1 8 := by simp; omega
  have h1 : (tenantTag t == externalTag) = false := tt_ext t hm
  have h2 : (tenantTag t == downTag) = false := tt_down t hm
  have := annν_tenant hS ht
  unfold cls; unfold annν at this
  simp [h1, h2, this]

theorem goodS_req {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) {v : Fin n} {r : Route}
    (h : GoodS S v r) : (communitiesOf r).contains externalTag = true ∧ ForTenants S r := by
  refine ⟨?_, fun t h1 h8 => ?_⟩
  · have := h.comms externalTag (by decide)
    show r.communities.contains externalTag = true
    rw [this]; simp [cls]
  · have := h.comms (tenantTag t)
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨t, by simp; omega, rfl⟩)))
    show r.communities.contains (tenantTag t) = true ↔ t ∈ S
    rw [this, cls_tenant hS ⟨h1, h8⟩]
    simp

theorem arr_cls (S : List Nat) (d : Bool) (x : Community) :
    ((S.map tenantTag).toArray.push externalTag ++ (if d = true then #[] else #[downTag])).contains x =
      cls S d x := by
  unfold cls
  rw [Bool.eq_iff_iff, Array.contains_iff_mem]
  have hany : S.any (fun t => x == tenantTag t) = true ↔ x ∈ List.map tenantTag S := by
    rw [List.any_eq_true, List.mem_map]
    constructor
    · rintro ⟨t, ht, h⟩; exact ⟨t, ht, (beq_iff_eq.mp h).symm⟩
    · rintro ⟨t, ht, h⟩; exact ⟨t, ht, beq_iff_eq.mpr h.symm⟩
  cases d
  · simp only [Bool.false_eq_true, if_false, Array.mem_append, Array.mem_push, List.mem_toArray,
      Bool.or_eq_true, beq_iff_eq, Bool.not_false, Bool.true_and, hany, List.mem_singleton,
      Array.mem_singleton]
    simp only [or_comm, or_left_comm, or_assoc]
  · simp only [if_true, Array.append_empty, Array.mem_push, List.mem_toArray, Bool.or_eq_true,
      beq_iff_eq, Bool.not_true, Bool.false_and, Bool.false_eq_true, or_false, hany]
    exact Or.comm

theorem rep_bgp (S : List Nat) (u : Fin n) : (rep S u).bgp.isSome = true := by
  unfold rep; rfl
theorem rep_gen (S : List Nat) (u : Fin n) : (rep S u).generated = false := by
  unfold rep; rfl
theorem rep_nr (S : List Nat) (u : Fin n) : (rep S u).nonRouting = false := by
  unfold rep; rfl
theorem rep_path (S : List Nat) (u : Fin n) : (rep S u).asPath = #[] := by
  unfold rep; rfl

theorem rep_comms (S : List Nat) (u : Fin n) : (rep S u).communities = CommunitySet.ofArray
    ((S.map tenantTag).toArray.push externalTag ++
      (if isCoreB u = true then #[] else #[downTag])) := by
  unfold rep; rfl
theorem rep_class (hq : QsortMem) (S : List Nat) (u : Fin n) :
    InClass (cls S (isCoreB u)) (tierRank u) (rep S u) := by
  refine ⟨rep_bgp S u, rep_gen S u, rep_nr S u, fun x _ => ?_, fun st hst => ?_⟩
  · rw [rep_comms, contains_ofArray hq, arr_cls]
  · intro a ha
    rw [rep_path] at hst
    simp at hst

/-! ## The checks -/

def canonLists : List (List Nat) :=
  (List.range' 1 8).map (fun t => [t]) ++
    (List.range' 1 8).flatMap fun t => ((List.range' 1 8).filter (t < ·)).map fun t' => [t, t']

def atomsAll : Bool := (List.finRange n).all fun v => atomsOk network.routers[v].config

def wanAll (S : List Nat) : Bool :=
  (List.finRange n).all fun v => network.routers[v].externalPeers.all fun e =>
    asRank e.2.localAs == tierRank v &&
      wanPipe network.routers[v].config e.2.localEnd.af.importPolicy S (cls S (isCoreB v))


end FatTree.Exits.K40.Trial
