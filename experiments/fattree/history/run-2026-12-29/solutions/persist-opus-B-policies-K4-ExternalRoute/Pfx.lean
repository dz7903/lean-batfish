import LeanBatfish
import experiments.fattree.spec.Spec

/-!
# Prefix lists on a class of destinations

The lines of the prefix lists decide on the first octet of the address (or exclude it), and the
classes of destinations are unions of first octets: what a prefix list says of a prefix of a class
is computed octet by octet (`plVal`, `plVal_sound`).
-/

namespace Trial

open LeanBatfish Company


theorem or_low {a k : Nat} (h : a < 2 ^ k) : a ||| (2 ^ k - 1) = 2 ^ k - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < k
  · simp [hi]
  · simp only [hi, decide_false, Bool.or_false]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))

/-- `X ||| M` when `M` fills the low 24 bits. -/
theorem or_split {X M : Nat} (hM : M % (2 ^ 24) = (2 ^ 24) - 1) :
    X ||| M = (X / (2 ^ 24) ||| M / (2 ^ 24)) * (2 ^ 24) + ((2 ^ 24) - 1) := by
  have h1 := Nat.div_add_mod (X ||| M) (2 ^ 24)
  rw [Nat.or_div_two_pow, Nat.or_mod_two_pow, hM, or_low (Nat.mod_lt _ (by decide))] at h1
  rw [← h1, Nat.mul_comm]

/-- What a line says of prefixes whose first octet is `o` and length `len`. -/
def lineOct (L : RouteFilterLine) (o len : Nat) : Option Bool :=
  let m := L.ipWildcard.wildcardMask.toNat
  let a := L.ipWildcard.ip.bits.toNat
  if !L.lengthRange.contains len then some false
  else if (o ||| m / (2 ^ 24)) != (a / (2 ^ 24) ||| m / (2 ^ 24)) then some false
  else if m % (2 ^ 24) == (2 ^ 24) - 1 then some true
  else none

theorem lineOct_sound {L : RouteFilterLine} {o len : Nat} {b : Bool} (h : lineOct L o len = some b)
    {p : Prefix} (ho : p.addr.bits.toNat / (2 ^ 24) = o) (hl : p.len.val = len) :
    (L.ipWildcard.containsIp p.addr && L.lengthRange.contains p.len) = b := by
  unfold lineOct at h
  simp only at h
  split at h
  · rename_i hc; simp at h; subst h; simp only [Bool.not_eq_true'] at hc; rw [hl, hc]; simp
  · rename_i hlen
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hlen
    rw [hl, hlen, Bool.and_true]
    split at h
    · rename_i hne
      simp at h; subst h
      simp only [IpWildcard.containsIp, beq_eq_false_iff_ne, ne_eq]
      intro heq
      have := congrArg (fun u : UInt32 => u.toNat / (2 ^ 24)) heq
      simp only [UInt32.toNat_or] at this
      rw [Nat.or_div_two_pow, Nat.or_div_two_pow] at this
      rw [ho] at this
      simp [this] at hne
    · rename_i heq
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
      split at h
      · rename_i hm
        simp at h; subst h
        simp only [beq_iff_eq] at hm
        simp only [IpWildcard.containsIp, beq_iff_eq]
        rw [← UInt32.toNat_inj, UInt32.toNat_or, UInt32.toNat_or, or_split hm, or_split hm, ho, heq]
      · cases h

def permitsOct : List RouteFilterLine → Nat → Nat → Option Bool
  | [], _, _ => some false
  | L :: ls, o, len =>
    match lineOct L o len with
    | some true => some (L.action == .permit)
    | some false => permitsOct ls o len
    | none => none

theorem permitsOct_sound {p : Prefix} {o len : Nat} (ho : p.addr.bits.toNat / (2 ^ 24) = o) (hl : p.len.val = len) :
    ∀ (ls : List RouteFilterLine) (name : String) (b : Bool), permitsOct ls o len = some b →
      (⟨name, ⟨ls⟩⟩ : RouteFilterList).permits p = b := by
  intro ls name b h
  unfold RouteFilterList.permits
  simp only [List.find?_toArray]
  induction ls with
  | nil => simp [permitsOct] at h; simp [h]
  | cons L ls ih =>
    simp only [permitsOct] at h
    simp only [List.find?_cons]
    split at h
    · rename_i hv
      rw [lineOct_sound hv ho hl]; simp at h ⊢; exact h
    · rename_i hv
      rw [lineOct_sound hv ho hl]; exact ih h
    · cases h

/-- The first octets of class `d`. -/
def classOcts (d : Nat) : List Nat :=
  (List.range 256).filter fun o =>
    (o &&& (netmask (destBlock d).len).toNat / (2 ^ 24)) == (destBlock d).addr.bits.toNat / (2 ^ 24)

def classLens (d : Nat) : List Nat := (List.range 33).filter fun n => (destLengths d).1 ≤ n && n ≤ (destLengths d).2

def allSame : List (Option Bool) → Option Bool
  | [] => none
  | x :: rest => if rest.all (· == x) then x else none

theorem allSame_mem {xs : List (Option Bool)} {b : Bool} (h : allSame xs = some b) {x : Option Bool}
    (hx : x ∈ xs) : x = some b := by
  cases xs with
  | nil => simp [allSame] at h
  | cons y rest =>
    simp only [allSame] at h
    split at h
    · rename_i hall
      subst h
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · simpa using List.all_eq_true.mp hall x hx
    · cases h

/-- What prefix list `n` of `c` says of every prefix of class `d`, if it is the same for all. -/
def plVal (c : Configuration) (d : Nat) (n : String) : Option Bool :=
  match c.routeFilterLists.find? n with
  | none => none
  | some l => allSame ((classOcts d).flatMap fun o => (classLens d).map fun len => permitsOct l.lines.toList o len)

theorem netmask_small : ∀ d, 1 ≤ d → d ≤ 4 → (netmask (destBlock d).len).toNat % (2 ^ 24) = 0 ∧
    (destBlock d).addr.bits.toNat % (2 ^ 24) = 0 := by
  intro d h1 h4
  match d, h1, h4 with
  | 1, _, _ => decide
  | 2, _, _ => decide
  | 3, _, _ => decide
  | 4, _, _ => decide

theorem octet_mem {d : Nat} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) {p : Prefix} (hp : InDest d p) :
    p.addr.bits.toNat / (2 ^ 24) ∈ classOcts d ∧ p.len.val ∈ classLens d := by
  obtain ⟨hc, hl1, hl2⟩ := hp
  obtain ⟨hn, hb⟩ := netmask_small d hd1 hd4
  constructor
  · simp only [classOcts, List.mem_filter, List.mem_range, beq_iff_eq]
    refine ⟨?_, ?_⟩
    · have := p.addr.bits.toNat_lt; simp; omega
    · simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_true, beq_iff_eq] at hc
      have := congrArg (fun u : UInt32 => u.toNat / (2 ^ 24)) hc.2
      simp only [UInt32.toNat_and] at this
      rw [Nat.and_div_two_pow] at this
      exact this
  · simp only [classLens, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨p.len.isLt, hl1, hl2⟩

theorem plVal_sound {c : Configuration} {d : Nat} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) {n : String}
    {l : RouteFilterList} (hl : c.routeFilterLists.find? n = some l) {b : Bool} (hv : plVal c d n = some b)
    {p : Prefix} (hp : InDest d p) : l.permits p = b := by
  unfold plVal at hv
  rw [hl] at hv
  simp only at hv
  obtain ⟨ho, hlen⟩ := octet_mem hd1 hd4 hp
  have := allSame_mem hv (List.mem_flatMap.mpr ⟨_, ho, List.mem_map.mpr ⟨_, hlen, rfl⟩⟩)
  obtain ⟨name, ⟨ls⟩⟩ := l
  exact permitsOct_sound rfl rfl ls name b this

end Trial
