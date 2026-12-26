import experiments.fattree.spec.Spec
import LeanBatfishLib

/-!
# The cores' prefix list of the fabric's blocks refuses an external prefix
-/

namespace FatTree.Exits.K20.Sol

open LeanBatfish

/-- The prefix list `FABRIC` of the cores' `FROM-WAN` import policy, as configured. -/
def fabricList : RouteFilterList :=
  { name := "FABRIC",
    lines := #[{ action := LineAction.permit,
                 ipWildcard := { ip := { bits := 167772160 }, wildcardMask := 16777215 },
                 lengthRange := { lo := 8, hi := 32 } },
               { action := LineAction.permit,
                 ipWildcard := { ip := { bits := 2886729728 }, wildcardMask := 1048575 },
                 lengthRange := { lo := 12, hi := 32 } },
               { action := LineAction.permit,
                 ipWildcard := { ip := { bits := 1681915904 }, wildcardMask := 4194303 },
                 lengthRange := { lo := 10, hi := 32 } },
               { action := LineAction.permit,
                 ipWildcard := { ip := { bits := 3323068416 }, wildcardMask := 131071 },
                 lengthRange := { lo := 15, hi := 32 } }] }

theorem bits_of_or (x m c k : UInt32)
    (hbv : ∀ b : BitVec 32, (b ||| m.toBitVec) = (c.toBitVec ||| m.toBitVec) →
      (b &&& k.toBitVec) = c.toBitVec)
    (h : (x ||| m) = (c ||| m)) : (x &&& k) = c := by
  apply UInt32.toBitVec_inj.mp
  have := congrArg UInt32.toBitVec h
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or] at this ⊢
  exact hbv _ this

theorem fab1 (x : UInt32) (h : (x ||| 16777215) = (167772160 ||| 16777215)) :
    (x &&& 4278190080) = 167772160 :=
  bits_of_or x _ _ _ (by intro b; simp only [UInt32.toBitVec_ofNat]; crush) h
theorem fab2 (x : UInt32) (h : (x ||| 1048575) = (2886729728 ||| 1048575)) :
    (x &&& 4293918720) = 2886729728 :=
  bits_of_or x _ _ _ (by intro b; simp only [UInt32.toBitVec_ofNat]; crush) h
theorem fab3 (x : UInt32) (h : (x ||| 4194303) = (1681915904 ||| 4194303)) :
    (x &&& 4290772992) = 1681915904 :=
  bits_of_or x _ _ _ (by intro b; simp only [UInt32.toBitVec_ofNat]; crush) h
theorem fab4 (x : UInt32) (h : (x ||| 131071) = (3323068416 ||| 131071)) :
    (x &&& 4294836224) = 3323068416 :=
  bits_of_or x _ _ _ (by intro b; simp only [UInt32.toBitVec_ofNat]; crush) h

/-- An external prefix is not in the list `FABRIC`. -/
theorem fabricList_permits {p : Prefix} (hp : External p) : fabricList.permits p = false := by
  have e1 := hp _ (List.mem_cons_self ..)
  have e2 := hp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have e3 := hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have e4 := hp _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_self ..))))
  have k1 : (Prefix.make (Ip.ofOctets 10 0 0 0) ⟨8, by decide⟩) = ⟨⟨167772160⟩, ⟨8, by decide⟩⟩ := by decide
  have k2 : (Prefix.make (Ip.ofOctets 172 16 0 0) ⟨12, by decide⟩) = ⟨⟨2886729728⟩, ⟨12, by decide⟩⟩ := by decide
  have k3 : (Prefix.make (Ip.ofOctets 100 64 0 0) ⟨10, by decide⟩) = ⟨⟨1681915904⟩, ⟨10, by decide⟩⟩ := by decide
  have k4 : (Prefix.make (Ip.ofOctets 198 18 0 0) ⟨15, by decide⟩) = ⟨⟨3323068416⟩, ⟨15, by decide⟩⟩ := by decide
  have m8 : netmask 8 = 4278190080 := by decide
  have m12 : netmask 12 = 4293918720 := by decide
  have m10 : netmask 10 = 4290772992 := by decide
  have m15 : netmask 15 = 4294836224 := by decide
  rw [k1] at e1; rw [k2] at e2; rw [k3] at e3; rw [k4] at e4
  simp only [Prefix.containsPrefix, Prefix.containsIp, m8, m12, m10, m15, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not, Fin.le_def] at e1 e2 e3 e4
  unfold RouteFilterList.permits
  rw [Array.find?_eq_none.mpr]
  intro line hline
  simp only [fabricList, List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hline
  rcases hline with rfl | rfl | rfl | rfl <;>
    simp only [IpWildcard.containsIp, SubRange.contains, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, not_and] <;> intro h hl
  · have := fab1 _ h; rcases e1 with h' | h'
    · omega
    · exact (h' this).elim
  · have := fab2 _ h; rcases e2 with h' | h'
    · omega
    · exact (h' this).elim
  · have := fab3 _ h; rcases e3 with h' | h'
    · omega
    · exact (h' this).elim
  · have := fab4 _ h; rcases e4 with h' | h'
    · omega
    · exact (h' this).elim

end FatTree.Exits.K20.Sol
