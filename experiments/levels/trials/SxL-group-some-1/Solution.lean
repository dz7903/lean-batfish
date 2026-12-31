import spec.Model

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- With three sites and two levels, no edge from `i3-2` (whose IKE group is `GROUP5`) protects. -/
theorem i32_unprotected :
    (topology (configs 3 2)).all (fun e => e.initiator.host != "i3-2" || !e.session.protects) = true := by
  native_decide

theorem no_same_level_tunnels :
    ¬ (∀ sites levels : Nat, 2 ≤ sites →
      SameLevelTunnels (configs sites levels) (innerNetworks sites levels)) := by
  intro h
  obtain ⟨b, _, _, _, e, he, f, _, hi, _, _, _, hp, _⟩ :=
    h 3 2 (by decide) { gateway := "i3-2", site := 3, level := 2 } (by decide)
  have := (Array.all_eq_true_iff_forall_mem.mp i32_unprotected) e he
  simp [hi] at this
  simp [this] at hp

end Company
