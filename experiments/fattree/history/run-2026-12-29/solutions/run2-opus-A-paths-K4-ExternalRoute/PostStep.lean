import experiments.fattree.runs.trial.Update

/-!
# What every update gives (`Post`)
-/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree

variable {p : Prefix} {t : Nat}

/-- No configured route is for a prefix outside the fabric. -/
theorem base_not_external (hp : External p) (i : Fin network.size) {c : Route}
    (hc : c ∈ network.routers[i].base) : c.network ≠ p := by
  intro he
  have h := shape i
  simp only [routerShapeB, Bool.and_eq_true, Array.all_eq_true'] at h
  obtain ⟨q, hq, hcq⟩ := List.any_eq_true.mp (h.2 c hc)
  rw [he, hp q hq] at hcq
  cases hcq

theorem resolvable_of_connected {i : Fin network.size} {rs : Array Route} {ip : Ip}
    (hc : connectedForB network.routers[i] ip = true) :
    Bgp.resolvable (Rib.ofRoutes (mainRib (network.routers[i].base ++ rs))) ip = true := by
  simp only [connectedForB, Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  obtain ⟨c, hc, ⟨⟨⟨⟨hnr, hnf⟩, ha⟩, hm⟩, hn⟩⟩ := hc
  exact resolvable_mainRib (mem_mainRib_zero (Array.mem_append_left _ hc) hnr ha hm) hnf
    (by decide) hn

/-- **What every update gives**, from its own invariant. -/
theorem post_of_update (hp : External p) (i : Fin network.size)
    (Y : network.system.States) (x : Input) (hx : ∀ a ∈ x, a.2.nextHopIp?.isSome = true)
    (hinv : Inv p t i (network.system.update i Y x)) : Post p i (network.system.update i Y x) := by
  obtain ⟨st, pr, hup, hpr, _, hbgp, hmain⟩ := update_parts (i := i) (Y := Y) hx
  rw [hup] at hinv ⊢
  have hres := resolvesB_of i
  simp only [resolvesB, Bool.and_eq_true, Array.all_eq_true'] at hres
  refine ⟨fun r hr hrp => ?_, fun l hl => ?_, fun e he => ?_⟩
  · obtain ⟨cands, _, hsel⟩ := Router.bgpStep_cands hpr hbgp
    have hbest := congrArg Prod.snd hsel
    simp only [] at hbest
    have hnr := (hinv.2.1 r hr hrp).1.2.2.2.1
    rw [hmain]
    refine isActive_mainRib (mem_mainRib_of_only
      (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hr, by simp [hnr]⟩)) hnr ?_)
    intro y hy hyn _
    rcases Array.mem_append.mp hy with hy | hy
    · exact absurd (hyn.trans hrp) (base_not_external hp i hy)
    · have hy := (Array.mem_filter.mp hy).1
      rw [hbest] at hy hr
      exact best_unique hy hr hyn
  · rw [hmain]; exact resolvable_of_connected (hres.1 l hl)
  · rw [hmain]; exact resolvable_of_connected (hres.2 e he)

end FatTree.Paths.K4.Trial
