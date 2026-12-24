import experiments.fattree.runs.trial.Step
import experiments.fattree.runs.trial.Run
import experiments.fattree.spec.Properties.EdgeValleyFree

/-!
# Edge routers converge to valley-free routes, for any network passing the facts
-/

namespace FatTree.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

variable {N : Network} {o : Nat} {D : Array Nat}

theorem valleyFree_of (F : Facts N o D) (i : Fin N.size) {r : Route} (g : GoodDst N o i r)
    (hlen : r.asPath.length = dist D i) : FatTree.ValleyFree N i r := by
  have R := F.router i i.isLt
  rw [chain_asPath_length g.chain] at hlen
  obtain ⟨L, hL, hph⟩ := chain_vf F.links F.h0 F.hup
    (fun u hu => (F.router u hu).tierAs) g.chain i.isLt hlen
  refine ⟨L ++ [tierN N i], ?_, upThenDown_of_phase hph⟩
  have hhost : hostOf N i = (rt N i).config.hostname := by rw [rt_fin]; rfl
  have hpt : pathTiers N i r = (List.mapM (segTier N) r.asPath.toList.reverse).bind
      (fun ts => (FatTree.tier (hostOf N i)).bind fun t => some (ts ++ [t])) := rfl
  rw [hpt, hL, hhost, R.tierHost]
  rfl

theorem init_inv (i : Fin N.size) : Inv N o i (N.init i) :=
  ⟨by simp [Network.init], by simp [Network.init]⟩

theorem eventually_valleyFree (F : Facts N o D) :
    N.system.EventuallyStable (Quiet N) N.init (EdgeValleyFree.Requirement N) := by
  intro ψ hψ env henv
  have henv' : ∀ t i, env t i = #[] := fun t i => henv t i
  -- The invariant, at all times.
  have hInv : ∀ s (k : Fin N.size), Inv N o k (N.system.run ψ env N.init s k) :=
    N.system.run_invariant_adm (Quiet N) (fun k x => Inv N o k x) N.init init_inv
      (fun i Y x hx hY => by
        have : x = #[] := hx
        subst this
        exact inv_step F i Y hY) ψ env henv
  -- Every router updates.
  obtain ⟨TU, hTU⟩ := eventually_step N.system ψ hψ env N.init
    (fun k x => Inv N o k x) (fun k x => Updated N k x) 0 (fun s _ k => hInv s k)
    (fun t i Y hY => by rw [henv' t i]; exact updated_step F i Y)
  -- Level by level, by distance.
  have hlev : ∀ m, ∃ T, ∀ s, T ≤ s → ∀ i : Fin N.size, dist D i < m →
      Sel D i (N.system.run ψ env N.init s i) := by
    intro m
    induction m with
    | zero => exact ⟨0, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨Tm, hTm⟩ := ih
      obtain ⟨T, hT⟩ := eventually_step N.system ψ hψ env N.init
        (fun k x => Inv N o k x ∧ Updated N k x ∧ (dist D k < m → Sel D k x))
        (fun k x => dist D k < m + 1 → Sel D k x) (max TU Tm)
        (fun s hs k => ⟨hInv s k, hTU s (by omega) k, hTm s (by omega) k⟩)
        (fun t i Y hY => by
          intro _
          rw [henv' t i]
          by_cases hio : i.val = o
          · exact sel_origin F i hio Y (fun k => (hY k).1) (hY i).2.1
          · exact sel_other F i hio Y (fun k => (hY k).1) (hY i).2.1
              (fun j hj => (hY j).2.2 (by omega)))
      exact ⟨T, fun s hs i hi => hT s hs i hi⟩
  obtain ⟨T, hT⟩ := hlev 5
  refine ⟨T, fun s hs => ⟨fun i => ?_, fun i _ r hr => ?_⟩⟩
  · have hsel := hT s hs i (by have := (F.router i i.isLt).dmax; omega)
    obtain ⟨y, hy, hyd⟩ := hsel.1
    exact ⟨y, hy, hyd⟩
  · have hsel := hT s hs i (by have := (F.router i i.isLt).dmax; omega)
    exact valleyFree_of F i ((hInv s i).best r hr.1 hr.2) (hsel.2 r hr.1 hr.2)

end FatTree.VF
