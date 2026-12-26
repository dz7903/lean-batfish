import Crush.Frontend.Tactic
import experiments.fattree.spec.exits.k20.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Final
import experiments.fattree.runs.trial.Wan
import experiments.fattree.runs.trial.TblPath
import experiments.fattree.runs.trial.TblDel
import experiments.fattree.runs.trial.TblUp
import experiments.fattree.runs.trial.TblB1t
import experiments.fattree.runs.trial.TblB1f
import experiments.fattree.runs.trial.TblB2t
import experiments.fattree.runs.trial.TblB2f
import experiments.fattree.runs.trial.TblB3t
import experiments.fattree.runs.trial.TblB3f
import experiments.fattree.runs.trial.TblB4t
import experiments.fattree.runs.trial.TblB4f
import experiments.fattree.runs.trial.TblB5t
import experiments.fattree.runs.trial.TblB5f
import experiments.fattree.runs.trial.TblB6t
import experiments.fattree.runs.trial.TblB6f
import experiments.fattree.runs.trial.TblB7t
import experiments.fattree.runs.trial.TblB7f
import experiments.fattree.runs.trial.TblB8t
import experiments.fattree.runs.trial.TblB8f

/-!
# Every edge router reaches an external prefix despite failures (20 pods)

The proof is a converges-before graph (`Final.lean`, `SystemCBGraph.eventuallyStableExcept`)
whose link conditions the SMT solver proves (`Tbl*.lean`: `link_classes`; `Wan.lean`: the cores'
WAN imports). See `NOTES.md`.
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged Std.WP

set_option maxRecDepth 100000
attribute [local irreducible] FatTree.Exits.K20.network FatTree.Exits.K20.snapshot

theorem bitsOk : ∀ t, 1 ≤ t → t ≤ 8 → ∀ b, ∀ l ∈ specs (keepBits t b), (tblOf (keepBits t b)).Vc l := by
  intro t h1 h8 b
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | t
  all_goals first | omega | skip
  · cases b; exact tblB1fOk; exact tblB1tOk
  · cases b; exact tblB2fOk; exact tblB2tOk
  · cases b; exact tblB3fOk; exact tblB3tOk
  · cases b; exact tblB4fOk; exact tblB4tOk
  · cases b; exact tblB5fOk; exact tblB5tOk
  · cases b; exact tblB6fOk; exact tblB6tOk
  · cases b; exact tblB7fOk; exact tblB7tOk
  · cases b; exact tblB8fOk; exact tblB8tOk

theorem linksOk : LinksOk where
  bits := bitsOk
  path := by
    intro v l hl hd hr r hr'
    have hm : ({ sender := l.sender, receiver := v.val, session := l.session,
        label := l.session.remoteAs } : LinkSpec Nat) ∈ specsP := by
      unfold specsP
      refine List.mem_flatMap.mpr ⟨v.val, List.mem_range.mpr (lt500 v), ?_⟩
      rw [getElem!_fin]
      refine List.mem_filterMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, ?_⟩
      simp [hd, hr]
    exact tblPathOk _ hm r (fun _ h => nomatch h) hr'
  del := tblDelOk
  up := tblUpOk

theorem wanOk : WanOk where
  wan := by
    intro c ip s hs bs x hx hnh hb hf
    have hcore : role c.val = 2 := by
      have := of_allR peers_ok c
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with h | h
      · exact h
      · rw [Array.isEmpty_iff.mp h] at hs; simp at hs
    have hcases := of_allR wan_cases c
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, Array.all_eq_true',
      beq_iff_eq] at hcases
    have hc := ((hcases.resolve_left (by simp [hcore])).2 _ hs)
    apply LeanBatfish.Staged.triple_of_match
    apply LeanBatfish.Staged.import_sound none (configAt snapshot c.val) (configAt snapshot c.val) s x
      _ _ (LeanBatfish.Staged.net_none x)
    rcases hc with (hc | hc) | hc
    · exact wan_vc1 _ hc bs x ip hx hnh hb hf
    · exact wan_vc2 _ hc bs x ip hx hnh hb hf
    · exact wan_vc3 _ hc bs x ip hx hnh hb hf

end FatTree.Exits.K20.Trial

namespace FatTree.Exits.K20

open LeanBatfish LeanBatfish.Model

theorem external_route_despite_failures (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2)
    (F : List (Fin network.size × Fin network.size)) (hF : ∀ l ∈ F, Link network l.1 l.2)
    (W : List (Fin network.size)) (hk : F.length + W.length ≤ 3) :
    network.system.EventuallyStableExcept (bothWays network F) (Announced network p S W)
      network.init (External.Requirement network p S) :=
  Trial.final Trial.linksOk Trial.wanOk p hp S hS hne h2 F hF W hk

end FatTree.Exits.K20
