import experiments.fattree.runs.trial.Graph
import experiments.fattree.runs.trial.LinksUp
import experiments.fattree.runs.trial.LinksAs
import experiments.fattree.runs.trial.LinksDeliver
import experiments.fattree.runs.trial.LinksKeep1
import experiments.fattree.runs.trial.LinksKeep2
import experiments.fattree.runs.trial.LinksKeep3
import experiments.fattree.runs.trial.LinksKeep4
import experiments.fattree.runs.trial.LinksKeep5
import experiments.fattree.runs.trial.LinksKeep6
import experiments.fattree.runs.trial.LinksKeep7
import experiments.fattree.runs.trial.LinksKeep8

/-! # The conditions of the links, from the tables the solver proved -/

namespace FatTree.Exits.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

attribute [local irreducible] network snapshot

set_option maxRecDepth 100000

theorem keep_mem {t : Nat} {x : Nat × Nat × Bgp.Session} (hx : x ∈ downLinks) (c : Bool) :
    { sender := x.1, receiver := x.2.1, session := x.2.2, label := .keep (downOf x.1) t c } ∈
      (keepTable t).links :=
  List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨c, by cases c <;> simp, rfl⟩⟩

theorem linkVcs : LinkVcs where
  up := fun x hx r hr => upVc _ (List.mem_map.mpr ⟨x, hx, rfl⟩) r (by intro _ h; cases h) hr
  keep := by
    intro t h1 h8 x hx c r hb ht
    rcases t_cases h1 h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact keepVc1 _ (keep_mem hx c) r (by intro _ h; cases h) ⟨hb, ht⟩
    · exact keepVc2 _ (keep_mem hx c) r (by intro _ h; cases h) ⟨hb, ht⟩
    · exact keepVc3 _ (keep_mem hx c) r (by intro _ h; cases h) ⟨hb, ht⟩
    · exact keepVc4 _ (keep_mem hx c) r (by intro _ h; cases h) ⟨hb, ht⟩
    · exact keepVc5 _ (keep_mem hx c) r (by intro _ h; cases h) ⟨hb, ht⟩
    · exact keepVc6 _ (keep_mem hx c) r (by intro _ h; cases h) ⟨hb, ht⟩
    · exact keepVc7 _ (keep_mem hx c) r (by intro _ h; cases h) ⟨hb, ht⟩
    · exact keepVc8 _ (keep_mem hx c) r (by intro _ h; cases h) ⟨hb, ht⟩
  asK := fun x hx r hb ha => asVc _ (List.mem_map.mpr ⟨x, hx, rfl⟩) r (by intro _ h; cases h) ⟨hb, ha⟩
  deliver := fun x hx r hb ht ha he =>
    deliverVc _ (List.mem_map.mpr ⟨x, hx, rfl⟩) r (by intro _ h; cases h) ⟨hb, ht, ha, he⟩

end FatTree.Exits.K20.Proof
