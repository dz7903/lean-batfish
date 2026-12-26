import experiments.fattree.runs.trial.Defs

/-!
# The conditions of the BGP links, by the solver

One triple per link (receiver `v`, its link `j`, from sender `u`) about `transfer`: a route of the
sender's interface gives, if anything, a route of the receiver's interface (`keep_v_j`), and over
the links the CB-graph uses, it does give one, with the sender's address as next hop
(`deliver_v_j`). The tenants are free Booleans. Generated, one theorem per link.
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

set_option maxHeartbeats 0 in
theorem keep_0_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : EdgeB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 12) (cfg 0) (sess 0 0) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [EdgeB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_0_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : EdgeB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 13) (cfg 0) (sess 0 1) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [EdgeB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_0_2 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : CoreB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 9) (cfg 0) (sess 0 2) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915906⟩ ∧ AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [CoreB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_0_3 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : CoreB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 8) (cfg 0) (sess 0 3) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915904⟩ ∧ AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [CoreB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_1_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : EdgeB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 13) (cfg 1) (sess 1 0) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [EdgeB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_1_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : EdgeB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 12) (cfg 1) (sess 1 1) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [EdgeB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_1_2 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : CoreB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 10) (cfg 1) (sess 1 2) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915908⟩ ∧ AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [CoreB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_1_3 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : CoreB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 11) (cfg 1) (sess 1 3) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [CoreB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_2_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : EdgeB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 15) (cfg 2) (sess 2 0) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [EdgeB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_2_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : EdgeB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 14) (cfg 2) (sess 2 1) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [EdgeB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_2_2 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : CoreB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 9) (cfg 2) (sess 2 2) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [CoreB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_2_3 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : CoreB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 8) (cfg 2) (sess 2 3) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915912⟩ ∧ AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [CoreB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_3_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : EdgeB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 14) (cfg 3) (sess 3 0) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [EdgeB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_3_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : CoreB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 10) (cfg 3) (sess 3 1) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915916⟩ ∧ AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [CoreB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_3_2 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : CoreB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 11) (cfg 3) (sess 3 2) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915918⟩ ∧ AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [CoreB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_3_3 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : EdgeB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 15) (cfg 3) (sess 3 3) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [EdgeB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_4_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : CoreB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 8) (cfg 4) (sess 4 0) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915920⟩ ∧ AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [CoreB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_4_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : CoreB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 9) (cfg 4) (sess 4 1) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [CoreB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_4_2 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : EdgeB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 16) (cfg 4) (sess 4 2) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [EdgeB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_4_3 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : EdgeB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 17) (cfg 4) (sess 4 3) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [EdgeB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_5_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : CoreB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 11) (cfg 5) (sess 5 0) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915926⟩ ∧ AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [CoreB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_5_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : EdgeB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 17) (cfg 5) (sess 5 1) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [EdgeB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_5_2 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : CoreB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 10) (cfg 5) (sess 5 2) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915924⟩ ∧ AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [CoreB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_5_3 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : EdgeB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 16) (cfg 5) (sess 5 3) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [EdgeB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_6_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : EdgeB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 18) (cfg 6) (sess 6 0) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [EdgeB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_6_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : EdgeB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 19) (cfg 6) (sess 6 1) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [EdgeB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_6_2 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : CoreB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 9) (cfg 6) (sess 6 2) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915930⟩ ∧ AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [CoreB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_6_3 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : CoreB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 8) (cfg 6) (sess 6 3) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915928⟩ ∧ AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [CoreB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_7_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : CoreB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 11) (cfg 7) (sess 7 0) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915934⟩ ∧ AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [CoreB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_7_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : CoreB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 10) (cfg 7) (sess 7 1) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915932⟩ ∧ AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [CoreB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_7_2 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : EdgeB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 18) (cfg 7) (sess 7 2) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [EdgeB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_7_3 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : EdgeB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 19) (cfg 7) (sess 7 3) r) True
      (fun o => ∀ z, o = some z → AggrB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [EdgeB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [AggrB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_8_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 4) (cfg 8) (sess 8 0) r) True
      (fun o => ∀ z, o = some z → CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [CoreB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_8_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 0) (cfg 8) (sess 8 1) r) True
      (fun o => ∀ z, o = some z → CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [CoreB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_8_2 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 2) (cfg 8) (sess 8 2) r) True
      (fun o => ∀ z, o = some z → CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [CoreB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_8_3 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 6) (cfg 8) (sess 8 3) r) True
      (fun o => ∀ z, o = some z → CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [CoreB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_9_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 4) (cfg 9) (sess 9 0) r) True
      (fun o => ∀ z, o = some z → CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [CoreB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_9_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 0) (cfg 9) (sess 9 1) r) True
      (fun o => ∀ z, o = some z → CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [CoreB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_9_2 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 6) (cfg 9) (sess 9 2) r) True
      (fun o => ∀ z, o = some z → CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [CoreB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_9_3 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 2) (cfg 9) (sess 9 3) r) True
      (fun o => ∀ z, o = some z → CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [CoreB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_10_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 3) (cfg 10) (sess 10 0) r) True
      (fun o => ∀ z, o = some z → CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [CoreB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_10_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 7) (cfg 10) (sess 10 1) r) True
      (fun o => ∀ z, o = some z → CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [CoreB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_10_2 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 1) (cfg 10) (sess 10 2) r) True
      (fun o => ∀ z, o = some z → CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [CoreB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_10_3 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 5) (cfg 10) (sess 10 3) r) True
      (fun o => ∀ z, o = some z → CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [CoreB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_11_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 1) (cfg 11) (sess 11 0) r) True
      (fun o => ∀ z, o = some z → CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [CoreB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_11_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 3) (cfg 11) (sess 11 1) r) True
      (fun o => ∀ z, o = some z → CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [CoreB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_11_2 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 7) (cfg 11) (sess 11 2) r) True
      (fun o => ∀ z, o = some z → CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [CoreB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem keep_11_3 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 5) (cfg 11) (sess 11 3) r) True
      (fun o => ∀ z, o = some z → CoreB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [CoreB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_12_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 0) (cfg 12) (sess 12 0) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915936⟩ ∧ EdgeB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [EdgeB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_12_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 1) (cfg 12) (sess 12 1) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915940⟩ ∧ EdgeB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [EdgeB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_13_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 1) (cfg 13) (sess 13 0) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915942⟩ ∧ EdgeB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [EdgeB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_13_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 0) (cfg 13) (sess 13 1) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915938⟩ ∧ EdgeB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [EdgeB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_14_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 3) (cfg 14) (sess 14 0) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915948⟩ ∧ EdgeB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [EdgeB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_14_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 2) (cfg 14) (sess 14 1) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915944⟩ ∧ EdgeB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [EdgeB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_15_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 3) (cfg 15) (sess 15 0) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915950⟩ ∧ EdgeB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [EdgeB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_15_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 2) (cfg 15) (sess 15 1) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915946⟩ ∧ EdgeB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [EdgeB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_16_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 4) (cfg 16) (sess 16 0) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915952⟩ ∧ EdgeB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [EdgeB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_16_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 5) (cfg 16) (sess 16 1) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915956⟩ ∧ EdgeB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [EdgeB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_17_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 4) (cfg 17) (sess 17 0) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915954⟩ ∧ EdgeB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [EdgeB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_17_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 5) (cfg 17) (sess 17 1) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915958⟩ ∧ EdgeB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [EdgeB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_18_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 7) (cfg 18) (sess 18 0) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915964⟩ ∧ EdgeB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [EdgeB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_18_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 6) (cfg 18) (sess 18 1) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915960⟩ ∧ EdgeB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [EdgeB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_19_0 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 7) (cfg 19) (sess 19 0) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915966⟩ ∧ EdgeB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [EdgeB, Ten, NoEdgeAs]

set_option maxHeartbeats 0 in
theorem deliver_19_1 (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) (r : Route) (h : AggrB b1 b2 b3 b4 b5 b6 b7 b8 r) :
    Triple (transfer (cfg 6) (cfg 19) (sess 19 1) r) True
      (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨1681915962⟩ ∧ EdgeB b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => False) := by
  simp only [AggrB, Ten, NoAggrAs, NoEdgeAs] at h
  obtain ⟨hg, hn, a, ha, h1, h2, h3, h4, ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩, ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩⟩ := h
  link_residual hQ
  staged_unfold hQ [EdgeB, Ten, NoEdgeAs]

end FatTree.Exits.K4.Trial
