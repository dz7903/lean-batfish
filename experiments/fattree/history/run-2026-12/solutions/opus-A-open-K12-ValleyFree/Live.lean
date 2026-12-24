import experiments.fattree.runs.trial.Safety
import experiments.fattree.runs.trial.Routing

/-!
# Liveness: one update gives a router a route for the destination

A router is *ready* once its main RIB was built by an update (it then holds its connected
routes), and a state is *good* when its BGP RIB selects a route for the destination that it
sends to its neighbors. An update of a ready router that reads a good state of the router
before it (a live link, `liveLinkB`) is good; so is an update of the origin.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- The main RIB was built by an update: it holds the router's connected routes. -/
def Ready (M : Network) (i : Fin M.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ c ∈ (M.routers[i]).base, c ∈ rs

/-- The BGP RIB selects a route for the destination, which the router sends on. -/
def Good (x : RouterState) : Prop :=
  ∃ b ∈ x.bgpBest, b.network = FatTree.dst ∧ b.protocol ≠ .connected ∧
    ((Rib.ofRoutes x.main).isActive b = true ∨ (b.bgp.map (·.receivedFrom)) = some .self)

section
variable {M : Network} {T : Array (Array Route)} {R : Array Nat} (hall : allB M T R = true)
  (hstep : M.stepCheck = true)

include hall in
theorem index_of (i : Fin M.size) : (M.routers[i]).index = i.val := by
  have := indexB_of hall
  simp only [indexB, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at this
  have := (this i.val i.isLt).1
  simpa [Array.getD, i.isLt] using this

include hall in
theorem proc_of {r : Router} (hr : r ∈ M.routers) :
    r.config.exportBgpFromBgpRib = true ∧ r.announcements = #[] ∧
      ∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧ p.aggregates = #[] := by
  have := procB_of hall
  simp only [procB, Array.all_eq_true'] at this
  have h := this r hr
  simp only [Bool.and_eq_true, Array.isEmpty_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, _⟩, h4⟩ := h
  refine ⟨h1, h2, ?_⟩
  split at h4
  · rename_i p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at h4
    exact ⟨p, hp, h4.1, h4.2⟩
  · cases h4

theorem states_eq (Y : Fin M.size → RouterState) {s : Nat} (hs : s < M.size) :
    M.states Y s = Y ⟨s, hs⟩ := by
  simp [Network.states, hs]

include hstep in
theorem ready_update (i : Fin M.size) (Y : M.system.States) (x : Input) (hx : FatTree.Open M i x) :
    Ready M i (M.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok M hstep i Y x (open_nextHop hx)
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun c hc => ?_⟩
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))

/-- A next hop that `resolvesB` accepts resolves in a ready router's main RIB. -/
theorem resolved_of_ready {i : Fin M.size} {x : RouterState} (hr : Ready M i x) {z : Route}
    (hz : resolvesB (M.routers[i]) z = true) : resolvedIn (Rib.ofRoutes x.main) z = true := by
  obtain ⟨rs, hmain, hbase⟩ := hr
  unfold resolvedIn
  unfold resolvesB at hz
  split
  · rename_i nh hnh
    rw [hnh] at hz
    simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hz
    obtain ⟨c, hc, ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, hnet⟩⟩ := hz
    have hcm := mem_mainRib_min (hbase c (by simpa using hc)) ha hm hnr
    rw [hmain]
    have := resolvable_mainRib hcm hnf (ip := nh) c.network.len.isLt (by rw [hnet]; rfl)
    simp [this]
  · rfl

theorem blk_dst {b : Route} (h : b.network = FatTree.dst) : InBlock blk b := by
  show blk b.network = true
  simp [blk, h]

include hall in
theorem learner_of {i : Fin M.size} (hni : i.val ≠ origin) :
    (M.routers[i]).base.all (outsideB blk ·.network) = true ∧
      ∀ u ∈ U T i, blk u.network = true → u.nonRouting = false ∧ u.protocol = .bgp := by
  have := learnersB_of hall
  simp only [learnersB, Array.all_eq_true'] at this
  have h := this _ (routers_mem i)
  rw [index_of hall i] at h
  simp only [Bool.or_eq_true, beq_iff_eq, hni, false_or, Bool.and_eq_true, Array.all_eq_true',
    Bool.not_eq_true'] at h
  refine ⟨?_, fun u hu hb => ?_⟩
  · simp only [Array.all_eq_true', outsideB]
    intro c hc
    simpa using h.1 c hc
  · have := h.2 u hu
    simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at this
    simpa using this

/-- The main RIB of a router other than the origin, after an update, holds the best path it
selects for the destination. -/
theorem active_of_step {i : Fin M.size} {X : Nat → RouterState} {x : Input} {st : RouterState}
    (hst : (M.routers[i]).step M.routers X x = .ok st) {p : BgpProcess}
    (hp : (M.routers[i]).bgp = some p) (hmp : (Bgp.ribSettings p).multipath = false)
    {old : RouterState} {cands : Array Route}
    (hsel : (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p) (Rib.ofRoutes old.main) old.bgp cands)
    (hbase : (M.routers[i]).base.all (outsideB blk ·.network) = true)
    (hc : M.blockRouterCheck blk (U T) (fun _ _ => #[]) (M.routers[i]) = true)
    (hold : KeepsBlock blk (U T (M.routers[i]).index) (X (M.routers[i]).index))
    (hX : ∀ s, KeepsBlock blk (U T s) (X s))
    {b : Route} (hb : b ∈ st.bgpBest) (hbn : b.network = FatTree.dst) (hnr : b.nonRouting = false) :
    (Rib.ofRoutes st.main).isActive b = true := by
  obtain ⟨others, hothers, hmain⟩ := step_main_block hst hc hbase hold (fun l _ => hX _)
    (fun l _ => hX _)
  rw [hp] at hmain
  simp only [exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
  rw [hmain]
  apply isActive_mainRib
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes old.main) old.bgp cands).2 := by
    rw [← hsel]
  refine mem_mainRib_of_only (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩))
    hnr fun y hy hyn _ => ?_
  rcases Array.mem_append.mp hy with hy | hy
  · exact absurd (blk_dst (hyn.trans hbn)) (hothers y hy)
  · have hy := (Array.mem_filter.mp hy).1
    rw [hbest] at hy hb
    exact selectBgp_unique hy hb hyn
include hall hstep in
/-- **A live link.** An update of a ready router other than the origin, which reads a good state
of the sender of a live link, is good. -/
theorem live_step (i : Fin M.size) (hni : i.val ≠ origin) {l : BgpLink}
    (hl : l ∈ (M.routers[i]).bgpLinks) (hlive : liveLinkB M T (M.routers[i]) l = true)
    (hlt : l.sender < M.size) (Y : M.system.States) (x : Input) (hx : FatTree.Open M i x)
    (hY : ∀ k : Fin M.size, KeepsBlock blk (U T k) (Y k)) (hready : Ready M i (Y i))
    (hgood : Good (Y ⟨l.sender, hlt⟩)) : Good (M.system.update i Y x) := by
  have hkeeps := update_keeps hall hstep i Y x hx hY
  obtain ⟨st, hst, heq⟩ := update_ok M hstep i Y x (open_nextHop hx)
  rw [heq] at hkeeps ⊢
  have hidx := index_of hall i
  have hXi : M.states Y (M.routers[i]).index = Y i := by rw [hidx]; exact states_eq Y i.2
  obtain ⟨_, _, ⟨p, hp, hmp, _⟩⟩ := proc_of hall (routers_mem i)
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  rw [hXi] at hbgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  -- the sender
  have hk : M.routers[l.sender]? = some (M.routers[l.sender]'hlt) := by simp [hlt]
  have hkmem : M.routers[l.sender]'hlt ∈ M.routers := Array.getElem_mem hlt
  obtain ⟨hkexp, _, ⟨pk, hpk, _, _⟩⟩ := proc_of hall hkmem
  unfold liveLinkB at hlive
  rw [hk] at hlive
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at hlive
  obtain ⟨⟨hadd, _⟩, hU⟩ := hlive
  obtain ⟨b, hb, hbn, hbc, hbkeep⟩ := hgood
  have hXk : M.states Y l.sender = Y ⟨l.sender, hlt⟩ := states_eq Y hlt
  have hbU : b ∈ U T l.sender := (Every.ofKeeps (hY ⟨l.sender, hlt⟩)).2.2.1 b hb (blk_dst hbn)
  have hUb := hU b hbU
  have hbc' : (b.protocol == .connected) = false := by simpa using hbc
  simp only [blk_dst hbn, Bool.not_true, Bool.false_or, hbc'] at hUb
  split at hUb
  · rename_i e he
    split at hUb
    · rename_i z hz
      obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
      rw [hXk] at hxs
      have hexs := exports_mem' hxs hpk hadd hb
        (hbkeep.imp_right fun h => ⟨hkexp, h⟩) he
      have hres : resolvedIn (Rib.ofRoutes (Y i).main) z = true := resolved_of_ready hready hUb
      rw [← hXk] at hxs
      obtain ⟨y, hy, hkey⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hexs z hz hres
      have hyn : y.network = FatTree.dst := by
        have := congrArg Prod.fst hkey
        simp only [sourceKey] at this
        rw [this, (importRoute_network hz).1, (exportRoute_network he).1, hbn]
      obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy
      have hb'best : b' ∈ st.bgpBest := by
        have := congrArg Prod.snd hsel
        simp only at this
        rw [this]; exact hb'
      have hb'n' : b'.network = FatTree.dst := hb'n.trans hyn
      have hb'U : b' ∈ U T i := (Every.ofKeeps hkeeps).2.2.1 b' hb'best (blk_dst hb'n')
      obtain ⟨hbase, hlearn⟩ := learner_of hall hni
      obtain ⟨hnr, hproto⟩ := hlearn b' hb'U (blk_dst hb'n')
      refine ⟨b', hb'best, hb'n', by rw [hproto]; simp, Or.inl ?_⟩
      refine active_of_step hst hp hmp hsel hbase (blockCheck_menu hall (routers_mem i) _) ?_
        (states_keeps Y hY) hb'best hb'n' hnr
      exact states_keeps Y hY _
    · simp at hUb
  · simp at hUb
include hall hstep in
/-- **The origin.** An update of the ready origin is good. -/
theorem origin_step (i : Fin M.size) (hi : i.val = origin) (Y : M.system.States) (x : Input)
    (hx : FatTree.Open M i x) (hY : ∀ k : Fin M.size, KeepsBlock blk (U T k) (Y k))
    (hready : Ready M i (Y i)) : Good (M.system.update i Y x) := by
  have hkeeps := update_keeps hall hstep i Y x hx hY
  obtain ⟨st, hst, heq⟩ := update_ok M hstep i Y x (open_nextHop hx)
  rw [heq] at hkeeps ⊢
  have hidx := index_of hall i
  have hXi : M.states Y (M.routers[i]).index = Y i := by rw [hidx]; exact states_eq Y i.2
  obtain ⟨hexp, hann, ⟨p, hp, _, hagg⟩⟩ := proc_of hall (routers_mem i)
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  rw [hXi] at hbgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have ho := originB_of hall
  have hr : M.routers[origin]? = some (M.routers[i]) := by
    rw [← hi]; simp
  unfold originB at ho
  rw [hr] at ho
  simp only [hp, Bool.and_eq_true, Array.any_eq_true', Array.all_eq_true'] at ho
  obtain ⟨⟨c, hcb, hcc⟩, hU⟩ := ho
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcc
  obtain ⟨⟨⟨⟨hcblk, ha⟩, hm⟩, hnr⟩, hred⟩ := hcc
  split at hred
  · rename_i pol hpol
    split at hred
    · rename_i y0 hy0
      obtain ⟨rs, hmain, hbase⟩ := hready
      have hcm : c ∈ (Y i).main := by rw [hmain]; exact mem_mainRib_min (hbase c hcb) ha hm hnr
      obtain ⟨y, hy, hyn⟩ := bgpCandidates_originated hc hexp hpol hcm hy0
      have hcn : c.network = FatTree.dst := by simpa [blk] using hcblk
      obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy
      have hb'c : b'.protocol ≠ .connected :=
        cands_not_connected hc hann hagg (mem_selectBgp (Or.inr hb'))
      have hb'best : b' ∈ st.bgpBest := by
        have := congrArg Prod.snd hsel
        simp only at this
        rw [this]; exact hb'
      have hb'n' : b'.network = FatTree.dst := by
        rw [hb'n, hyn, (redistribute_network hy0), hcn]
      have hb'U : b' ∈ U T i := (Every.ofKeeps hkeeps).2.2.1 b' hb'best (blk_dst hb'n')
      rw [hi] at hb'U
      have := hU b' hb'U
      simp only [blk_dst hb'n', Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
        hb'c, false_or] at this
      exact ⟨b', hb'best, hb'n', hb'c, Or.inr this⟩
    · simp at hred
  · simp at hred

end

end FatTree.Trial
