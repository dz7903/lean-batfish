import experiments.fattree.runs.trial.Checks

/-!
# Safety: the routes for the destination stay among `U`

At every time, whatever the schedule and the WAN's announcements, every router keeps the block
of the destination in `U` (`KeepsBlock`), and its routing best paths have the distance of
BGP (`AdminOK`).
-/

namespace FatTree.Open.K4.Trial

open LeanBatfish LeanBatfish.Model FatTree.Trial

theorem index_eq (i : Fin network.size) : network.routers[i].index = i.val := by
  have := chkIndex_ok
  simp only [chkIndex, List.all_eq_true, beq_iff_eq] at this
  exact this i (List.mem_finRange i)

theorem states_index (Y : Fin network.size → RouterState) (i : Fin network.size) :
    network.states Y network.routers[i].index = Y i := by
  rw [index_eq]; simp [Network.states]

theorem links_of {r : Router} (hr : r ∈ network.routers) :
    r.ospfLinks = #[] ∧ r.isisLinks = #[] ∧ (∀ l ∈ r.bgpLinks, l.sender < network.size) ∧
      r.bgp.isSome = true := by
  have := chkLinks_ok
  simp only [chkLinks, Array.all_eq_true', Bool.and_eq_true, Array.isEmpty_iff, decide_eq_true_eq] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this r hr
  exact ⟨h1, h2, h3, h4⟩

theorem states_sender (Y : Fin network.size → RouterState) {r : Router} (hr : r ∈ network.routers)
    {l : BgpLink} (hl : l ∈ r.bgpLinks) :
    network.states Y l.sender = Y ⟨l.sender, (links_of hr).2.2.1 l hl⟩ := by
  simp [Network.states, (links_of hr).2.2.1 l hl]

/-- What the WAN announces has a next-hop address. -/
theorem open_nextHop {i : Fin network.size} {x : Input} (hx : Open network i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

/-- The routing best paths have at least BGP's distance. -/
def AdminOK (x : RouterState) : Prop := ∀ y ∈ x.bgpBest, y.nonRouting = false → 20 ≤ y.admin

/-- The invariant of router `i`. -/
def Inv (i : Fin network.size) (x : RouterState) : Prop := KeepsBlock blk (U i.val) x ∧ AdminOK x

theorem wan_rejects {r : Router} (hr : r ∈ network.routers) {a : Ip × Route}
    (hnh : a.2.nextHopIp?.isSome = true) (hnet : blk a.2.network = true) :
    ∀ e ∈ r.externalPeers, Bgp.importRoute r.config e.2 a.2 = .ok none := by
  intro e he
  have := chkWan_ok
  simp only [chkWan, Array.all_eq_true'] at this
  have := this r hr e he
  split at this
  · rename_i p hp
    have hd : a.2.network = dst := by simpa [blk] using hnet
    exact importRoute_rejects hnh hp (by rw [hd]; exact this)
  · cases this

theorem admin_of {r : Router} (hr : r ∈ network.routers) {p : BgpProcess} (hp : r.bgp = some p) :
    r.config.keepsAdmin = true ∧ r.announcements = #[] ∧ p.aggregates = #[] ∧
    (∀ e ∈ r.externalPeers, 20 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) ∧
    (∀ l ∈ r.bgpLinks, 20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) := by
  have := chkAdmin_ok
  simp only [chkAdmin, Array.all_eq_true', Bool.and_eq_true, Array.isEmpty_iff, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this r hr
  rw [hp] at h3
  simp only [Array.isEmpty_iff] at h3
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The best paths of an update are among its BGP candidates. -/
theorem best_cands {r : Router} {X : Nat → RouterState} {input : Input} {st : RouterState}
    (h : r.step network.routers X input = .ok st) {p : BgpProcess} (hp : r.bgp = some p) :
    ∃ cands, r.bgpCandidates network.routers p X (X r.index) (Rib.ofRoutes (X r.index).main) input
      = .ok cands ∧ st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main)
        (X r.index).bgp cands).2 := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hc, he⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨cands, hc, congrArg Prod.snd he⟩

theorem inv_update (i : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Open network i x) (hY : ∀ k, Inv k (Y k)) : Inv i (network.system.update i Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok i Y x (open_nextHop hx)
  rw [hupd]
  have hr : network.routers[i] ∈ network.routers := Array.getElem_mem _
  let q : Ip × Route → Bool := fun a => !blk a.2.network
  have hrej : ∀ a ∈ x, q a = false → ∀ e ∈ network.routers[i].externalPeers,
      Bgp.importRoute network.routers[i].config e.2 a.2 = .ok none := by
    intro a ha hq
    exact wan_rejects hr (open_nextHop hx a ha) (by simpa [q] using hq)
  have hst' := hst
  rw [step_filter _ _ _ x q hrej] at hst'
  obtain ⟨ho, hi, hs, hb⟩ := links_of hr
  refine ⟨?_, ?_⟩
  · have hc : network.blockRouterCheck blk U menu0 network.routers[i] = true := by
      have := chkBlock_ok
      simp only [chkBlock, Array.all_eq_true'] at this
      exact this _ hr
    have := step_block hst' hc (by rw [states_index, index_eq]; exact (hY i).1)
      (by
        intro a ha hin
        have := (Array.mem_filter.mp ha).2
        simp [q, InBlock] at this hin
        rw [hin] at this; cases this)
      (by rw [ho]; simp) (by rw [hi]; simp)
      (by
        intro l hl
        rw [states_sender Y hr hl]
        exact (hY _).1)
    rwa [index_eq] at this
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨cands, hc, hbest⟩ := best_cands hst hp
    obtain ⟨hka, hann, hagg, hext, hlink⟩ := admin_of hr hp
    intro y hy hnr
    rw [hbest] at hy
    exact bgpCandidates_admin hc hka hann hagg hext hlink y (mem_selectBgp (Or.inr hy)) hnr

theorem inv_init (i : Fin network.size) : Inv i (network.init i) :=
  ⟨keepsBlock_empty, fun y hy => by simp [Network.init] at hy⟩

/-- The invariant holds at every time. -/
theorem inv_run (ψ : Theory.Schedule network.size) (env : network.system.Env)
    (henv : ∀ t i, Open network i (env t i)) (t : Nat) (i : Fin network.size) :
    Inv i (network.system.run ψ env network.init t i) :=
  network.system.run_invariant_adm (Open network) Inv network.init inv_init
    (fun i Y x hx hY => inv_update i Y x hx hY) ψ env henv t i

end FatTree.Open.K4.Trial
