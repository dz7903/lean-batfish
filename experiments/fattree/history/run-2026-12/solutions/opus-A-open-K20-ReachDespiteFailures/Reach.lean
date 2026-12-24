import experiments.fattree.runs.trial.Safety
import experiments.fattree.runs.trial.Sched

/-!
# Liveness: along a tree of working links, every router eventually selects a route it sends

For a generic network `N` with the computed facts as hypotheses.
-/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

/-- Router `k` in state `x` selects a route for the destination that it sends. -/
def Good (N : Network) (k : Fin N.size) (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ r.bgp.isSome = true ∧ keepB N.routers[k] x r = true

/-- What the origin needs. -/
def rootB (N : Network) (U : Nat → Array Route) (v : Nat) : Bool :=
  match N.routers[v]? with
  | some r => match r.bgp with
    | some p => r.config.exportBgpFromBgpRib && r.announcements.isEmpty && p.aggregates.isEmpty &&
      (match p.redistributionPolicy.bind r.config.routingPolicies.find? with
       | some pol => r.base.any fun c0 => c0.admin == 0 && c0.metric == 0 && !c0.nonRouting &&
          match Bgp.redistribute r.config p pol .redistribute c0 with
          | .ok (some o0) => o0.network == FatTree.dst
          | _ => false
       | none => false) &&
      (U v).all (fun x => !dstB x.network || ((!x.nonRouting && x.protocol == .connected) ||
        (x.bgp.isSome && x.bgp.map (·.receivedFrom) == some .self)))
    | none => false
  | none => false

/-- What a router needs of its parent link `l` from `u`. -/
def ChildFacts (N : Network) (U : Nat → Array Route) (v u : Fin N.size) (l : BgpLink) : Prop :=
  l ∈ N.routers[v].bgpLinks ∧ l.sender = u.val ∧ N.routers[u].bgp.isSome = true ∧
    l.session.reverse.additionalPaths = false ∧ hopB U N.routers[v] N.routers[u] l = true ∧
    childB U v.val N.routers[v] = true

section

variable {N : Network} {U : Nat → Array Route}
  (hstep : N.stepCheck = true) (hidx : ∀ i : Fin N.size, N.routers[i].index = i.val)
  (hblock : N.routers.all (N.blockRouterCheck dstB U (fun _ _ => #[])) = true)
  (hwan : N.routers.all (fun r => r.externalPeers.all fun e => wanOk r.config e.2 FatTree.dst) = true)

theorem states_fin (Y : Fin N.size → RouterState) (k : Fin N.size) : N.states Y k.val = Y k := by
  unfold Network.states
  simp [k.isLt]

theorem fits_dst {V : Array Route} {xs : Array Route} (h : Every (Fits dstB V) xs) {r : Route}
    (hr : r ∈ xs) (hd : r.network = FatTree.dst) : r ∈ V :=
  h r hr (by simp [InBlock, dstB, hd])

theorem all_dst {V : Array Route} {p : Route → Bool}
    (h : V.all (fun x => !dstB x.network || p x) = true) {r : Route} (hr : r ∈ V)
    (hd : r.network = FatTree.dst) : p r = true := by
  simp only [Array.all_eq_true'] at h
  have := h r hr
  simpa [dstB, hd] using this

include hstep hidx hblock hwan in
/-- The state after an update keeps the destination's routes in `U`. -/
theorem step_keeps (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (st : RouterState)
    (hst : N.routers[i].step N.routers (N.states Y) x = .ok st)
    (hY : ∀ k : Fin N.size, KeepsBlock dstB (U k.val) (Y k)) : KeepsBlock dstB (U i.val) st := by
  have hc : N.blockRouterCheck dstB U (fun _ _ => #[]) N.routers[i] = true := by
    have := hblock
    simp only [Array.all_eq_true'] at this
    exact this _ (router_mem i)
  have hs := keeps_states hY
  have := step_blockW hst hc (hs _) (fun a _ e he z hz => wan_import hwan he hz)
    (fun l _ => hs _) (fun l _ => hs _) (fun l _ => hs _)
  rwa [hidx i] at this

include hstep in
theorem connOk_update (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : Open N i x) : ConnOk N.routers[i] (N.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N hstep i Y x (input_nh hx)
  rw [heq]
  exact connOk_step hst

include hstep hidx hblock hwan in
/-- **The hop**: a router whose parent selects a route it sends, and whose own main RIB has its
connected routes, selects after an update a route it sends. -/
theorem child_update (v u : Fin N.size) (l : BgpLink) (hf : ChildFacts N U v u l)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Open N v x)
    (hY : ∀ k : Fin N.size, KeepsBlock dstB (U k.val) (Y k)) (hgood : Good N u (Y u))
    (hconn : ConnOk N.routers[v] (Y v)) : Good N v (N.system.update v Y x) := by
  obtain ⟨hl, hsender, hkbgp, hap, hhop, hchild⟩ := hf
  obtain ⟨st, hst, heq⟩ := update_ok N hstep v Y x (input_nh hx)
  rw [heq]
  obtain ⟨r, hr, hrd, hrbgp, hrkeep⟩ := hgood
  have hrU : r ∈ U u.val := fits_dst (Every.ofKeeps (hY u)).2.2.1 hr hrd
  rw [← hsender] at hrU
  have hh0 := hhop
  unfold hopB at hh0
  have hh := all_dst hh0 hrU hrd
  simp only [hrbgp, Bool.not_true, Bool.false_or] at hh
  split at hh
  case h_2 => cases hh
  rename_i y hy
  split at hh
  case h_2 => cases hh
  rename_i z hz
  simp only [Bool.and_eq_true] at hh
  obtain ⟨hzd, hzres⟩ := hh
  obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp hkbgp
  have hchild' := hchild
  unfold childB at hchild'
  simp only [Bool.and_eq_true] at hchild'
  obtain ⟨⟨hbase, hmp⟩, hUv⟩ := hchild'
  split at hmp
  case h_2 => cases hmp
  rename_i p hp
  have hk : N.routers[l.sender]? = some N.routers[u] := by
    rw [hsender]; simp [u.isLt]
  have hXk : N.states Y l.sender = Y u := by rw [hsender]; exact states_fin Y u
  have hXv : N.states Y N.routers[v].index = Y v := by rw [hidx v]; exact states_fin Y v
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    rw [hXv]
    unfold resolvedB at hzres
    unfold resolvedIn
    split
    · rename_i nh hnh
      rw [hnh] at hzres
      simp only [Bool.or_eq_true] at hzres ⊢
      rcases hzres with h | h
      · exact Or.inl h
      · exact Or.inr (resolvable_of_connCovers hconn h)
    · rfl
  rw [← hXk] at hr hrkeep
  obtain ⟨b, hb, hbn⟩ := child_best hst hp hl hk hpk hap hr hrkeep hy hz hres
  have hzd' : z.network = FatTree.dst := by simpa [dstB] using hzd
  rw [hzd'] at hbn
  have hkeeps := step_keeps hstep hidx hblock hwan v Y x st hst hY
  have hbU : b ∈ U v.val := fits_dst (Every.ofKeeps hkeeps).2.2.1 hb hbn
  have hbnr := all_dst hUv hbU hbn
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbnr
  have hc : N.blockRouterCheck dstB U (fun _ _ => #[]) N.routers[v] = true := by
    have := hblock
    simp only [Array.all_eq_true'] at this
    exact this _ (router_mem v)
  have hs := keeps_states hY
  have hbase' : N.routers[v].base.all (outsideB dstB ·.network) = true := by
    simpa [outsideB] using hbase
  have hold : KeepsBlock dstB (U N.routers[v].index) (N.states Y N.routers[v].index) := hs _
  obtain ⟨m, hm, hmn, hmact⟩ := active_of_best hst hc hbase' hold (fun l _ => hs _) (fun l _ => hs _)
    hp (by simpa using hmp) hb (by simp [dstB, hbn]) hbnr.1
  rw [hbn] at hmn
  have hmU : m ∈ U v.val := fits_dst (Every.ofKeeps hkeeps).2.2.1 hm hmn
  have hmb := all_dst hUv hmU hmn
  simp only [Bool.and_eq_true] at hmb
  exact ⟨m, hm, hmn, hmb.2, by simp [keepB, hmact]⟩

include hstep hidx hblock hwan in
/-- **The origin**: once its main RIB has its connected routes, `edge0_0` selects after every
update a route it sends. -/
theorem root_update (v : Fin N.size) (hr : rootB N U v.val = true)
    (Y : Fin N.size → RouterState) (x : Input) (hx : Open N v x)
    (hY : ∀ k : Fin N.size, KeepsBlock dstB (U k.val) (Y k))
    (hconn : ConnOk N.routers[v] (Y v)) : Good N v (N.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok N hstep v Y x (input_nh hx)
  rw [heq]
  unfold rootB at hr
  have hget : N.routers[v.val]? = some N.routers[v] := by simp [v.isLt]
  rw [hget] at hr
  simp only at hr
  split at hr
  case h_2 => cases hr
  rename_i p hp
  simp only [Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨hex, hann⟩, hagg⟩, hpolc⟩, hU⟩ := hr
  split at hpolc
  case h_2 => cases hpolc
  rename_i pol hpol
  obtain ⟨c0, hc0, hc0'⟩ := Array.any_eq_true'.mp hpolc
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc0'
  obtain ⟨⟨⟨ha, hm⟩, hnr⟩, hred⟩ := hc0'
  split at hred
  case h_2 => cases hred
  rename_i o0 ho0
  have ho0n : o0.network = FatTree.dst := by simpa using hred
  have hXv : N.states Y N.routers[v].index = Y v := by rw [hidx v]; exact states_fin Y v
  have hc0m : c0 ∈ (N.states Y N.routers[v].index).main := by
    rw [hXv]; obtain ⟨_, _, hcc⟩ := hconn; exact hcc c0 hc0 ha hm hnr
  have hkeeps := step_keeps hstep hidx hblock hwan v Y x st hst hY
  obtain ⟨b, hb, hbn, hbb, hbk⟩ := root_good hst hp hex hpol hc0m ho0
    (by simpa using hann) (by simpa using hagg) (by
      intro b hb hbn
      rw [ho0n] at hbn
      have hbU : b ∈ U v.val := fits_dst (Every.ofKeeps hkeeps).2.2.1 hb hbn
      have := all_dst hU hbU hbn
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at this
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, by simpa using h.2⟩)
  exact ⟨b, hb, hbn.trans ho0n, hbb, hbk⟩

end


section

variable {N : Network} {U : Nat → Array Route}
  (hstep : N.stepCheck = true) (hidx : ∀ i : Fin N.size, N.routers[i].index = i.val)
  (hblock : N.routers.all (N.blockRouterCheck dstB U (fun _ _ => #[])) = true)
  (hwan : N.routers.all (fun r => r.externalPeers.all fun e => wanOk r.config e.2 FatTree.dst) = true)

include hstep hidx hblock hwan in
/-- **Every router of the tree eventually always selects a route it sends.** -/
theorem ev_good (ψ : Schedule N.size) (hlive : ∀ i, ψ.Live i) (hself : ∀ i, ψ.Fresh i i)
    (env : N.system.Env) (henv : ∀ t i, Open N i (env t i))
    (root : Fin N.size) (hroot : rootB N U root.val = true)
    (parent : Nat → Option Nat) (rank : Nat → Nat)
    (hchild : ∀ v : Fin N.size, v ≠ root → (parent v.val).isSome = true →
      ∃ u : Fin N.size, ∃ l, rank u.val < rank v.val ∧ (u = root ∨ (parent u.val).isSome = true) ∧
        ψ.Fresh v u ∧ ChildFacts N U v u l) :
    ∀ v : Fin N.size, (v = root ∨ (parent v.val).isSome = true) →
      ∃ T, ∀ t, T ≤ t → Good N v (N.system.run ψ env N.init t v) := by
  have hkeep := keeps_always (U := U) hstep hidx hblock hwan ψ env henv
  have hconnEv : ∀ i : Fin N.size, ∃ T, ∀ t, T ≤ t → ConnOk N.routers[i] (N.system.run ψ env N.init t i) :=
    fun i => eventually_of_updates N.system ψ env N.init i _ (hlive i)
      ⟨0, fun t _ _ => connOk_update hstep i _ _ (henv _ _)⟩
  have hconnRead : ∀ i : Fin N.size, ∃ T, ∀ t, T ≤ t →
      ConnOk N.routers[i] (N.system.run ψ env N.init (ψ.dataTime (t + 1) i i) i) :=
    fun i => reads_eventually N.system ψ env N.init i i _ (hself i) (hconnEv i)
  suffices h : ∀ m, ∀ v : Fin N.size, rank v.val = m → (v = root ∨ (parent v.val).isSome = true) →
      ∃ T, ∀ t, T ≤ t → Good N v (N.system.run ψ env N.init t v) from
    fun v hv => h _ v rfl hv
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro v hvm hv
    by_cases hvr : v = root
    · subst hvr
      obtain ⟨T0, hT0⟩ := hconnRead v
      exact eventually_of_updates N.system ψ env N.init v _ (hlive v)
        ⟨T0, fun t ht _ => root_update hstep hidx hblock hwan v hroot _ _ (henv _ _)
          (fun k => hkeep _ k) (hT0 t ht)⟩
    · have hp : (parent v.val).isSome = true := by
        rcases hv with h | h
        · exact absurd h hvr
        · exact h
      obtain ⟨u, l, hrk, hu, hfresh, hf⟩ := hchild v hvr hp
      have hgu := ih (rank u.val) (by omega) u rfl hu
      have hgr := reads_eventually N.system ψ env N.init v u _ hfresh hgu
      obtain ⟨T0, hT0⟩ := eventually_and hgr (hconnRead v)
      exact eventually_of_updates N.system ψ env N.init v _ (hlive v)
        ⟨T0, fun t ht _ => child_update hstep hidx hblock hwan v u l hf _ _ (henv _ _)
          (fun k => hkeep _ k) (hT0 t ht).1 (hT0 t ht).2⟩

end

end FatTree.Open.K20.Trial
