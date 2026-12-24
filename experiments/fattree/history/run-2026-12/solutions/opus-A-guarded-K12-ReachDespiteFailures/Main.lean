import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Lemmas
import experiments.fattree.runs.trial.Sched

/-!
# The proof, router by router

* `inv_run`: every router always keeps the block of the destination in `U` and holds only
  forwarding routes.
* `baseIn_update`: after an update, a router's main RIB has a route for each prefix of its
  connected routes, so the next hops of its neighbors resolve.
* `good_update_link`: a router that reads, over a certified session, a neighbor that selects a
  route for the destination selects one too; `good_update_origin`: `edge0_0` selects one once
  its main RIB has its connected routes.
-/

namespace FatTree.Guarded.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

attribute [local irreducible] FatTree.Guarded.K12.network

abbrev N : Network := network

/-- The invariant of router `i`. -/
def Inv (i : Fin N.size) (x : RouterState) : Prop := KeepsBlock blk (U i.val) x ∧ AllFwd x

/-- The main RIB of router `i` has a route for the prefix of each of its connected routes. -/
def BaseIn (i : Fin N.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ c ∈ N.routers[i].base, ∃ y ∈ x.main, y.network = c.network

/-- The router selects a route for the destination that may be a BGP candidate. -/
def Good (x : RouterState) : Prop := ∃ r ∈ x.bgpBest, r.network = dst ∧ candB r = true

/-! ## Facts from the checks -/

theorem routers_getD (j : Fin N.size) : N.routers.getD j.val default = N.routers[j] := by
  simp [Array.getD_eq_getD_getElem?]

theorem sessions_at (j : Fin N.size) :
    N.routers[j].index = j.val ∧ ∀ l ∈ N.routers[j].bgpLinks,
      l.sender ≠ j.val ∧ l.sender < N.size ∧
      (∃ k, N.routers[l.sender]? = some k ∧ k.bgp.isSome = true) ∧
      l.session.reverse.additionalPaths = false ∧ l.session.reverse.advertiseInactive = true := by
  have h := sessions_ok
  simp only [sessionsB, List.all_eq_true, List.mem_range] at h
  have h := h j.val j.isLt
  rw [routers_getD] at h
  simp only [Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', bne_iff_ne, ne_eq,
    decide_eq_true_eq, Bool.not_eq_true'] at h
  refine ⟨h.1, fun l hl => ?_⟩
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h.2 l hl
  refine ⟨h1, h2, ?_, h4, h5⟩
  revert h3
  cases hk : N.routers[l.sender]? with
  | none => simp
  | some k => intro h3; exact ⟨k, rfl, h3⟩

theorem index_eq (j : Fin N.size) : N.routers[j].index = j.val := (sessions_at j).1

theorem admin_at (j : Fin N.size) :
    N.routers[j].config.keepsAdmin = true ∧ N.routers[j].announcements = #[] ∧
      N.routers[j].externalPeers = #[] ∧
      (∃ p, N.routers[j].bgp = some p ∧ p.aggregates = #[]) ∧
      ∀ l ∈ N.routers[j].bgpLinks,
        20 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session) := by
  have h := admin_ok
  simp only [adminB, Array.all_eq_true'] at h
  have h := h _ (Array.getElem_mem j.isLt)
  simp only [Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, ?_, h5⟩
  revert h4
  cases hp : N.routers[j].bgp with
  | none => simp
  | some p => intro h4; exact ⟨p, rfl, by simpa using h4⟩

theorem base_at (j : Fin N.size) : ∀ c ∈ N.routers[j].base, c.nonRouting = false := by
  have h := base_ok
  simp only [baseB, Array.all_eq_true'] at h
  intro c hc
  simpa using h _ (Array.getElem_mem j.isLt) c hc

/-! ## Invariants -/

theorem states_inv {Y : N.system.States} (hY : ∀ k, Inv k (Y k)) (m : Nat) :
    KeepsBlock blk (U m) (N.states Y m) ∧ AllFwd (N.states Y m) := by
  by_cases h : m < N.size
  · have e : N.states Y m = Y ⟨m, h⟩ := by simp [Network.states, h] <;> rfl
    rw [e]; exact hY ⟨m, h⟩
  · have e : N.states Y m = {} := by simp [Network.states, h]
    rw [e]; exact ⟨keepsBlock_empty, by simp [AllFwd, RouterState.routes, Every]⟩

theorem update_eq (i : Fin N.size) (Y : N.system.States) :
    ∃ st, N.routers[i].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update i Y #[] = st :=
  update_ok N stepCheck_ok i Y #[] (by simp)

theorem inv_update (i : Fin N.size) (Y : N.system.States) (hY : ∀ k, Inv k (Y k)) :
    Inv i (N.system.update i Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_eq i Y
  rw [hupd]
  have hS := states_inv hY
  refine ⟨?_, ?_⟩
  · have hc : N.blockRouterCheck blk U menu N.routers[i] = true := by
      have h := block_ok
      simp only [Array.all_eq_true'] at h
      exact h _ (Array.getElem_mem i.isLt)
    have := step_block (menu := menu) hst hc (by rw [index_eq]; exact (hS i.val).1) (by simp)
      (fun l _ => (hS l.sender).1) (fun l _ => (hS l.sender).1) (fun l _ => (hS l.sender).1)
    rwa [index_eq] at this
  · have hc : fwdRouterB N.routers[i] = true := by
      have h := fwd_ok
      simp only [Array.all_eq_true'] at h
      exact h _ (Array.getElem_mem i.isLt)
    exact step_fwd hst hc (fun k => (hS k).2) (by simp)

theorem inv_run (ψ : Schedule N.size) (env : N.system.Env) (henv : ∀ t i, Quiet N i (env t i)) :
    ∀ t k, Inv k (N.system.run ψ env N.init t k) :=
  N.system.run_invariant_adm (Quiet N) Inv N.init
    (fun _ => ⟨keepsBlock_empty, by simp [Network.init, AllFwd, RouterState.routes, Every]⟩)
    (fun i Y x hx hY => by
      have hx : x = #[] := hx
      subst hx
      exact inv_update i Y hY) ψ env henv

/-! ## Connected routes -/

theorem baseIn_update (i : Fin N.size) (Y : N.system.States) :
    BaseIn i (N.system.update i Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_eq i Y
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun c hc => ?_⟩
  rw [hmain]
  exact mainRib_nonempty ⟨c, Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hc)))), rfl, base_at i c hc⟩

/-! ## Selecting a route for the destination -/

theorem states_fin (Y : N.system.States) (j : Fin N.size) : N.states Y j.val = Y j := by
  simp [Network.states] <;> rfl

theorem states_lt (Y : N.system.States) {m : Nat} (h : m < N.size) : N.states Y m = Y ⟨m, h⟩ := by
  simp [Network.states, h] <;> rfl

theorem mainRib_routing {rs : Array Route} {y : Route} (hy : y ∈ mainRib rs) :
    y.nonRouting = false := by
  have := (Array.mem_filter.mp (mem_dedup hy)).1
  simpa using (Array.mem_filter.mp this).2

/-- A router whose candidates have a route for the destination selects one. -/
theorem good_of_cands (j : Fin N.size) (Y : N.system.States)
    (h : ∀ p cands, N.routers[j].bgp = some p →
      N.routers[j].bgpCandidates N.routers p (N.states Y) (Y j) (Rib.ofRoutes (Y j).main) #[] =
        .ok cands → ∃ z ∈ cands, z.network = dst) :
    Good (N.system.update j Y #[]) := by
  obtain ⟨st, hst, hupd⟩ := update_eq j Y
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨hka, hann, hext, ⟨p, hp, hagg⟩, hlink⟩ := admin_at j
  rw [index_eq, states_fin] at hbgp
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨z, hz, hzn⟩ := h p cands hp hc
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y j).main) (old := (Y j).bgp) hz
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y j).main) (Y j).bgp
      cands).2 := congrArg Prod.snd heq
  refine ⟨b, hbest ▸ hb, hbn.trans hzn, ?_⟩
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hadm := bgpCandidates_admin hc hka hann hagg (m := 20) (fun e he => by rw [hext] at he; simp at he) hlink b hbc
  unfold candB
  cases hnr : b.nonRouting
  · simpa using hadm hnr
  · rfl

/-- The next hop of a route that `resolvesB` accepts resolves in the main RIB. -/
theorem resolved_of (j : Fin N.size) {x : RouterState} (hb : BaseIn j x) (hf : AllFwd x)
    {z : Route} (hres : resolvesB N.routers[j] z = true) :
    resolvedIn (Rib.ofRoutes x.main) z = true := by
  unfold resolvesB at hres
  split at hres
  · rename_i nh hnh
    obtain ⟨c, hc, hcc⟩ := Array.any_eq_true'.mp hres
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcc
    obtain ⟨rs, hm, hall⟩ := hb
    obtain ⟨y, hy, hyn⟩ := hall c hc
    have hfwd : y.nonForwarding = false := (AllFwd.tables hf).1 y hy
    unfold resolvedIn
    rw [hnh]
    simp only [Bool.or_eq_true]
    right
    rw [hm] at hy ⊢
    exact resolvable_mainRib hy hfwd c.network.len.isLt (by rw [hyn]; exact hcc.2)
  · cases hres

/-- **One link.** A router that reads, over a certified session, a neighbor that selects a
route for the destination, and whose main RIB has its connected routes, selects one. -/
theorem good_update_link (j : Fin N.size) (Y : N.system.States) (hY : ∀ k, Inv k (Y k))
    (hbase : BaseIn j (Y j)) {l : BgpLink} (hl : l ∈ N.routers[j].bgpLinks)
    (hcert : certB j.val l = true) (hk : l.sender < N.size) (hgood : Good (Y ⟨l.sender, hk⟩)) :
    Good (N.system.update j Y #[]) := by
  apply good_of_cands
  intro p cands hp hc
  obtain ⟨_, _, ⟨kr, hkr, hkbgp⟩, hadd, hadv⟩ := (sessions_at j).2 l hl
  obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp hkbgp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hkr
  have hxs2 := hxs
  rw [states_lt Y hk] at hxs2
  obtain ⟨rk, hrk, hrkn, hrkc⟩ := hgood
  have hrkin : InBlock blk rk := by simp [InBlock, blk, hrkn]
  have hrkU : rk ∈ U l.sender := (Every.ofKeeps (hY ⟨l.sender, hk⟩).1).2.2.1 rk hrk hrkin
  unfold certB at hcert
  rw [hkr, routers_getD] at hcert
  simp only [Array.all_eq_true'] at hcert
  have hc1 := hcert rk hrkU
  simp only [hrkin, hrkc, Bool.not_true, Bool.false_or] at hc1
  split at hc1
  · rename_i e he
    split at hc1
    · rename_i z hz
      simp only [Bool.and_eq_true, beq_iff_eq] at hc1
      have he' := exports_mem_adv hxs2 hpk hadd hadv hrk he
      have hres := resolved_of j hbase (hY j).2 hc1.2
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl kr hkr xs hxs e he' z hz hres
      exact ⟨y, hy, (congrArg Prod.fst hyk).trans hc1.1⟩
    · cases hc1
  · cases hc1

/-- **The origin.** `edge0_0`, once its main RIB has its connected routes, selects a route for
the destination. -/
theorem good_update_origin (j : Fin N.size) (hj : j.val = e00) (Y : N.system.States)
    (hY : ∀ k, Inv k (Y k)) (hbase : BaseIn j (Y j)) : Good (N.system.update j Y #[]) := by
  apply good_of_cands
  intro p cands hp hc
  have h := origin_ok
  unfold originB at h
  have hget : N.routers[e00]? = some N.routers[j] := by
    rw [← hj]; simp
  rw [hget] at h
  simp only [Bool.and_eq_true, beq_iff_eq, hp] at h
  obtain ⟨⟨⟨_, hexp⟩, hbaseDst⟩, h⟩ := h
  split at h
  · cases h
  · rename_i pol hfind
    obtain ⟨c, hc0, hcn⟩ := Array.any_eq_true'.mp hbaseDst
    obtain ⟨rs, hm, hall⟩ := hbase
    obtain ⟨y, hy, hyn⟩ := hall c hc0
    have hyd : y.network = dst := by rw [hyn]; simpa using hcn
    have hyin : InBlock blk y := by simp [InBlock, blk, hyd]
    have hyU : y ∈ U e00 := by
      rw [← hj]; exact (Every.ofKeeps (hY j).1).1 y hy hyin
    have hnr : y.nonRouting = false := mainRib_routing (hm ▸ hy)
    simp only [Array.all_eq_true'] at h
    have h1 := h y hyU
    simp only [hyin, hnr, Bool.not_true, Bool.false_or] at h1
    split at h1
    · rename_i y' hred
      obtain ⟨z, hz, hzn⟩ := originated_cand hc (name := p.redistributionPolicy)
        (mech := .redistribute) (by split <;> simp) hfind hy hred
      exact ⟨z, hz, hzn.trans (by simpa using h1)⟩
    · cases h1

end FatTree.Guarded.K12.Sol
