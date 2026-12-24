import experiments.fattree.runs.trial.Data
import experiments.fattree.runs.trial.Lemmas

/-!
# One router's update: what it keeps, and when it selects a route for the destination

For any network `N` and sets `U` that pass the checks of `Data.lean`.
-/

namespace FatTree.Irregular.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

/-- The router selects a BGP route for the destination. -/
def Sel (x : RouterState) : Prop := ∃ r, Selects x r

/-- The best paths are BGP routes. -/
def NoConn (x : RouterState) : Prop := ∀ y ∈ x.bgpBest, y.protocol = .bgp ∨ y.protocol = .ibgp

/-- What every router keeps at every time. -/
def Inv (U : Nat → Array Route) (k : Nat) (x : RouterState) : Prop :=
  KeepsBlock blk (U k) x ∧ AllFwd x ∧ NoConn x

/-- The main RIB was built from the router's base routes, among others. -/
def Res (r : Router) (x : RouterState) : Prop := ∃ rs, x.main = mainRib rs ∧ ∀ b ∈ r.base, b ∈ rs

theorem inv_empty (U : Nat → Array Route) (k : Nat) : Inv U k {} := by
  refine ⟨keepsBlock_empty, ?_, ?_⟩
  · simp [AllFwd, RouterState.routes, Every]
  · simp [NoConn]

structure Facts (N : Network) (U : Nat → Array Route) : Prop where
  step : N.stepCheck = true
  facts : N.routers.all (routerFacts N U) = true
  index : indexFacts N = true

variable {N : Network} {U : Nat → Array Route}

theorem Facts.idx (hF : Facts N U) (i : Fin N.size) : N.routers[i].index = i.val := by
  have h := hF.index
  simp only [indexFacts, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  have := h i.val i.isLt
  rwa [getElem!_pos N.routers i.val i.isLt] at this

theorem Facts.router (hF : Facts N U) (i : Fin N.size) : routerFacts N U N.routers[i] = true := by
  have h := hF.facts
  rw [Array.all_eq_true'] at h
  exact h _ (Array.getElem_mem _)

theorem Facts.mem (hF : Facts N U) {r : Router} (hr : r ∈ N.routers) :
    routerFacts N U r = true := by
  have h := hF.facts
  rw [Array.all_eq_true'] at h
  exact h _ hr

structure RF (N : Network) (U : Nat → Array Route) (r : Router) : Prop where
  block : N.blockRouterCheck blk U (fun _ _ => #[]) r = true
  fwd : fwdRouterB r = true
  ann : r.announcements = #[]
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates = #[]
  links : ∀ l ∈ r.bgpLinks, l.session.reverse.advertiseInactive = true ∧
    l.session.reverse.additionalPaths = false ∧ l.sender < N.size

theorem rf_of {r : Router} (h : routerFacts N U r = true) : RF N U r := by
  simp only [routerFacts, Bool.and_eq_true, Array.all_eq_true', Bool.not_eq_true',
    decide_eq_true_eq, Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨hb, hf⟩, ha⟩, hp⟩, hl⟩ := h
  refine ⟨hb, hf, ha, ?_, fun l hl' => ⟨(hl l hl').1.1, (hl l hl').1.2, (hl l hl').2⟩⟩
  split at hp
  · rename_i p hp'
    exact ⟨p, hp', by simpa using hp⟩
  · cases hp

theorem states_keeps (hinv : ∀ k : Fin N.size, Inv U k (Y k)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) := by
  unfold Network.states
  split
  · exact (hinv ⟨k, ‹_›⟩).1
  · exact keepsBlock_empty

theorem states_fwd (hinv : ∀ k : Fin N.size, Inv U k (Y k)) (k : Nat) :
    AllFwd (N.states Y k) := by
  unfold Network.states
  split
  · exact (hinv ⟨k, ‹_›⟩).2.1
  · exact (inv_empty U k).2.1

theorem states_self (hF : Facts N U) (Y : Fin N.size → RouterState) (i : Fin N.size) :
    N.states Y N.routers[i].index = Y i := by
  rw [hF.idx i]
  unfold Network.states
  rw [dif_pos i.isLt]

/-- **An update keeps the invariant**, and builds the main RIB from the base routes. -/
theorem update_inv (hF : Facts N U) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hinv : ∀ k : Fin N.size, Inv U k (Y k)) :
    Inv U i (N.system.update i Y #[]) ∧ Res N.routers[i] (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_ok N hF.step i Y #[] (by simp)
  rw [heq]
  have hrf := rf_of (hF.router i)
  have hold := states_keeps hinv N.routers[i].index
  rw [hF.idx i] at hold
  have hk := step_block hst hrf.block (by rw [hF.idx i]; exact hold) (by simp)
    (fun l _ => states_keeps hinv _) (fun l _ => states_keeps hinv _)
    (fun l _ => states_keeps hinv _)
  rw [hF.idx i] at hk
  have hfw := step_fwd hst hrf.fwd (states_fwd hinv) (by simp)
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨p, hp, hagg⟩ := hrf.bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨⟨hk, hfw, ?_⟩, ⟨_, hmain, ?_⟩⟩
  · intro y hy
    have hy' := hy
    rw [show st.bgpBest = _ from congrArg Prod.snd hsel] at hy'
    exact bgpCandidates_protocol hc hrf.ann hagg (mem_selectBgp (Or.inr hy'))
  · intro b hb
    simp only [Array.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hb))))

theorem dst_blk : blk dst = true := by simp [blk]

/-- A next hop that `nhOk` accepts resolves in a main RIB built from the base routes. -/
theorem resolved_of (r : Router) (x : RouterState) (hres : Res r x) (hfw : AllFwd x) (z : Route)
    (hz : nhOk r z = true) : resolvedIn (Rib.ofRoutes x.main) z = true := by
  unfold nhOk at hz
  unfold resolvedIn
  split
  · rename_i nh hnh
    rw [hnh] at hz
    simp only [Bool.or_eq_true] at hz ⊢
    rcases hz with hz | hz
    · exact Or.inl hz
    · right
      obtain ⟨b, hb, hbc⟩ := Array.any_eq_true'.mp hz
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hbc
      obtain ⟨⟨hnr, hnf⟩, hnet⟩ := hbc
      obtain ⟨rs, hmain, hbase⟩ := hres
      obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨b, hbase b hb, rfl, hnr⟩
      have hyf : y.nonForwarding = false := by
        have h := hfw
        unfold AllFwd RouterState.routes at h
        apply h
        simp only [Array.mem_append]
        left; left; left; left; left; left; left; left
        rw [hmain]; exact hy
      rw [hmain]
      exact resolvable_mainRib hy hyf b.network.len.isLt (by rw [hyn]; exact hnet)
  · rfl

theorem sendOk_spec {r k : Router} {l : BgpLink} {u : Route} (h : sendOk r k l u = true) :
    ∃ e z, Bgp.exportRoute k.config l.session.reverse u = .ok (some e) ∧
      Bgp.importRoute r.config l.session e = .ok (some z) ∧ nhOk r z = true := by
  unfold sendOk at h
  split at h
  · rename_i e he
    split at h
    · rename_i z hz
      exact ⟨e, z, he, hz, h⟩
    · cases h
  · cases h

/-- **A router selects a route for the destination after it updates**, when it reads a
neighbor that selects one, over a link that passes `linkOk`, and its own main RIB was built
from its base routes. -/
theorem update_sel_child (hF : Facts N U) (i : Fin N.size) {l : BgpLink}
    (hl : l ∈ N.routers[i].bgpLinks) (hok : linkOk N U N.routers[i] l = true)
    (j : Fin N.size) (hj : j.val = l.sender) (Y : Fin N.size → RouterState)
    (hinv : ∀ k : Fin N.size, Inv U k (Y k)) (hres : Res N.routers[i] (Y i)) (hsel : Sel (Y j)) :
    Sel (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_ok N hF.step i Y #[] (by simp)
  rw [heq]
  have hrf := rf_of (hF.router i)
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨p, hp, _⟩ := hrf.bgp
  obtain ⟨cands, hc, hsel'⟩ := Router.bgpStep_cands hp hbgp
  -- The neighbor.
  unfold linkOk at hok
  split at hok
  case h_2 => cases hok
  rename_i k hk
  have hkj : N.routers[j] = k := by
    have : N.routers[l.sender]? = some N.routers[j] := by
      rw [← hj]; exact Array.getElem?_eq_getElem j.isLt
    rw [this] at hk; exact Option.some.inj hk
  have hkrf := rf_of (hF.router j)
  rw [hkj] at hkrf
  obtain ⟨pk, hpk, _⟩ := hkrf.bgp
  obtain ⟨hadv, hadd, _⟩ := hrf.links l hl
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hYj : N.states Y l.sender = Y j := by
    unfold Network.states; rw [dif_pos (hj ▸ j.isLt)]; exact congrArg Y (Fin.ext hj.symm)
  -- The route the neighbor selects.
  obtain ⟨u, hu, hun⟩ := hsel
  have hinvj := hinv j
  have huU : u ∈ U l.sender := by
    rw [← hj]
    exact (Every.ofKeeps hinvj.1).2.2.1 u hu (by show blk u.network = true; rw [hun]; exact dst_blk)
  have huproto := hinvj.2.2 u hu
  rw [Array.all_eq_true'] at hok
  have hou := hok u huU
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hou
  rcases hou with (hou | hou) | hou
  · rw [hun, dst_blk] at hou; cases hou
  · rcases huproto with h | h <;> simp [h] at hou
  obtain ⟨e, z, he, hz, hnh⟩ := sendOk_spec hou
  have hex : e ∈ xs := exports_mem_adv hxs hpk hadd hadv (by rw [hYj]; exact hu) he
  have hres' : resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) z = true := by
    rw [states_self hF Y i]
    exact resolved_of _ _ hres (hinv i).2.1 z hnh
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs e hex z hz hres'
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
    (old := (N.states Y N.routers[i].index).bgp) hy
  refine ⟨b, ?_, ?_⟩
  · rw [show st.bgpBest = _ from congrArg Prod.snd hsel']; exact hb
  · rw [hbn]
    have h1 : y.network = z.network := congrArg Prod.fst hyk
    rw [h1, (Reasoning.importRoute_network hz).1, (Reasoning.exportRoute_network he).1, hun]

/-- **The root selects its route for the destination after it updates**, when its own main RIB
was built from its base routes. -/
theorem update_sel_root (hF : Facts N U) (i : Fin N.size) (hroot : rootRouterOk U i N.routers[i] = true)
    (Y : Fin N.size → RouterState)
    (hinv : ∀ k : Fin N.size, Inv U k (Y k)) (hres : Res N.routers[i] (Y i)) :
    Sel (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_ok N hF.step i Y #[] (by simp)
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  unfold rootRouterOk at hroot
  simp only [Bool.and_eq_true, beq_iff_eq] at hroot
  obtain ⟨⟨⟨_, hexp⟩, hbase⟩, hroot⟩ := hroot
  split at hroot
  case h_2 => cases hroot
  rename_i p hp
  split at hroot
  case h_2 => cases hroot
  rename_i pol hpol
  obtain ⟨cands, hc, hsel'⟩ := Router.bgpStep_cands hp hbgp
  -- The main RIB has a route for the destination.
  obtain ⟨b, hb, hbc⟩ := Array.any_eq_true'.mp hbase
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hbc
  obtain ⟨rs, hmain, hbase'⟩ := hres
  obtain ⟨x, hx, hxn⟩ := mainRib_nonempty ⟨b, hbase' b hb, rfl, hbc.2⟩
  have hxnr : x.nonRouting = false := by
    have := (Array.mem_filter.mp (mem_bestBy hx)).2
    simpa using this
  have hxmain : x ∈ (Y i).main := by rw [hmain]; exact hx
  have hxU : x ∈ U N.routers[i].index := by
    rw [hF.idx i]
    exact (Every.ofKeeps (hinv i).1).1 x hxmain
      (by show blk x.network = true; rw [hxn, hbc.1]; exact dst_blk)
  rw [Array.all_eq_true'] at hroot
  have hxo := hroot x hxU
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hxo
  rcases hxo with (hxo | hxo) | hxo
  · rw [hxn, hbc.1, dst_blk] at hxo; cases hxo
  · rw [hxnr] at hxo; cases hxo
  unfold redistOk at hxo
  split at hxo
  case h_2 => cases hxo
  rename_i y hy
  have hxold : x ∈ (N.states Y N.routers[i].index).main := by
    rw [states_self hF Y i]; exact hxmain
  obtain ⟨y', hy', hyn'⟩ := bgpCandidates_orig hc hexp hpol hxold hy
  obtain ⟨c, hcm, hcn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (N.states Y N.routers[i].index).main)
    (old := (N.states Y N.routers[i].index).bgp) hy'
  refine ⟨c, ?_, ?_⟩
  · rw [show st.bgpBest = _ from congrArg Prod.snd hsel']; exact hcm
  · rw [hcn, hyn', Reasoning.redistribute_network hy, hxn, hbc.1]

end FatTree.Irregular.K12.Sol
