import experiments.fattree.runs.trial.Paths
import experiments.fattree.runs.trial.Sched
import experiments.fattree.runs.trial.Live
import experiments.fattree.runs.trial.OpenBlock
import experiments.fattree.runs.trial.Wan

/-!
# The proof, for the fat tree with 20 pods under the policy `open`

* **Invariant** (`inv_run`): at every time, every route a router holds for the destination is one
  of `U i` (`Ucomp`), and its best paths have BGP protocols. The WAN cannot inject the
  destination: the cores' `FROM-WAN` refuses it first (`importRoute_rejects`).
* **Valley-free** (`vf_of_inv`): every route of `U i` for the destination is valley-free (checked).
* **Reach**: `edge0_0` keeps originating the destination (`has_e00`); a router whose neighbor
  keeps a best path for it, over a working link checked by `linkOKB`, keeps one too
  (`has_update`, `spread`). Each edge router has 10 link-disjoint checked paths from `edge0_0`
  (`cPaths`); 9 failed links leave one intact (`pigeon`).
-/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Open.K20.network

abbrev U : Nat → Array Route := Uof Ucomp

/-! ## The checks -/

theorem checks : N.stepCheck = true ∧ cIndex = true ∧ cWan = true ∧ cRouters = true ∧
    cBlock U = true ∧ cVF U = true ∧ cNR U = true ∧ cE00 U = true ∧ cPaths U = true := by
  have h := allChecks_ok
  unfold allChecks allChecksOf at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem getR (i : Fin N.size) : N.routers[i.val]! = N.routers[i] := getElem!_pos N.routers i.val i.isLt

theorem memR (i : Fin N.size) : N.routers[i] ∈ N.routers := Array.getElem_mem i.isLt

theorem index_eq (i : Fin N.size) : N.routers[i].index = i.val := by
  have h := checks.2.1
  unfold cIndex at h
  have := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  rw [getR] at this
  simpa using this

theorem router_facts (i : Fin N.size) :
    SimpleRouter N.routers[i] ∧ BgpAdminPos N.routers[i] ∧
    (∃ p, N.routers[i].bgp = some p ∧ (Bgp.ribSettings p).multipath = false) ∧
    (∀ y ∈ N.routers[i].base, y.nonForwarding = false) ∧
    (∀ l ∈ N.routers[i].bgpLinks, l.sender ≠ i.val ∧ l.session.reverse.additionalPaths = false ∧
      l.sender < N.size) := by
  have h := checks.2.2.2.1
  unfold cRouters at h
  have h := Array.all_eq_true'.mp h _ (memR i)
  simp only [simpleB, adminB, linksB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h9⟩⟩, h10⟩, h11⟩ := h
  refine ⟨⟨Array.isEmpty_iff.mp h1, Array.isEmpty_iff.mp h2, Option.isNone_iff_eq_none.mp h3,
    Option.isNone_iff_eq_none.mp h4⟩, ⟨h5, Array.isEmpty_iff.mp h6, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro p hp
    rw [hp] at h7
    simp only [Bool.and_eq_true] at h7
    exact Array.isEmpty_iff.mp h7.1
  · intro e he
    simpa using Array.all_eq_true'.mp h8 e he
  · intro l hl
    simpa using Array.all_eq_true'.mp h9 l hl
  · split at h7
    · rename_i p hp
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h7
      exact ⟨p, hp, h7.2⟩
    · cases h7
  · intro y hy
    simpa using Array.all_eq_true'.mp h10 y hy
  · intro l hl
    have := Array.all_eq_true'.mp h11 l hl
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq] at this
    rw [index_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩

theorem states_eq (Y : Fin N.size → RouterState) (i : Fin N.size) : N.states Y i.val = Y i := by
  unfold Network.states
  simp

/-! ## The invariant -/

/-- What every router holds at every time. -/
def Inv (i : Fin N.size) (x : RouterState) : Prop :=
  KeepsBlock blk (U i.val) x ∧ ∀ y ∈ x.bgpBest, BgpProto y

theorem wan_sound {c : Configuration} {s : Bgp.Session} (h : wanRejectsB c s = true) :
    ∃ P n fs l, s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some P ∧
      P.statements = #[.ifThen (.matchPrefixSet (.named n))
        #[.traceable #[.static .returnFalse]] fs] ∧
      c.routeFilterLists.find? n = some l ∧ l.permits FatTree.dst = true := by
  unfold wanRejectsB at h
  split at h
  · rename_i P hP
    split at h
    · rename_i n ts fs hst
      split at h
      · rename_i inner hts
        split at h
        · rename_i hin
          split at h
          · rename_i l hl
            refine ⟨P, n, fs, l, hP, ?_, hl, h⟩
            have h1 : inner = #[.static .returnFalse] := Array.ext' hin
            have h2 : ts = #[.traceable inner] := Array.ext' hts
            apply Array.ext'
            rw [hst, h2, h1]
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem open_nextHop {i : Fin N.size} {x : Input} (hx : FatTree.Open N i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨net, asPath, comms, med, origin, h⟩ := hx a ha
  rw [h]
  rfl

theorem update_eq (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Open N i x) :
    ∃ st, N.routers[i].step N.routers (N.states Y) x = .ok st ∧ N.system.update i Y x = st :=
  update_ok N checks.1 i Y x (open_nextHop hx)

theorem keeps_states (Y : Fin N.size → RouterState) (hY : ∀ k, Inv k (Y k)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) := by
  unfold Network.states
  split
  · rename_i h; exact (hY ⟨k, h⟩).1
  · exact keepsBlock_empty

theorem inv_update (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Open N i x) (hY : ∀ k, Inv k (Y k)) : Inv i (N.system.update i Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_eq i Y x hx
  rw [hupd]
  obtain ⟨_, ⟨_, hann, hagg, _, _⟩, _⟩ := router_facts i
  refine ⟨?_, step_bgpBest_protocol hst hann hagg⟩
  have hidx := index_eq i
  have hc : N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[i] = true := by
    have h := checks.2.2.2.2.1
    unfold cBlock at h
    exact Array.all_eq_true'.mp h _ (memR i)
  have := step_blockO (menu := fun _ _ => #[]) hst hc
    (by rw [hidx]; exact keeps_states Y hY i.val)
    ?_ (fun l _ => keeps_states Y hY l.sender) (fun l _ => keeps_states Y hY l.sender)
    (fun l _ => keeps_states Y hY l.sender)
  · rw [hidx] at this; exact this
  · intro a ha hin e he y hy
    exfalso
    have hwan := checks.2.2.1
    unfold cWan at hwan
    have hw := Array.all_eq_true'.mp (Array.all_eq_true'.mp hwan _ (memR i)) e
      (Array.mem_of_find?_eq_some he)
    obtain ⟨P, n, fs, l, hP, hst, hl, hp⟩ := wan_sound hw
    have hnet : a.2.network = FatTree.dst := by
      have : blk a.2.network = true := hin
      simpa [blk] using this
    exact importRoute_rejects hP hst hl (by rw [hnet]; exact hp) y hy

theorem inv_init (i : Fin N.size) : Inv i (N.init i) :=
  ⟨keepsBlock_empty, fun y hy => by simp [Network.init] at hy⟩

theorem inv_run (ψ : Schedule N.size) (env : N.system.Env)
    (henv : ∀ t i, FatTree.Open N i (env t i)) :
    ∀ t i, Inv i (N.system.run ψ env N.init t i) :=
  N.system.run_invariant_adm (FatTree.Open N) Inv N.init inv_init
    (fun i Y x hx hY => inv_update i Y x hx hY) ψ env henv

/-! ## Valley-free routes -/

theorem upDown_sound {l : List Nat} (h : upDownB l = true) : FatTree.UpThenDown l := by
  unfold upDownB at h
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, hk.1, hk.2⟩

theorem vf_of_inv {i : Fin N.size} {x : RouterState} (hi : Inv i x) {r : Route}
    (hr : FatTree.Selects x r) : FatTree.ValleyFree N i r := by
  have hin : blk r.network = true := by simp [blk, hr.2]
  have hrU : r ∈ U i.val := (Every.ofKeeps hi.1).2.2.1 r hr.1 hin
  have h := checks.2.2.2.2.2.1
  unfold cVF at h
  have h := Array.all_eq_true'.mp (List.all_eq_true.mp h i (List.mem_finRange i)) r hrU
  simp only [hin, Bool.not_true, Bool.false_or] at h
  unfold vfB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upDown_sound h⟩
  · cases h

/-! ## Next hops resolve -/

/-- The main RIB of router `i` is a `mainRib`, and keeps a base route of the prefix of each base
route of distance and metric 0. -/
def ResP (i : Fin N.size) (x : RouterState) : Prop :=
  (∃ rs, x.main = mainRib rs) ∧ ∀ C ∈ N.routers[i].base, C.admin = 0 → C.metric = 0 →
    C.nonRouting = false → ∃ y ∈ x.main, y.network = C.network ∧ y ∈ N.routers[i].base

theorem res_update (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Open N i x) : ResP i (N.system.update i Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_eq i Y x hx
  rw [hupd]
  obtain ⟨hs, ha, _⟩ := router_facts i
  exact ⟨⟨_, step_main_simple hst hs⟩, fun C hC h0 hm hnr => step_main_base hst hs ha hC h0 hm hnr⟩

theorem resolved_of_res {i : Fin N.size} {x : RouterState} (hres : ResP i x) {z : Route}
    (hz : resolvesB N.routers[i] z = true) : resolvedIn (Rib.ofRoutes x.main) z = true := by
  unfold resolvedIn
  unfold resolvesB at hz
  cases hnh : z.nextHop with
  | ip nh =>
    rw [hnh] at hz
    simp only [Bool.or_eq_true] at hz ⊢
    rcases hz with hz | hz
    · exact Or.inl hz
    · right
      obtain ⟨C, hC, hCc⟩ := Array.any_eq_true'.mp hz
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hCc
      obtain ⟨⟨⟨h0, hm⟩, hnr⟩, hnet⟩ := hCc
      obtain ⟨⟨rs, hrs⟩, hb⟩ := hres
      obtain ⟨y, hy, hyn, hyb⟩ := hb C hC h0 hm hnr
      rw [hrs] at hy ⊢
      generalize hL : C.network.len = L at hnet
      exact resolvable_mainRib hy ((router_facts i).2.2.2.1 y hyb) L.isLt (by rw [hyn, hnet])
  | iface _ _ => rfl
  | discard => rfl

/-! ## Spreading over a link -/

theorem has_update (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Open N i x) (hY : ∀ k, Inv k (Y k)) (u : Fin N.size)
    (hlink : linkOKB U u.val i.val = true) (hres : ResP i (Y i))
    (hhas : HasP FatTree.dst N.routers[u] (Y u)) :
    HasP FatTree.dst N.routers[i] (N.system.update i Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_eq i Y x hx
  have hinv := inv_update i Y x hx hY
  rw [hupd] at hinv ⊢
  obtain ⟨hs, ha, ⟨p, hp, hmp⟩, hnf, hlinks⟩ := router_facts i
  unfold linkOKB at hlink
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hlink
  obtain ⟨⟨_, hne⟩, hany⟩ := hlink
  rw [getR] at hany
  obtain ⟨l, hl, hl2⟩ := Array.any_eq_true'.mp hany
  simp only [Bool.and_eq_true, beq_iff_eq] at hl2
  obtain ⟨hsu, hsend⟩ := hl2
  obtain ⟨_, hadd, _⟩ := hlinks l hl
  have hk : N.routers[l.sender]? = some N.routers[u] := by
    rw [hsu]; exact Array.getElem?_eq_getElem u.isLt
  obtain ⟨_, _, ⟨pk, hpk, _⟩, _, _⟩ := router_facts u
  have hXu : N.states Y l.sender = Y u := by rw [hsu]; exact states_eq Y u
  have hXi : N.states Y N.routers[i].index = Y i := by rw [index_eq]; exact states_eq Y i
  have hsendX : ∀ x' ∈ (N.states Y l.sender).bgpBest, x'.network = FatTree.dst → ∃ e z,
      Bgp.exportRoute N.routers[u].config l.session.reverse x' = .ok (some e) ∧
      Bgp.importRoute N.routers[i].config l.session e = .ok (some z) ∧
      resolvedIn (Rib.ofRoutes (N.states Y N.routers[i].index).main) z = true := by
    intro x' hx' hxd
    rw [hXu] at hx'
    have hxU : x' ∈ U u.val := (Every.ofKeeps (hY u).1).2.2.1 x' hx'
      (by show blk x'.network = true; simp [blk, hxd])
    have hxp : BgpProto x' := (hY u).2 x' hx'
    have hxp' : bgpProtoB x' = true := by
      unfold bgpProtoB; rcases hxp with h | h <;> simp [h]
    unfold sendOKB at hsend
    rw [hk] at hsend
    simp only at hsend
    have := Array.all_eq_true'.mp hsend x' (by rw [hsu]; exact hxU)
    simp only [blk, hxd, beq_self_eq_true, Bool.not_true, Bool.false_or, hxp'] at this
    split at this
    · rename_i e he
      split at this
      · rename_i z hz
        rw [getR] at hz this
        refine ⟨e, z, he, hz, ?_⟩
        rw [hXi]
        exact resolved_of_res hres this
      · cases this
    · cases this
  obtain ⟨b, hb, hbd⟩ := step_bgpBest_of_recv hst hp hl hk hpk hadd (by rw [hXu]; exact hhas) hsendX
  · have hbU : b ∈ U i.val := (Every.ofKeeps hinv.1).2.2.1 b hb
      (by show blk b.network = true; simp [blk, hbd])
    have hnr := checks.2.2.2.2.2.2.1
    unfold cNR at hnr
    have hnr := List.all_eq_true.mp hnr i.val (List.mem_range.mpr i.isLt)
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hnr
    rcases hnr with heq | ⟨hnrU, hbase⟩
    · exact absurd heq hne
    · rw [getR] at hbase
      have hb2 := Array.all_eq_true'.mp hnrU b hbU
      simp only [blk, hbd, beq_self_eq_true, Bool.not_true, Bool.false_or,
        Bool.not_eq_true'] at hb2
      refine step_has_of_best hst hs hp hmp ?_ hb hbd hb2
      intro y hy hyd
      have := Array.all_eq_true'.mp hbase y hy
      simp [blk, hyd] at this

/-! ## `edge0_0` originates the destination -/

theorem e00_lt : e00 < N.size := by
  have h := checks.2.2.2.2.2.2.2.1
  unfold cE00 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

def E0 : Fin N.size := ⟨e00, e00_lt⟩

theorem has_e00 (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Open N E0 x) (hY : ∀ k, Inv k (Y k)) (hres : ResP E0 (Y E0)) :
    HasP FatTree.dst N.routers[E0] (N.system.update E0 Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_eq E0 Y x hx
  have hinv := inv_update E0 Y x hx hY
  rw [hupd] at hinv ⊢
  obtain ⟨hs, ha, ⟨p, hp, hmp⟩, hnf, hlinks⟩ := router_facts E0
  have h := checks.2.2.2.2.2.2.2.1
  unfold cE00 at h
  have hg : N.routers[e00]! = N.routers[E0] := getR E0
  rw [hg] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, hexp⟩, hU⟩, hC⟩ := h
  split at hC
  · rename_i C hCl
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hC
    obtain ⟨⟨⟨h0, hm⟩, hnr⟩, horig⟩ := hC
    have hCmem : C ∈ N.routers[E0].base.filter (blk ·.network) := by
      rw [← Array.mem_toList_iff, hCl]; simp
    obtain ⟨hCb, hCblk⟩ := Array.mem_filter.mp hCmem
    have huniq : ∀ y ∈ N.routers[E0].base, blk y.network = true → y = C := by
      intro y hy hyb
      have : y ∈ (N.routers[E0].base.filter (blk ·.network)).toList :=
        Array.mem_toList_iff.mpr (Array.mem_filter.mpr ⟨hy, hyb⟩)
      rw [hCl] at this; simpa using this
    obtain ⟨_, hb⟩ := hres
    obtain ⟨y, hy, hyn, hyb⟩ := hb C hCb h0 hm hnr
    have hyC : y = C := huniq y hyb (by rw [hyn]; exact hCblk)
    subst hyC
    have hXi : N.states Y N.routers[E0].index = Y E0 := by rw [index_eq]; exact states_eq Y E0
    unfold origB at horig
    rw [hp] at horig
    obtain ⟨⟨name, mech⟩, hnm, hpol⟩ := List.any_eq_true.mp horig
    simp only at hpol
    split at hpol
    · rename_i pol hpol'
      split at hpol
      · rename_i o ho
        obtain ⟨b, hb', hbn⟩ := step_bgpBest_of_orig hst hp hnm hpol' (x := y)
          (by rw [hXi]; exact hy) ho
        have hbd : b.network = FatTree.dst := by
          rw [hbn]; simpa [blk] using hpol
        have hbU : b ∈ U E0.val := (Every.ofKeeps hinv.1).2.2.1 b hb'
          (by show blk b.network = true; simp [blk, hbd])
        have hbp : bgpProtoB b = true := by
          unfold bgpProtoB; rcases hinv.2 b hb' with h | h <;> simp [h]
        have := Array.all_eq_true'.mp hU b hbU
        simp only [blk, hbd, beq_self_eq_true, Bool.not_true, Bool.false_or, hbp] at this
        refine ⟨b, hb', hbd, Or.inr ⟨hexp, ?_⟩⟩
        simpa using this
      · cases hpol
    · cases hpol
  · cases hC

/-! ## Runs -/

section Runs

variable (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, FatTree.Link N l.1 l.2)
  (ψ : Schedule N.size) (hψ : ψ.FairExcept (FatTree.bothWays N F))
  (env : N.system.Env) (henv : ∀ t i, FatTree.Open N i (env t i))

/-- The state of router `i` at time `t`. -/
abbrev R (t : Nat) (i : Fin N.size) : RouterState := N.system.run ψ env N.init t i

/-- Router `i` keeps a best path for the destination that it sends, from some time on. -/
def EA (i : Fin N.size) : Prop := ∃ T, ∀ t, T ≤ t → HasP FatTree.dst N.routers[i] (R ψ env t i)

theorem runN_succ (t : Nat) (i : Fin N.size) :
    R ψ env (t + 1) i = if ψ.active (t + 1) i then
      N.system.update i (fun k => R ψ env (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
    else R ψ env t i :=
  System.run_succ _ _ _ _ _ _

include hψ henv in
theorem res_ev (i : Fin N.size) : ∃ T, ∀ t, T ≤ t → ResP i (R ψ env t i) := by
  refine N.system.eventually_of_active ψ env N.init i (hψ.1 i) (ResP i) 0 ?_
  intro t _ ha
  show ResP i (R ψ env (t + 1) i)
  rw [runN_succ]
  simp only [ha, ↓reduceIte]
  exact res_update i _ _ (henv _ _)

include hF in
theorem not_self (i : Fin N.size) : (i, i) ∉ FatTree.bothWays N F := by
  intro h
  unfold FatTree.bothWays at h
  obtain ⟨⟨a, b⟩, hab, hm⟩ := List.mem_flatMap.mp h
  have hab' : a = i ∧ b = i := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.symm, h2.symm⟩
    · exact ⟨h2.symm, h1.symm⟩
  rw [hab'.1, hab'.2] at hab
  obtain ⟨l, hl, hs⟩ := hF (i, i) hab
  exact ((router_facts i).2.2.2.2 l hl).1 hs

include hF hψ henv in
theorem ea_e00 : EA ψ env E0 := by
  obtain ⟨Tr, hTr⟩ := res_ev F ψ hψ env henv E0
  obtain ⟨t1, ht1⟩ := hψ.2 E0 E0 (not_self F hF E0) Tr
  refine N.system.eventually_of_active ψ env N.init E0 (hψ.1 E0) _ t1 ?_
  intro t ht ha
  show HasP FatTree.dst N.routers[E0] (R ψ env (t + 1) E0)
  rw [runN_succ]
  simp only [ha, ↓reduceIte]
  exact has_e00 _ _ (henv _ _) (fun k => inv_run ψ env henv _ k) (hTr _ (ht1 _ (by omega)))

include hF hψ henv in
theorem spread (u v : Fin N.size) (hlink : linkOKB U u.val v.val = true)
    (hfresh : (u, v) ∉ FatTree.bothWays N F) (hu : EA ψ env u) : EA ψ env v := by
  obtain ⟨Tu, hTu⟩ := hu
  obtain ⟨Tr, hTr⟩ := res_ev F ψ hψ env henv v
  obtain ⟨t1, ht1⟩ := hψ.2 v v (not_self F hF v) Tr
  obtain ⟨t2, ht2⟩ := hψ.2 u v hfresh Tu
  refine N.system.eventually_of_active ψ env N.init v (hψ.1 v) _ (max t1 t2) ?_
  intro t ht ha
  show HasP FatTree.dst N.routers[v] (R ψ env (t + 1) v)
  rw [runN_succ]
  simp only [ha, ↓reduceIte]
  exact has_update v _ _ (henv _ _) (fun k => inv_run ψ env henv _ k) u hlink
    (hTr _ (ht1 _ (by omega))) (hTu _ (ht2 _ (by omega)))

/-- The failed links, as pairs of indices. -/
def Fn : List (Nat × Nat) := F.map fun f => (f.1.val, f.2.val)

theorem fresh_of_untouched {P : List Nat} (hP : ∀ f ∈ Fn F, touchB P f = false)
    {u v : Fin N.size} (huv : (u.val, v.val) ∈ pathLinks P) : (u, v) ∉ FatTree.bothWays N F := by
  intro h
  unfold FatTree.bothWays at h
  obtain ⟨⟨a, b⟩, hab, hm⟩ := List.mem_flatMap.mp h
  have hf := hP (a.val, b.val) (List.mem_map.mpr ⟨(a, b), hab, rfl⟩)
  simp only [touchB, List.any_eq_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Prod.forall] at hf
  have := hf u.val v.val huv
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1 h2; exact this (Or.inl ⟨rfl, rfl⟩)
  · subst h1 h2; exact this (Or.inr ⟨rfl, rfl⟩)

include hF hψ henv in
theorem chain (rest : List Nat) : ∀ (u : Fin N.size), EA ψ env u →
    (pathLinks (u.val :: rest)).all (fun (a, b) => linkOKB U a b) = true →
    (∀ w ∈ rest, w < N.size) →
    (∀ f ∈ Fn F, touchB (u.val :: rest) f = false) →
    ∀ w (hw : w < N.size), (u.val :: rest).getLast? = some w → EA ψ env ⟨w, hw⟩ := by
  induction rest with
  | nil =>
    intro u hu _ _ _ w hw hl
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    exact hu
  | cons v rest ih =>
    intro u hu hlinks hlt huntouched w hw hl
    have hv : v < N.size := hlt v (List.mem_cons_self ..)
    simp only [pathLinks, List.all_cons, Bool.and_eq_true] at hlinks
    have hev : EA ψ env ⟨v, hv⟩ := by
      refine spread F hF ψ hψ env henv u ⟨v, hv⟩ hlinks.1 ?_ hu
      refine fresh_of_untouched F huntouched (u := u) (v := ⟨v, hv⟩) ?_
      simp [pathLinks]
    refine ih ⟨v, hv⟩ hev hlinks.2 (fun w hw => hlt w (List.mem_cons_of_mem _ hw)) ?_ w hw ?_
    · intro f hf
      have := huntouched f hf
      simp only [touchB, pathLinks, List.any_cons, Bool.or_eq_false_iff] at this ⊢
      exact this.2
    · simpa [List.getLast?_cons_cons] using hl

include hF hψ henv in
theorem ea_edge (hk : F.length ≤ 9) (i : Fin N.size) (hi : FatTree.IsEdge N i) : EA ψ env i := by
  by_cases h0 : i.val = e00
  · have : i = E0 := Fin.ext h0
    subst this
    exact ea_e00 F hF ψ hψ env henv
  have h := checks.2.2.2.2.2.2.2.2
  unfold cPaths at h
  have h := List.all_eq_true.mp h i (List.mem_finRange i)
  have hiE : isEdgeB i = true := by
    unfold isEdgeB; rw [show FatTree.tier (FatTree.hostOf N i) = some 0 from hi]; rfl
  simp only [hiE, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq, h0, false_or,
    Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, hall⟩, hdisj⟩ := h
  -- Some path is untouched by the failed links.
  have hex : ∃ P ∈ pathsOf i.val, ∀ f ∈ Fn F, touchB P f = false := by
    apply Classical.byContradiction
    intro hno
    have hhit : ∀ P ∈ pathsOf i.val, ∃ f ∈ Fn F, touchB P f = true := by
      intro P hP
      apply Classical.byContradiction
      intro h'
      apply hno
      refine ⟨P, hP, fun f hf => ?_⟩
      cases hc : touchB P f
      · rfl
      · exact absurd ⟨f, hf, hc⟩ h'
    have := pigeon _ hdisj (Fn F) hhit
    simp only [Fn, List.length_map] at this
    omega
  obtain ⟨P, hP, hunt⟩ := hex
  have hok := List.all_eq_true.mp hall P hP
  unfold pathOKB at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hhead, hlast⟩, hlt⟩, hlinks⟩ := hok
  obtain ⟨rest, rfl⟩ : ∃ rest, P = e00 :: rest := by
    cases P with
    | nil => simp at hhead
    | cons a rest => simp only [List.head?_cons, Option.some.injEq] at hhead; exact ⟨rest, hhead ▸ rfl⟩
  exact chain F hF ψ hψ env henv rest E0 (ea_e00 F hF ψ hψ env henv)
    (List.all_eq_true.mpr hlinks) (fun w hw => hlt w (List.mem_cons_of_mem _ hw)) hunt i.val i.isLt
    hlast

end Runs

end FatTree.Open.K20.Trial
