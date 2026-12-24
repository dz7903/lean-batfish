import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Lemmas

/-!
# The proof, for any network that passes the checks
-/

namespace FatTree.Open.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning

theorem blk_iff {p : Prefix} : blk p = true ↔ p = FatTree.dst := by simp [blk]

section
variable {N : Network}

/-- What every router's state satisfies at any time. -/
def Inv (i : Nat) (y : RouterState) : Prop := KeepsBlock blk (U i) y ∧ AllFwd y

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, RouterState.routes, Every]

theorem states_inv {Y : Fin N.size → RouterState} (hY : ∀ k : Fin N.size, Inv k.val (Y k))
    (k : Nat) : Inv k (N.states Y k) := by
  unfold Network.states
  split
  · exact hY ⟨k, _⟩
  · exact ⟨keepsBlock_empty, allFwd_empty⟩

theorem states_fin (Y : Fin N.size → RouterState) (k : Fin N.size) : N.states Y k.val = Y k := by
  simp [Network.states]

theorem open_nh {i : Fin N.size} {x : Input} (hx : FatTree.Open N i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

theorem open_fwd {i : Fin N.size} {x : Input} (hx : FatTree.Open N i x) :
    ∀ a ∈ x, Fwd a.2 := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

/-! ## The checks, unpacked -/

theorem basic_parts (h : checkBasic N = true) :
    N.stepCheck = true ∧ (∀ r ∈ N.routers, fwdRouterB r = true) ∧
    (∀ i : Fin N.size, N.routers[i].index = i.val) ∧
    (∀ r ∈ N.routers, ∀ e ∈ r.externalPeers, rejectsDst r.config e.2 = true) ∧
    (∀ r ∈ N.routers, r.bgp.isSome = true) := by
  simp only [checkBasic, Bool.and_eq_true, Array.all_eq_true', List.all_eq_true,
    List.mem_finRange, true_implies, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem update_step (hb : checkBasic N = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : FatTree.Open N i x) :
    ∃ st, N.routers[i].step N.routers (N.states Y) x = .ok st ∧ N.system.update i Y x = st :=
  update_ok N (basic_parts hb).1 i Y x (open_nh hx)

theorem importRoute_none_dst {c : Configuration} {s : Bgp.Session} {x : Route}
    (hr : rejectsDst c s = true) (hn : x.network = FatTree.dst) (hnh : x.nextHopIp?.isSome = true) :
    Bgp.importRoute c s x = .ok none := by
  unfold rejectsDst at hr
  split at hr
  · rename_i P hP
    split at hr
    · rename_i st rest hst
      exact importRoute_reject hP hst (by rw [hn]; exact hr) hnh
    · cases hr
  · cases hr

theorem importRoute_not_dst {c : Configuration} {s : Bgp.Session} {x y : Route}
    (hr : rejectsDst c s = true) (hn : x.network = FatTree.dst) :
    Bgp.importRoute c s x ≠ .ok (some y) := by
  intro h
  by_cases hnh : x.nextHopIp?.isSome = true
  · rw [importRoute_none_dst hr hn hnh] at h; cases h
  · unfold Bgp.importRoute at h
    cases hb : x.bgp with
    | none => simp [hb, pure, Except.pure] at h
    | some attrs =>
      simp only [hb] at h
      split at h
      · simp [pure, Except.pure] at h
      · cases hnh' : x.nextHopIp? with
        | none => simp [hnh', throw, throwThe, MonadExceptOf.throw, Except.bind, bind] at h
        | some _ => simp [hnh'] at hnh

/-! ## The invariant -/

theorem inv_update (hb : checkBasic N = true) (hc : checkBlock N = true) (i : Fin N.size)
    (Y : Fin N.size → RouterState) (x : Input) (hx : FatTree.Open N i x)
    (hY : ∀ k : Fin N.size, Inv k.val (Y k)) : Inv i.val (N.system.update i Y x) := by
  obtain ⟨hstep, hfwd, hidx, hrej, _⟩ := basic_parts hb
  obtain ⟨st, hst, heq⟩ := update_step hb i Y x hx
  rw [heq]
  have hmem : N.routers[i] ∈ N.routers := Array.getElem_mem _
  constructor
  · rw [step_filter _ _ _ _ (fun a => !blk a.2.network) ?_] at hst
    · have hcheck : N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[i] = true := by
        simp only [checkBlock, Array.all_eq_true'] at hc
        exact hc _ hmem
      have := step_block hst hcheck (by rw [hidx]; exact (states_inv hY _).1)
        (fun a ha hin => by
          have := (Array.mem_filter.mp ha).2
          simp [InBlock] at hin; simp [hin] at this)
        (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
        (fun l _ => (states_inv hY _).1)
      rwa [hidx] at this
    · intro a ha hq e he
      have hn : a.2.network = FatTree.dst := by
        simpa [blk] using hq
      exact importRoute_none_dst (hrej _ hmem e (Array.mem_of_find?_eq_some he)) hn
        (open_nh hx a ha)
  · exact step_fwd hst (hfwd _ hmem) (fun k => (states_inv hY k).2) (open_fwd hx)

theorem inv_run (hb : checkBasic N = true) (hc : checkBlock N = true) (ψ : Schedule N.size)
    (env : N.system.Env) (henv : ∀ t i, FatTree.Open N i (env t i)) :
    ∀ t (i : Fin N.size), Inv i.val (N.system.run ψ env N.init t i) :=
  N.system.run_invariant_adm (FatTree.Open N) (fun i y => Inv i.val y) N.init
    (fun _ => ⟨keepsBlock_empty, allFwd_empty⟩)
    (fun i Y x hx hY => inv_update hb hc i Y x hx hY) ψ env henv

/-! ## Liveness: one update -/

/-- Router `i` selects a route for the destination (originated, at the root). -/
def Sel (i : Nat) (y : RouterState) : Prop :=
  ∃ b ∈ y.bgpBest, b.network = FatTree.dst ∧ (i = root → b.nonRouting = true)

/-- The main RIB of `y` has a route for each prefix of a base route of router `i`. -/
def Res (N : Network) (i : Fin N.size) (y : RouterState) : Prop :=
  ∃ rs, y.main = mainRib rs ∧
    ∀ c ∈ N.routers[i].base, c.nonRouting = false → ∃ z ∈ mainRib rs, z.network = c.network

theorem res_update (hb : checkBasic N = true) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (x : Input) (hx : FatTree.Open N i x) : Res N i (N.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step hb i Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun c hc hnr => mainRib_nonempty ⟨c, ?_, rfl, hnr⟩⟩
  repeat (first | exact hc | apply Array.mem_append_left)

theorem resolved_of_res {i : Fin N.size} {y : RouterState} (hres : Res N i y) (hf : AllFwd y)
    {z : Route} (hz : nhOk N.routers[i] z = true) : resolvedIn (Rib.ofRoutes y.main) z = true := by
  unfold nhOk at hz
  split at hz
  · rename_i nh hnh
    obtain ⟨c, hc, hcp⟩ := Array.any_eq_true'.mp hz
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcp
    obtain ⟨⟨hnr, hnf⟩, hnet⟩ := hcp
    obtain ⟨rs, hm, hall⟩ := hres
    obtain ⟨w, hw, hwn⟩ := hall c hc hnr
    have hwf : w.nonForwarding = false := by
      apply hf w
      simp [RouterState.routes, hm, hw]
    have h2 : w.network = Prefix.make nh ⟨c.network.len.val, c.network.len.isLt⟩ := by
      rw [Fin.eta, hwn]; exact hnet
    unfold resolvedIn
    rw [hnh]
    simp only []
    rw [hm, resolvable_mainRib hw hwf _ h2]
    simp
  · cases hz

theorem sel_child (hb : checkBasic N = true) (i : Fin N.size) (hi : i.val ≠ root)
    {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) (hls : l.sender < N.size)
    (hlive : linkLive N N.routers[i] l = true) (Y : Fin N.size → RouterState) (x : Input)
    (hx : FatTree.Open N i x) (hY : ∀ k : Fin N.size, Inv k.val (Y k)) (hres : Res N i (Y i))
    (hsel : Sel l.sender (Y ⟨l.sender, hls⟩)) : Sel i.val (N.system.update i Y x) := by
  obtain ⟨_, _, hidx, _, hbgp⟩ := basic_parts hb
  obtain ⟨st, hst, heq⟩ := update_step hb i Y x hx
  rw [heq]
  have hmem : N.routers[i] ∈ N.routers := Array.getElem_mem _
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hbgp _ hmem)
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel'⟩ := Router.bgpStep_cands hp hbgpStep
  rw [hidx, states_fin] at hcands hsel'
  unfold linkLive at hlive
  split at hlive
  · cases hlive
  rename_i k hk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true'] at hlive
  obtain ⟨⟨⟨hkb, hadd⟩, hadv⟩, hall⟩ := hlive
  obtain ⟨kp, hkp⟩ := Option.isSome_iff_exists.mp hkb
  obtain ⟨b, hbmem, hbn, hbroot⟩ := hsel
  have hin : blk b.network = true := blk_iff.mpr hbn
  have hbU : b ∈ U l.sender := (Every.ofKeeps (hY ⟨l.sender, hls⟩).1).2.2.1 b hbmem hin
  have hb' := hall b hbU
  simp only [hin, Bool.not_true, Bool.false_or] at hb'
  have hnotroot : (l.sender == root && !b.nonRouting) = false := by
    by_cases hr : l.sender = root
    · simp [hr, hbroot hr]
    · simp [hr]
  rw [hnotroot, Bool.false_or] at hb'
  split at hb'
  · rename_i e he
    split at hb'
    · rename_i z hz
      have hfs : N.states Y l.sender = Y ⟨l.sender, hls⟩ := states_fin Y ⟨l.sender, hls⟩
      obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
      rw [hfs] at hxs
      have hex : e ∈ xs := exports_mem' hxs hkp hadd hadv hbmem he
      have hcm := (bgpCandidates_mem hcands).2 l hl k hk xs (by rw [hfs]; exact hxs) e hex z hz
        (resolved_of_res hres (hY i).2 hb')
      obtain ⟨y, hy, hkey⟩ := hcm
      have hyn : y.network = FatTree.dst := by
        have h1 : y.network = z.network := congrArg Prod.fst hkey
        rw [h1, (importRoute_network hz).1, (exportRoute_network he).1, hbn]
      obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy
      have : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).2 := by
        rw [← hsel']
      refine ⟨b', this ▸ hb', hb'n.trans hyn, fun h => absurd h hi⟩
    · cases hb'
  · cases hb'

theorem nonRouting_of_mainRib {rs : Array Route} {w : Route} (h : w ∈ mainRib rs) :
    w.nonRouting = false := by
  unfold mainRib at h
  have := (Array.mem_filter.mp (mem_bestBy h)).2
  simpa using this

theorem sel_root (hb : checkBasic N = true) (hroot : checkRoot N = true) (i : Fin N.size)
    (hi : i.val = root) (Y : Fin N.size → RouterState) (x : Input) (hx : FatTree.Open N i x)
    (hY : ∀ k : Fin N.size, Inv k.val (Y k)) (hres : Res N i (Y i)) :
    Sel i.val (N.system.update i Y x) := by
  obtain ⟨_, _, hidx, _, _⟩ := basic_parts hb
  obtain ⟨st, hst, heq⟩ := update_step hb i Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  have hr : N.routers[root]? = some N.routers[i] := by
    rw [← hi]; simp
  unfold checkRoot at hroot
  rw [hr] at hroot
  simp only [] at hroot
  split at hroot
  · cases hroot
  rename_i p hp
  simp only [Bool.and_eq_true] at hroot
  obtain ⟨⟨⟨⟨⟨hann, hagg⟩, hext⟩, hcex⟩, hlinks⟩, hany⟩ := hroot
  simp only [Array.isEmpty_iff] at hann hagg hext
  obtain ⟨c, hc, hcb⟩ := Array.any_eq_true'.mp hcex
  rw [Array.all_eq_true'] at hlinks
  obtain ⟨⟨name, mech⟩, hnm, hpol⟩ := List.any_eq_true.mp hany
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcb
  obtain ⟨cands, hcands, hsel'⟩ := Router.bgpStep_cands hp hbgpStep
  rw [hidx, states_fin] at hcands hsel'
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).2 := by
    rw [← hsel']
  -- every candidate for the destination is originated, so non-routing
  have hnr : ∀ y ∈ cands, y.network = FatTree.dst → y.nonRouting = true := by
    intro y hy hyn
    rcases bgpCandidates_from hcands hy with ⟨pol, mech, w, _, hred⟩ | ⟨a, ha, _⟩ |
        ⟨l, hl, k, _, xs, _, e, _, himp⟩ | ⟨a, _, e, he, _⟩ | ⟨ys, hys, hy'⟩
    · exact redistribute_nonRouting hred
    · rw [hann] at ha; simp at ha
    · have hen : e.network = FatTree.dst := by rw [← (importRoute_network himp).1, hyn]
      exact absurd himp (importRoute_not_dst (hlinks l hl) hen)
    · rw [hext] at he; simp at he
    · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hy'
      rw [hagg] at ha; simp at ha
  -- the root originates a candidate for the destination
  obtain ⟨rs, hm, hall⟩ := hres
  obtain ⟨w, hw, hwn⟩ := hall c hc hcb.2
  have hwd : w.network = FatTree.dst := by rw [hwn]; exact blk_iff.mp hcb.1
  have hwU : w ∈ U root := by
    have := (Every.ofKeeps (hY i).1).1 w (by rw [hm]; exact hw) (blk_iff.mpr hwd)
    rwa [hi] at this
  obtain ⟨pol, hpolf0⟩ : ∃ pol, name.bind (N.routers[i.val]'i.isLt).config.routingPolicies.find? = some pol := by
    cases h : name.bind (N.routers[i.val]'i.isLt).config.routingPolicies.find? with
    | none => simp [h] at hpol
    | some pol => exact ⟨pol, rfl⟩
  have hpolf : name.bind N.routers[i].config.routingPolicies.find? = some pol := hpolf0
  simp only [hpolf0, hpolf] at hpol
  have hw' := Array.all_eq_true'.mp hpol w hwU
  simp only [blk_iff.mpr hwd, nonRouting_of_mainRib hw, Bool.not_true, Bool.false_or] at hw'
  split at hw'
  · rename_i o hred
    have hcands' := hcands
    unfold Router.bgpCandidates at hcands'
    obtain ⟨originated, horig, h⟩ := bind_ok hcands'
    obtain ⟨announced, _, h⟩ := bind_ok h
    obtain ⟨received, _, h⟩ := bind_ok h
    obtain ⟨external, _, h⟩ := bind_ok h
    obtain ⟨aggs, _, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    have hnm' : (name, mech) ∈ (if N.routers[i].config.exportBgpFromBgpRib = true then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
      simpa [bgpOrigination] using hnm
    obtain ⟨zs, hzs⟩ := collect_each horig hnm'
    have hzs' := hzs
    simp only [hpolf] at hzs'
    have hoz : o ∈ zs := collect_mem hzs' (x := w) (Array.mem_toList_iff.mpr (by rw [hm]; exact hw))
      (zs := #[o]) (by rw [show Bgp.redistribute N.routers[i].config p pol mech w = .ok (some o) from hred]; rfl) (by simp)
    have ho : o ∈ originated := collect_mem horig hnm' hzs hoz
    have hon : o.network = FatTree.dst := by rw [redistribute_network hred, hwd]
    obtain ⟨o', ho', ho'n⟩ := localBest_net (p := p) ho
    obtain ⟨y, hy, hkey⟩ : ∃ y ∈ cands, sourceKey y = sourceKey o' := by
      rw [← h]; exact evictSameSource_source (Array.mem_append_left _ (Array.mem_append_left _ ho'))
    have hyn : y.network = FatTree.dst := by
      have h1 : y.network = o'.network := congrArg Prod.fst hkey
      rw [h1, ho'n, hon]
    obtain ⟨b, hb', hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy
    refine ⟨b, hbest ▸ hb', hbn.trans hyn, fun _ => hnr b (mem_selectBgp (Or.inr hb')) (hbn.trans hyn)⟩
  · cases hw'

/-! ## Liveness over time -/

section run
variable (ψ : Schedule N.size) (env : N.system.Env)

theorem run_succ (X : N.system.States) (t : Nat) (i : Fin N.size) :
    N.system.run ψ env X (t + 1) i =
      if ψ.active (t + 1) i then
        N.system.update i (fun k => N.system.run ψ env X (ψ.dataTime (t + 1) i k) k) (env (t + 1) i)
      else N.system.run ψ env X t i := by
  rw [System.run]

theorem ev_from (X : N.system.States) (P : RouterState → Prop) (i : Fin N.size) (t0 : Nat) (h0 : 1 ≤ t0)
    (hact : ψ.active t0 i = true)
    (hstep : ∀ t, t0 ≤ t + 1 → ψ.active (t + 1) i = true →
      P (N.system.update i (fun k => N.system.run ψ env X (ψ.dataTime (t + 1) i k) k)
        (env (t + 1) i))) :
    ∀ t, t0 ≤ t → P (N.system.run ψ env X t i) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro ht
    rw [run_succ]
    split
    · rename_i ha; exact hstep t ht ha
    · rename_i ha
      have : t0 ≤ t := by
        rcases Nat.lt_or_ge t t0 with h | h
        · have : t0 = t + 1 := by omega
          subst this; simp_all
        · exact h
      exact ih this

end run

theorem live_all (hb : checkBasic N = true) (hc : checkBlock N = true)
    (hroot : checkRoot N = true) (hlive : checkLive N = true)
    (ψ : Schedule N.size) (hfair : ψ.Fair) (env : N.system.Env)
    (henv : ∀ t i, FatTree.Open N i (env t i)) :
    ∀ n (i : Fin N.size), depthOf N i.val = n →
      ∃ T, ∀ t, T ≤ t → Sel i.val (N.system.run ψ env N.init t i) := by
  have hinv := inv_run hb hc ψ env henv
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro i hdi
  obtain ⟨a, ha0, hacta⟩ := hfair.1 i 0
  have hres : ∀ t, a ≤ t → Res N i (N.system.run ψ env N.init t i) :=
    ev_from ψ env N.init (Res N i) i a (by omega) hacta
      (fun t _ _ => res_update hb i _ _ (henv _ _))
  obtain ⟨t2, ht2⟩ := hfair.2 i i a
  by_cases hi : i.val = root
  · obtain ⟨t0, ht0, hact0⟩ := hfair.1 i t2
    refine ⟨t0, ev_from ψ env N.init (Sel i.val) i t0 (by omega) hact0 (fun t ht _ => ?_)⟩
    exact sel_root hb hroot i hi _ _ (henv _ _) (fun k => hinv _ k)
      (hres _ (ht2 _ (by omega)))
  · have hl := List.all_eq_true.mp hlive i (List.mem_finRange i)
    simp only [Bool.or_eq_true, beq_iff_eq, hi, false_or, Array.any_eq_true',
      Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨l, hl, ⟨hls, hdep⟩, hll⟩ := hl
    obtain ⟨Tj, hTj⟩ := ih (depthOf N l.sender) (by omega) ⟨l.sender, hls⟩ rfl
    obtain ⟨t1, ht1⟩ := hfair.2 i ⟨l.sender, hls⟩ Tj
    obtain ⟨t0, ht0, hact0⟩ := hfair.1 i (max t1 t2)
    refine ⟨t0, ev_from ψ env N.init (Sel i.val) i t0 (by omega) hact0 (fun t ht _ => ?_)⟩
    exact sel_child hb i hi hl hls hll _ _ (henv _ _) (fun k => hinv _ k)
      (hres _ (ht2 _ (by omega))) (hTj _ (ht1 _ (by omega)))

end

end FatTree.Open.K20.Trial
