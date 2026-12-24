import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Block
import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph of VF (12 pods, policy `open`)

* Invariant of router `v`: its routes for the destination are among `U v` (`KeepsBlock`), and
  all its routes are usable for forwarding (`AllFwd`).
* `Q v conn`: the next hops of `NH v` resolve in its main RIB, and its base routes for the
  destination are in its main RIB.
* `Q v sel`: it has a best BGP path for the destination that it sends on (active in its main
  RIB, or originated by itself).
* CB-roots: every router reaches `conn` in any update; `edge0_0` reaches `sel` once it is in
  `conn`. CB-edges: over each link that passes the destination on (`edgesL`), the receiver in
  `conn` reaches `sel` once the sender is in `sel`.
-/

namespace FatTree.Open.K12.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph LeanBatfish.Reasoning

attribute [local irreducible] FatTree.Open.K12.network

abbrev n := network.size

/-! ## Facts about each router -/

theorem router_ok (i : Fin n) :
    (rt network i).index = i.val ∧ network.blockRouterCheck blk U menu (rt network i) = true ∧
    fwdRouterB (rt network i) = true ∧ cfgOkB (rt network i) = true ∧
    (∀ e ∈ (rt network i).externalPeers, importRejectsB (rt network i).config e.2 FatTree.dst = true) ∧
    (∀ l ∈ (rt network i).bgpLinks, l.sender ≠ i.val) ∧
    uOkB i = true ∧ baseOkB i = true ∧ origOkB i = true := by
  have h := routers_check i
  simp only [routerOkB, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', bne_iff_ne, ne_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun l hl => (h6 l hl).1, h7, h8, h9⟩

theorem cfg_ok {r : Router} (h : cfgOkB r = true) :
    (∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧ p.aggregates = #[]) ∧
    r.config.exportBgpFromBgpRib = true ∧ r.announcements = #[] ∧ r.conditionalStatics = #[] ∧
    r.vrf.generatedRoutes = #[] ∧ r.ospf = none ∧ r.isis = none ∧ r.addPathSessions = #[] := by
  simp only [cfgOkB, Bool.and_eq_true, Array.isEmpty_iff, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hb, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨?_, h1, h2, h3, h4, h5, h6, h7⟩
  split at hb
  · rename_i p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff] at hb
    exact ⟨p, hp, hb.1, hb.2⟩
  · cases hb

theorem rt_get? (i : Fin n) : network.routers[i.val]? = some (rt network i) := by
  simp [rt]

theorem states_val (Y : Fin n → RouterState) (v : Fin n) : network.states Y v.val = Y v := by
  unfold Network.states; rw [dite_cond_eq_true (eq_true v.isLt)]

theorem K_eq (v : Fin n) : K v.val = (rt network v).base.filter (blk ·.network) := by
  simp only [K, rt_get?, Option.map_some, Option.getD_some]

theorem blk_iff {p : Prefix} : blk p = true ↔ p = FatTree.dst := by
  simp [blk]

/-! ## The invariant -/

def Inv (v : Fin n) (x : RouterState) : Prop := KeepsBlock blk (U v.val) x ∧ AllFwd x

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, Every, RouterState.routes]

theorem states_keeps {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (network.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).1
  · exact keepsBlock_empty

theorem states_fwd {Y : Fin n → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).2
  · exact allFwd_empty

theorem open_nh {i : Fin n} {x : Input} (hx : FatTree.Open network i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

theorem open_fwd {i : Fin n} {x : Input} (hx : FatTree.Open network i x) :
    ∀ a ∈ x, Fwd a.2 := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

theorem update_step (i : Fin n) (Y : Fin n → RouterState) {x : Input}
    (hx : FatTree.Open network i x) :
    ∃ st, (rt network i).step network.routers (network.states Y) x = .ok st ∧
      network.system.update i Y x = st :=
  update_ok network step_check i Y x (open_nh hx)

theorem step_inv {i : Fin n} {Y : Fin n → RouterState} {x : Input} {st : RouterState}
    (hx : FatTree.Open network i x) (hY : ∀ w, Inv w (Y w))
    (h : (rt network i).step network.routers (network.states Y) x = .ok st) : Inv i st := by
  obtain ⟨hidx, hblock, hfwd, _, hrej, _⟩ := router_ok i
  refine ⟨?_, step_fwd h hfwd (states_fwd hY) (open_fwd hx)⟩
  have := step_blockR (block := blk) (U := U) h hblock (by rw [hidx]; exact states_keeps hY _)
    (fun e he x y hxin => importRoute_rejects (hrej e he) (blk_iff.mp hxin))
    (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
  rwa [hidx] at this

theorem update_inv (i : Fin n) (Y : Fin n → RouterState) (x : Input)
    (hx : FatTree.Open network i x) (hY : ∀ w, Inv w (Y w)) :
    Inv i (network.system.update i Y x) := by
  obtain ⟨st, h, he⟩ := update_step i Y hx
  rw [he]
  exact step_inv hx hY h

/-! ## The main RIB -/

theorem main_eq {r : Router} (hc : cfgOkB r = true) {net : Array Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step net X input = .ok st) :
    st.main = mainRib (r.base ++ st.bgpBest.filter (!·.nonRouting)) := by
  obtain ⟨⟨p, hp, hmp, _⟩, _, _, hcs, hgen, hospf, hisis, _⟩ := cfg_ok hc
  obtain ⟨ospfRes, isisRes, stat, gens, ho, hi, _, hs, hg, _, _, hmain⟩ := step_parts h
  unfold Router.ospfStep at ho
  simp only [hospf, pure, Except.pure, Except.ok.injEq] at ho
  unfold Router.isisStep at hi
  simp only [hisis, pure, Except.pure, Except.ok.injEq] at hi
  unfold Router.activeStatics at hs
  simp only [hcs, List.toArray, Array.toList_empty, Router.collect, pure, Except.pure,
    Except.ok.injEq] at hs
  unfold Router.generated at hg
  simp only [hgen, Array.isEmpty_empty, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hg
  rw [hmain, hp, ← ho, ← hi, ← hs, ← hg]
  simp [exposed, hmp]

/-! ## The converged predicates -/

def Sel (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ isBgpProto r = true ∧
    ((Rib.ofRoutes x.main).isActive r = true ∨ (r.bgp.map (·.receivedFrom)) = some .self)

def Conn (v : Fin n) (x : RouterState) : Prop :=
  (∀ nh ∈ NH v.val, Bgp.resolvable (Rib.ofRoutes x.main) nh = true) ∧ ∀ c ∈ K v.val, c ∈ x.main

def Q (v : Fin n) : Idx → RouterState → Prop
  | .conn => Conn v
  | .sel => Sel

theorem u_ok {i : Fin n} {x : Route} (hx : x ∈ U i.val) (hb : blk x.network = true) :
    valleyB i x = true ∧ ((K i.val).isEmpty = true → x.nonRouting = false ∧ isBgpProto x = true) ∧
      ((K i.val).isEmpty = false → (x ∈ K i.val ∨ x.nonRouting = true) ∧
        (isBgpProto x = true → (x.bgp.map (·.receivedFrom)) = some .self)) := by
  have h := (router_ok i).2.2.2.2.2.2.1
  simp only [uOkB, Array.all_eq_true'] at h
  have h := h x hx
  rw [hb] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨hv, h⟩ := h
  refine ⟨hv, fun hk => ?_, fun hk => ?_⟩
  · rw [hk] at h; simpa using h
  · rw [hk] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      Array.contains_iff_mem, Bool.not_eq_true', beq_iff_eq] at h
    refine ⟨h.1, fun hp => ?_⟩
    rcases h.2 with h | h
    · rw [hp] at h; cases h
    · exact h

/-- What a router state that keeps the block holds for the destination is in `U`. -/
theorem keeps_best {i : Fin n} {x : RouterState} (h : KeepsBlock blk (U i.val) x) {r : Route}
    (hr : r ∈ x.bgpBest) (hn : r.network = FatTree.dst) : r ∈ U i.val :=
  (Every.ofKeeps h).2.2.1 r hr (blk_iff.mpr hn)

/-! ## The CB-root `conn` -/

theorem root_conn (v : Fin n) (Y : Fin n → RouterState) (x : Input)
    (hx : FatTree.Open network v x) (hY : ∀ w, Inv w (Y w)) :
    Conn v (network.system.update v Y x) := by
  obtain ⟨st, h, he⟩ := update_step v Y hx
  rw [he]
  have hinv := step_inv hx hY h
  obtain ⟨_, _, _, hcfg, _, _, _, hbase, _⟩ := router_ok v
  have hmain := main_eq hcfg h
  simp only [baseOkB, Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true', Bool.not_eq_true',
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hbase
  obtain ⟨hK, hNH⟩ := hbase
  refine ⟨fun nh hnh => ?_, fun c hc => ?_⟩
  · obtain ⟨cr, hcr, hnr, hnet⟩ := hNH nh hnh
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := (rt network v).base ++
      st.bgpBest.filter (!·.nonRouting)) ⟨cr, Array.mem_append_left _ hcr, rfl, hnr⟩
    have hf : y.nonForwarding = false := (AllFwd.tables hinv.2).1 y (hmain ▸ hy)
    rw [hmain]
    exact resolvable_mainRib hy hf cr.network.len.isLt (by rw [hyn, hnet]; rfl)
  · obtain ⟨hcnr, hcu⟩ := hK c hc
    have hc' : c ∈ (rt network v).base.filter (blk ·.network) := K_eq v ▸ hc
    have hcb : c ∈ (rt network v).base := (Array.mem_filter.mp hc').1
    have hcblk : blk c.network = true := (Array.mem_filter.mp hc').2
    rw [hmain]
    refine mem_mainRib_of_only (Array.mem_append_left _ hcb) hcnr fun y hy hyn hynr => ?_
    rcases Array.mem_append.mp hy with hy | hy
    · rcases hcu y hy with h | h
      · exact absurd hyn h
      · exact h
    · have hyb := (Array.mem_filter.mp hy).1
      have hyblk : blk y.network = true := hyn ▸ hcblk
      have hyU := keeps_best hinv.1 hyb (blk_iff.mp hyblk)
      have hKne : (K v.val).isEmpty = false := by
        cases h : (K v.val).isEmpty
        · rfl
        · simp only [Array.isEmpty_iff] at h; rw [h] at hc; simp at hc
      rcases ((u_ok hyU hyblk).2.2 hKne).1 with hyK | hyK
      · have hyK' : y ∈ (rt network v).base.filter (blk ·.network) := K_eq v ▸ hyK
        rcases hcu y (Array.mem_filter.mp hyK').1 with h | h
        · exact absurd hyn h
        · exact h
      · rw [hynr] at hyK; cases hyK

/-! ## The CB-root `sel` of `edge0_0` -/

theorem isBgpProto_of_cand {r : Router} {p : BgpProcess} (hp : r.bgp = some p)
    (hc : cfgOkB r = true) {X : Nat → RouterState} {old : RouterState} {oldMain : Rib}
    {input : Input} {cands : Array Route}
    (h : r.bgpCandidates network.routers p X old oldMain input = .ok cands) {b : Route}
    (hb : b ∈ cands) : isBgpProto b = true := by
  obtain ⟨⟨p', hp', _, hagg⟩, _, hann, _⟩ := cfg_ok hc
  rw [hp] at hp'; cases hp'
  have hbgp : b.protocol = .bgp ∨ b.protocol = .ibgp := by
    rcases bgpCandidates_from h hb with ⟨_, _, _, _, hred⟩ | ⟨a, ha, _⟩ |
      ⟨_, _, _, _, _, _, _, _, himp⟩ | ⟨_, _, _, _, himp⟩ | ⟨ys, hys, hb⟩
    · exact Or.inl (redistribute_protocol hred)
    · simp [hann] at ha
    · exact importRoute_protocol himp
    · exact importRoute_protocol himp
    · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys b hb
      simp [hagg] at ha
  simp only [isBgpProto, Bool.or_eq_true, beq_iff_eq]
  exact hbgp

theorem root_sel (v : Fin n) (hv : v.val = e00) (Y : Fin n → RouterState) (x : Input)
    (hx : FatTree.Open network v x) (hY : ∀ w, Inv w (Y w)) (hown : Conn v (Y v)) :
    Sel (network.system.update v Y x) := by
  obtain ⟨st, h, he⟩ := update_step v Y hx
  rw [he]
  have hinv := step_inv hx hY h
  obtain ⟨hidx, _, _, hcfg, _, _, _, _, horig⟩ := router_ok v
  obtain ⟨⟨p, hp, _, _⟩, _, _, _⟩ := cfg_ok hcfg
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hold : network.states Y (rt network v).index = Y v := by rw [hidx, states_val]
  rw [hold] at hcands
  have hKne : (K v.val).isEmpty = false := hv ▸ e00_K
  obtain ⟨c, hc⟩ : ∃ c, c ∈ K v.val := by
    cases hk : K v.val with
    | mk l => cases l with
      | nil => rw [hk] at hKne; simp at hKne
      | cons c _ => exact ⟨c, by simp⟩
  -- `c` is redistributed into BGP.
  simp only [origOkB, Array.all_eq_true'] at horig
  have horig := horig c hc
  rw [hp] at horig
  obtain ⟨⟨name, mech⟩, hnm, hpol⟩ := List.any_eq_true.mp horig
  simp only [] at hpol
  split at hpol
  · rename_i pol hfind
    split at hpol
    · rename_i y hred
      -- `y` is a candidate, up to its source.
      have hc2 := hcands
      unfold Router.bgpCandidates at hc2
      obtain ⟨originated, horg, hc2⟩ := bind_ok hc2
      obtain ⟨_, _, hc2⟩ := bind_ok hc2
      obtain ⟨_, _, hc2⟩ := bind_ok hc2
      obtain ⟨_, _, hc2⟩ := bind_ok hc2
      obtain ⟨_, _, hc2⟩ := bind_ok hc2
      simp only [pure, Except.pure, Except.ok.injEq] at hc2
      have hmem : (name, mech) ∈ (if (rt network v).config.exportBgpFromBgpRib = true then
          [(p.redistributionPolicy, OriginMechanism.redistribute),
            (p.independentNetworkPolicy, OriginMechanism.network)]
          else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
      obtain ⟨zs, hzs⟩ := collect_each horg hmem
      simp only [hfind] at hzs
      have hy : y ∈ originated := by
        refine collect_mem horg hmem (by simp only [hfind]; exact hzs) ?_
        refine collect_mem hzs (x := c) (zs := #[y]) (Array.mem_toList_iff.mpr (hown.2 c hc)) ?_
          (by simp)
        simp [hred, bind, Except.bind, pure, Except.pure]
      obtain ⟨y1, hy1, hy1n⟩ := localBest_network p hy
      obtain ⟨y2, hy2, hy2k⟩ := evictSameSource_source
        (Array.mem_append_left _ (Array.mem_append_left _ hy1) :
          y1 ∈ localBest p originated ++ _ ++ _)
      rw [hc2] at hy2
      have hy2n : y2.network = y.network := by
        have := congrArg Prod.fst hy2k
        simp only [sourceKey] at this
        rw [this, hy1n]
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hy2
      have hbest : b ∈ st.bgpBest := by
        have := congrArg Prod.snd hsel; simp only at this; rw [this]; exact hb
      have hbn : b.network = FatTree.dst := by rw [hbn, hy2n]; exact blk_iff.mp hpol
      have hproto := isBgpProto_of_cand hp hcfg hcands (mem_selectBgp (Or.inr hb))
      have hbU := keeps_best hinv.1 hbest hbn
      exact ⟨b, hbest, hbn, hproto,
        Or.inr (((u_ok hbU (blk_iff.mpr hbn)).2.2 hKne).2 hproto)⟩
    · cases hpol
  · cases hpol

/-! ## The CB-edges -/

theorem edge_sel (u v : Fin n) (hok : edgeOkB u.val v.val = true) (hK : (K v.val).isEmpty = true)
    (Y : Fin n → RouterState) (x : Input) (hx : FatTree.Open network v x)
    (hY : ∀ w, Inv w (Y w)) (hsrc : Sel (Y u)) (hown : Conn v (Y v)) :
    Sel (network.system.update v Y x) := by
  obtain ⟨st, h, he⟩ := update_step v Y hx
  rw [he]
  have hinv := step_inv hx hY h
  obtain ⟨hidx, _, _, hcfg, _, _, _, _, _⟩ := router_ok v
  obtain ⟨⟨p, hp, _, _⟩, _, _, _⟩ := cfg_ok hcfg
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hold : network.states Y (rt network v).index = Y v := by rw [hidx, states_val]
  rw [hold] at hcands
  -- The link from `u`.
  simp only [edgeOkB, Bool.and_eq_true, rt_get?] at hok
  obtain ⟨_, hany⟩ := hok
  obtain ⟨l, hl, hlk⟩ := Array.any_eq_true'.mp hany
  simp only [Bool.and_eq_true, beq_iff_eq] at hlk
  obtain ⟨hsender, hlink⟩ := hlk
  simp only [linkOk, Bool.and_eq_true, Bool.not_eq_true'] at hlink
  obtain ⟨hadd, hall⟩ := hlink
  have hku : network.routers[l.sender]? = some (rt network u) := by rw [hsender]; exact rt_get? u
  rw [hku] at hall
  simp only [Array.all_eq_true'] at hall
  -- The route `u` sends.
  obtain ⟨r, hr, hrn, hrp, hkeep⟩ := hsrc
  have hrU := keeps_best (hY u).1 hr hrn
  have hr' := hall r (by rw [hsender]; exact hrU)
  rw [blk_iff.mpr hrn, hrp] at hr'
  simp only [Bool.and_self, Bool.not_true, Bool.false_or] at hr'
  split at hr'
  · rename_i e' he'
    split at hr'
    · rename_i z hz
      simp only [Bool.and_eq_true] at hr'
      obtain ⟨hzb, hnh⟩ := hr'
      obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hku
      have hstu : network.states Y l.sender = Y u := by rw [hsender, states_val]
      rw [hstu] at hxs
      obtain ⟨⟨pu, hpu, _, _⟩, hexpu, _⟩ := cfg_ok (router_ok u).2.2.2.1
      have he'mem := exports_mem' hxs hpu hadd hr
        (by rcases hkeep with h | h
            · exact Or.inl h
            · exact Or.inr ⟨hexpu, h⟩) he'
      have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
        unfold nhOk at hnh
        unfold resolvedIn
        split
        · rename_i nh hnhz
          rw [hnhz] at hnh
          simp only [Array.contains_iff_mem] at hnh
          simp [hown.1 nh hnh]
        · rfl
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl (rt network u) hku xs (hstu ▸ hxs) e' he'mem
        z hz hres
      have hyn : y.network = FatTree.dst := by
        have := congrArg Prod.fst hyk
        simp only [sourceKey] at this
        rw [this]; exact blk_iff.mp hzb
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hy
      have hbest : b ∈ st.bgpBest := by
        have := congrArg Prod.snd hsel; simp only at this; rw [this]; exact hb
      have hbn : b.network = FatTree.dst := hbn.trans hyn
      have hbU := keeps_best hinv.1 hbest hbn
      have hbnr := ((u_ok hbU (blk_iff.mpr hbn)).2.1 hK).1
      have hmain := main_eq hcfg h
      obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty (rs := (rt network v).base ++
        st.bgpBest.filter (!·.nonRouting))
        ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hbest, by simp [hbnr]⟩), hbn, hbnr⟩
      have hy'b : y' ∈ st.bgpBest := by
        rcases Array.mem_append.mp (mem_mainRib hy') with hyb | hyb
        · have : y' ∈ K v.val := by
            rw [K_eq]; exact Array.mem_filter.mpr ⟨hyb, blk_iff.mpr hy'n⟩
          simp only [Array.isEmpty_iff] at hK
          rw [hK] at this; simp at this
        · exact (Array.mem_filter.mp hyb).1
      have hy'U := keeps_best hinv.1 hy'b hy'n
      refine ⟨y', hy'b, hy'n, ((u_ok hy'U (blk_iff.mpr hy'n)).2.1 hK).2, Or.inl ?_⟩
      rw [hmain]
      exact isActive_mainRib hy'
    · cases hr'
  · cases hr'

/-! ## The CB-graph -/

theorem mem_edgesL {e : Edge n Idx} (he : e ∈ edgesL) :
    e.prem = .sel ∧ e.own = [.conn] ∧ e.concl = .sel := by
  simp only [edgesL, List.mem_flatMap, List.mem_filterMap] at he
  obtain ⟨_, _, _, _, he⟩ := he
  split at he
  · cases he; exact ⟨rfl, rfl, rfl⟩
  · cases he

theorem mem_rootsL {r : Root n Idx} (hr : r ∈ rootsL) :
    (r.own = [] ∧ r.concl = .conn) ∨ (r.router.val = e00 ∧ r.own = [.conn] ∧ r.concl = .sel) := by
  simp only [rootsL, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq] at hr
  rcases hr with ⟨_, _, rfl⟩ | ⟨v, ⟨_, hv⟩, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨hv, rfl, rfl⟩

def G : SystemCBGraph network.system (FatTree.Open network) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := rootsL
  edges := edgesL
  edge_ne e he := by
    have h := edges_check e he
    simp only [edgeOkB, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact fun heq => h.1.1 (congrArg Fin.val heq)
  inv_empty _ := ⟨keepsBlock_empty, allFwd_empty⟩
  inv_update v Y x hx hY := update_inv v Y x hx hY
  root_update r hr Y x hx hY hown := by
    rcases mem_rootsL hr with ⟨_, hc⟩ | ⟨hv, ho, hc⟩
    · rw [hc]; exact root_conn r.router Y x hx hY
    · rw [hc]; exact root_sel r.router hv Y x hx hY (hown .conn (by simp [ho]))
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨hp, ho, hc⟩ := mem_edgesL he
    have h := edges_check e he
    simp only [Bool.and_eq_true] at h
    rw [hp] at hsrc
    rw [hc]
    exact edge_sel e.src e.dst h.1 h.2 Y x hx hY hsrc (hown .conn (by simp [ho]))

end FatTree.Open.K12.VF
