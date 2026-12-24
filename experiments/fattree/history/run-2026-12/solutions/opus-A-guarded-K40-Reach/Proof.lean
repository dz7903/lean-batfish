import experiments.fattree.runs.trial.Compute
import experiments.fattree.runs.trial.Lemmas
import experiments.fattree.runs.trial.Eventually
import experiments.fattree.spec.Properties.Reach

/-!
# Every router reaches the destination, from the checks

For any network that passes `allChecks`, the requirement `Reach.Requirement` is eventually
stable when nothing comes from outside.
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory Reasoning Policy

section

variable {N : Network} {leaf : Nat → Bool} {C : Nat → Array Route} {rk : Nat → Nat} {root : Nat}

theorem blk_iff {n : Prefix} : blk n = true ↔ n = FatTree.dst := by
  simp [blk]

theorem getD_eq {i : Nat} (h : i < N.size) : N.routers.getD i default = N.routers[i] := by
  simp [Array.getD, h]

theorem states_fin (Y : Fin N.size → RouterState) (i : Fin N.size) : N.states Y i.val = Y i := by
  simp [Network.states, i.isLt]

theorem states_lt (Y : Fin N.size → RouterState) {k : Nat} (h : k < N.size) :
    N.states Y k = Y ⟨k, h⟩ := by
  simp [Network.states, h]

/-- The checks, taken apart. -/
structure Checks (N : Network) (leaf : Nat → Bool) (C : Nat → Array Route) (rk : Nat → Nat)
    (root : Nat) : Prop where
  step : N.stepCheck = true
  fwd : ∀ i : Fin N.size, fwdRouterB N.routers[i] = true
  idx : ∀ i : Fin N.size, N.routers[i].index = i.val
  shape : ∀ i : Fin N.size, shapeOK N N.routers[i] = true
  cand : ∀ i : Fin N.size, leaf i = false → candOK N leaf C i N.routers[i] = true
  keep : ∀ i : Fin N.size, leaf i = false → keepOK N.routers[i] (C i) = true
  rootLt : root < N.size
  rootLeaf : leaf root = false
  rootOk : rootOK (N.routers.getD root default) = true
  parent : ∀ i : Fin N.size, i.val ≠ root → parentOK N leaf C rk i N.routers[i] = true

theorem checks_of (h : allChecks N leaf C rk root = true) : Checks N leaf C rk root := by
  simp only [allChecks, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Array.all_eq_true', List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hf⟩, hi⟩, hsh⟩, hc⟩, hk⟩, hrl⟩, hrleaf⟩, hr⟩, hp⟩ := h
  refine ⟨hs, fun i => hf _ (Array.getElem_mem _), fun i => ?_, fun i => hsh _ (Array.getElem_mem _),
    fun i hl => ?_, fun i hl => ?_, hrl, hrleaf, hr, fun i hne => ?_⟩
  · have := hi i i.isLt; rwa [getD_eq i.isLt] at this
  · rcases hc i i.isLt with h | h
    · rw [hl] at h; cases h
    · rwa [getD_eq i.isLt] at h
  · rcases hk i i.isLt with h | h
    · rw [hl] at h; cases h
    · rwa [getD_eq i.isLt] at h
  · rcases hp i i.isLt with h | h
    · exact absurd h hne
    · rwa [getD_eq i.isLt] at h


structure Shape (N : Network) (r : Router) : Prop where
  ospf : r.ospf = none
  isis : r.isis = none
  stat : r.conditionalStatics = #[]
  gen : r.vrf.generatedRoutes = #[]
  exp : r.config.exportBgpFromBgpRib = true
  bgp : ∃ p, r.bgp = some p ∧ (Bgp.ribSettings p).multipath = false
  links : ∀ l ∈ r.bgpLinks, l.sender < N.size ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[]

theorem shape_of {r : Router} (h : shapeOK N r = true) : Shape N r := by
  simp only [shapeOK, Bool.and_eq_true, Option.isNone_iff_eq_none, Array.isEmpty_iff,
    Array.all_eq_true', decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨ho, hi⟩, hs⟩, hg⟩, he⟩, hb⟩, hl⟩ := h
  refine ⟨ho, hi, hs, hg, he, ?_, fun l hm => ?_⟩
  · split at hb
    · rename_i p hp; exact ⟨p, hp, by simpa using hb⟩
    · cases hb
  · obtain ⟨⟨a, b⟩, c⟩ := hl l hm
    exact ⟨a, b, c⟩

/-- The invariant of a router: its routes are usable for forwarding, and if it is not a leaf,
its main RIB holds for the destination only its base routes and routes of `C`, and its best
paths for the destination are routes of `C`. -/
def Inv (N : Network) (leaf : Nat → Bool) (C : Nat → Array Route) (i : Fin N.size)
    (x : RouterState) : Prop :=
  AllFwd x ∧ (leaf i = false → Every (Fits blk (baseIn N.routers[i] ++ C i)) x.main ∧
    Every (Fits blk (C i)) x.bgpBest)

theorem inv_empty (i : Fin N.size) : Inv N leaf C i {} := by
  refine ⟨?_, fun _ => ⟨?_, ?_⟩⟩ <;> simp [AllFwd, RouterState.routes, Every]

theorem fits_of_fitsC {Ci : Array Route} {y : Route} (h : fitsC Ci y = true) : Fits blk Ci y := by
  intro hy
  simp only [fitsC, Bool.or_eq_true, Bool.not_eq_true', Array.contains_iff_mem] at h
  rcases h with h | h
  · rw [hy] at h; cases h
  · exact h

/-- A silent export policy sends nothing for the destination. -/
theorem not_bound_of_silent {c : Configuration} {name : String} (h : silentB c name = true) :
    ¬ PolicyBound c name FatTree.dst := by
  intro hb
  unfold silentB at h
  split at h
  · rename_i P hP
    simp only [Bool.and_eq_true] at h
    obtain ⟨hsafe, h⟩ := h
    have := hb P hP hsafe
    split at h
    · rename_i rs hrs
      rw [hrs] at this
      obtain ⟨r, hr, hm⟩ := this
      simp only [Bool.not_eq_true', List.any_eq_false] at h
      exact absurd hm (by simpa using h r hr)
    · cases h
  · cases h

/-- **The candidates of a router that is not a leaf are among `C`.** -/
theorem cands_in_C (hc : Checks N leaf C rk root) (i : Fin N.size) (hl : leaf i = false)
    (Y : Fin N.size → RouterState) (hY : ∀ k, Inv N leaf C k (Y k)) {p : BgpProcess}
    (hp : N.routers[i].bgp = some p) {old : RouterState} {oldMain : Rib}
    (hold : Every (Fits blk (baseIn N.routers[i] ++ C i)) old.main) {cands : Array Route}
    (h : N.routers[i].bgpCandidates N.routers p (N.states Y) old oldMain #[] = .ok cands) :
    Every (Fits blk (C i)) cands := by
  have hcand := hc.cand i hl
  have hsh := shape_of (hc.shape i)
  simp only [candOK, Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true'] at hcand
  obtain ⟨⟨hann, hbgp⟩, hlk⟩ := hcand
  rw [hp] at hbgp
  simp only [Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true'] at hbgp
  obtain ⟨hagg, horigc⟩ := hbgp
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have horig' : Every (Fits blk (C i)) originated := by
    intro y hy hyin
    obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hy⟩ := mem_collect horig hy
    have hc := List.all_eq_true.mp horigc (name, mech) (by simpa [bgpOrigination] using hnm)
    simp only [] at hzs hc
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      rw [hpol] at hc
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      have hred := mem_ret_toArray hws hy
      have hxin : blk x.network = true := by rw [← redistribute_network hred]; exact hyin
      have hxU := hold x (Array.mem_toList_iff.mp hx) hxin
      have := Array.all_eq_true'.mp hc x hxU
      rw [hxin, hred] at this
      exact fits_of_fitsC (by simpa using this) hyin
  have hannd' : Every (Fits blk (C i)) announced := by
    intro y hy
    obtain ⟨a, ha, _⟩ := mem_collect hannd hy
    rw [hann] at ha; simp at ha
  have hrecv' : Every (Fits blk (C i)) received := by
    intro y hy hyin
    obtain ⟨l, hl', zs, hzs, hy⟩ := mem_collect hrecv hy
    have hl' := Array.mem_toList_iff.mp hl'
    obtain ⟨hlt, hadd, hgen⟩ := hsh.links l hl'
    split at hzs
    · rename_i k hk
      obtain ⟨xs, hxs, hzs⟩ := bind_ok hzs
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      have himp := mem_ret_toArray hws hy
      have hx := Array.mem_toList_iff.mp hx
      have hkmem : k = N.routers[l.sender] := by
        rw [Array.getElem?_eq_getElem hlt] at hk; exact (Option.some.inj hk).symm
      have hkexp : k.config.exportBgpFromBgpRib = true := by
        rw [hkmem]; exact (shape_of (hc.shape ⟨l.sender, hlt⟩)).exp
      obtain ⟨u, hu, hue⟩ := exports_from_best hxs hkexp hadd hgen hx
      have hxin : blk x.network = true := by rw [← (importRoute_network himp).1]; exact hyin
      have hun := exportRoute_network hue
      have huin : blk u.network = true := by rw [← hun.1]; exact hxin
      have hlc := hlk l hl'
      rw [hk] at hlc
      simp only [] at hlc
      split at hlc
      · rename_i hleaf
        exact absurd (by rw [← blk_iff.mp huin]; exact hun.2) (not_bound_of_silent hlc)
      · rename_i hleaf
        have hleaf' : leaf (⟨l.sender, hlt⟩ : Fin N.size) = false := by simpa using hleaf
        rw [states_lt Y hlt] at hu
        have huC := ((hY ⟨l.sender, hlt⟩).2 hleaf').2 u hu huin
        have := Array.all_eq_true'.mp hlc u huC
        rw [huin, hue] at this
        simp only [Bool.not_true, Bool.false_or] at this
        rw [himp] at this
        exact fits_of_fitsC this hyin
    · simp [throw, throwThe, MonadExceptOf.throw] at hzs
  have hextl' : Every (Fits blk (C i)) external := by
    intro y hy
    obtain ⟨a, ha, _⟩ := mem_collect hextl hy
    simp at ha
  have haggs' : Every (Fits blk (C i)) aggs := by
    intro y hy
    obtain ⟨a, ha, _⟩ := aggregateRoutes_network haggs y hy
    rw [hagg] at ha; simp at ha
  intro y hy
  have hy := mem_evictSameSource hy
  simp only [Array.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · exact horig' y (mem_localBest hy)
  · have hy := (Array.mem_filter.mp hy).1
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact hannd' y hy
    · exact hrecv' y hy
    · exact hextl' y hy
  · exact haggs' y hy


theorem allFwd_states (Y : Fin N.size → RouterState) (hY : ∀ k, Inv N leaf C k (Y k)) (k : Nat) :
    AllFwd (N.states Y k) := by
  unfold Network.states
  split
  · exact (hY _).1
  · simp [AllFwd, RouterState.routes, Every]

/-- The update of router `i`, taken apart. -/
theorem update_parts (hc : Checks N leaf C rk root) (i : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[i].step N.routers (N.states Y) #[] = .ok st ∧ N.system.update i Y #[] = st ∧
      ∃ p, N.routers[i].bgp = some p ∧
      st.main = mainRib (N.routers[i].base ++ st.bgpBest.filter (!·.nonRouting)) ∧
      ∃ cands, N.routers[i].bgpCandidates N.routers p (N.states Y) (Y i)
          (Rib.ofRoutes (Y i).main) #[] = .ok cands ∧
        st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).2 := by
  obtain ⟨st, hst, heq⟩ := update_ok N hc.step i Y #[] (by simp)
  have sh := shape_of (hc.shape i)
  obtain ⟨p, hp, hmp⟩ := sh.bgp
  obtain ⟨hmain, cands, hcands, hsel⟩ := step_shape hst sh.ospf sh.isis sh.stat sh.gen hp hmp
  rw [hc.idx i, states_fin] at hcands hsel
  exact ⟨st, hst, heq, p, hp, hmain, cands, hcands, congrArg Prod.snd hsel⟩

/-- **The invariant holds after every update.** -/
theorem inv_step (hc : Checks N leaf C rk root) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ k, Inv N leaf C k (Y k)) : Inv N leaf C i (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq, p, hp, hmain, cands, hcands, hsel⟩ := update_parts hc i Y
  rw [heq]
  refine ⟨step_fwd hst (hc.fwd i) (allFwd_states Y hY) (by simp), fun hl => ?_⟩
  have hC := cands_in_C hc i hl Y hY hp ((hY i).2 hl).1 hcands
  have hbest : Every (Fits blk (C i)) st.bgpBest := fun y hy =>
    hC y (mem_selectBgp (Or.inr (hsel ▸ hy)))
  refine ⟨?_, hbest⟩
  rw [hmain]
  apply Every.mainRib
  intro y hy hyin
  rcases Array.mem_append.mp hy with hy | hy
  · exact Array.mem_append_left _ (Array.mem_filter.mpr ⟨hy, hyin⟩)
  · exact Array.mem_append_right _ (hbest y (Array.mem_filter.mp hy).1 hyin)

/-- The main RIB was built from the router's base routes. -/
def Q0 (N : Network) (i : Fin N.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ b ∈ N.routers[i].base, b ∈ rs

theorem q0_step (hc : Checks N leaf C rk root) (i : Fin N.size) (Y : Fin N.size → RouterState) :
    Q0 N i (N.system.update i Y #[]) := by
  obtain ⟨st, _, heq, _, _, hmain, _⟩ := update_parts hc i Y
  rw [heq]
  exact ⟨_, hmain, fun b hb => Array.mem_append_left _ hb⟩

/-- The router selects a route for the destination, and if it is not a leaf, one that it sends
on. -/
def Q (N : Network) (leaf : Nat → Bool) (i : Fin N.size) (x : RouterState) : Prop :=
  ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ (leaf i = true ∨
    ((N.routers[i].config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) ||
      (Rib.ofRoutes x.main).isActive r) = true)

/-- A router with a candidate for the destination selects one, which it sends on. -/
theorem q_of_cand (hc : Checks N leaf C rk root) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hY : ∀ k, Inv N leaf C k (Y k))
    (hcand : ∀ p cands, N.routers[i].bgp = some p →
      N.routers[i].bgpCandidates N.routers p (N.states Y) (Y i) (Rib.ofRoutes (Y i).main) #[] =
        .ok cands → ∃ c ∈ cands, c.network = FatTree.dst) :
    Q N leaf i (N.system.update i Y #[]) := by
  obtain ⟨st, hst, heq, p, hp, hmain, cands, hcands, hsel⟩ := update_parts hc i Y
  rw [heq]
  obtain ⟨c, hcm, hcn⟩ := hcand p cands hp hcands
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hcm
  have hb' : b ∈ st.bgpBest := hsel ▸ hb
  have hbd : b.network = FatTree.dst := hbn.trans hcn
  refine ⟨b, hb', hbd, ?_⟩
  cases hl : leaf i
  · right
    have hC := cands_in_C hc i hl Y hY hp ((hY i).2 hl).1 hcands
    have hinC : ∀ v ∈ st.bgpBest, blk v.network = true → v ∈ C i := fun v hv hvin =>
      hC v (mem_selectBgp (Or.inr (hsel ▸ hv))) hvin
    have hbin : blk b.network = true := blk_iff.mpr hbd
    have hk0 := hc.keep i hl
    unfold keepOK at hk0
    have hk := Array.all_eq_true'.mp hk0 b (hinC b hb' hbin)
    rw [hbin] at hk
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', Array.all_eq_true'] at hk
    rcases hk with hk | ⟨⟨hnr, hbase⟩, hmin⟩
    · simp only [Bool.or_eq_true, Bool.and_eq_true]
      exact Or.inl hk
    · simp only [Bool.or_eq_true]
      right
      rw [hmain]
      apply isActive_mainRib
      apply mem_mainRib_of_min (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hnr]⟩)) hnr
      intro v hv hvn hvnr
      have hvin : blk v.network = true := by rw [hvn]; exact hbin
      rcases Array.mem_append.mp hv with hv | hv
      · have := hbase v hv
        rw [hvin] at this; cases this
      · have := hmin v (hinC v (Array.mem_filter.mp hv).1 hvin)
        rw [hvin, hvnr] at this
        simpa using this
  · exact Or.inl rfl


/-- The next hop of a route that passes `resolvesBase` resolves in a main RIB built from the
router's base routes. -/
theorem resolved_of_base (i : Fin N.size) {x : RouterState} (hf : AllFwd x) (hq0 : Q0 N i x)
    {z : Route} (hres : resolvesBase N.routers[i] z = true) :
    resolvedIn (Rib.ofRoutes x.main) z = true := by
  obtain ⟨rs, hmain, hbase⟩ := hq0
  unfold resolvesBase at hres
  unfold resolvedIn
  split
  · rename_i nh hnh
    rw [hnh] at hres
    simp only [Bool.or_eq_true] at hres ⊢
    rcases hres with h | h
    · exact Or.inl h
    · right
      obtain ⟨b, hb, hbc⟩ := Array.any_eq_true'.mp h
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hbc
      obtain ⟨hnr, hnet⟩ := hbc
      obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨b, hbase b hb, rfl, hnr⟩
      have hyf : y.nonForwarding = false := hf.tables.1 y (hmain ▸ hy)
      rw [hmain]
      have hfin : (⟨b.network.len.val, b.network.len.isLt⟩ : Fin 33) = b.network.len := Fin.eta _ _
      exact resolvable_mainRib hy hyf b.network.len.isLt (by rw [hyn, hfin]; exact hnet)
  · rfl

/-- **A router hears from its parent.** -/
theorem q_step_child (hc : Checks N leaf C rk root) (i : Fin N.size) (l : BgpLink)
    (hl : l ∈ N.routers[i].bgpLinks) (hlt : l.sender < N.size) (hleaf : leaf l.sender = false)
    (hlink : linkOK N C N.routers[i] l = true) (Y : Fin N.size → RouterState)
    (hY : ∀ k, Inv N leaf C k (Y k)) (hq0 : Q0 N i (Y i))
    (hq : Q N leaf ⟨l.sender, hlt⟩ (Y ⟨l.sender, hlt⟩)) :
    Q N leaf i (N.system.update i Y #[]) := by
  apply q_of_cand hc i Y hY
  intro p cands hp hcands
  have hk : N.routers[l.sender]? = some N.routers[l.sender] := Array.getElem?_eq_getElem hlt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  rw [states_lt Y hlt] at hxs
  have hleaf' : leaf (⟨l.sender, hlt⟩ : Fin N.size) = false := hleaf
  obtain ⟨rr, hrr, hrrn, hkeep⟩ := hq
  have hkeep : ((N.routers[l.sender].config.exportBgpFromBgpRib &&
      (rr.bgp.map (·.receivedFrom)) == some .self) ||
      (Rib.ofRoutes (Y ⟨l.sender, hlt⟩).main).isActive rr) = true := by
    rcases hkeep with h | h
    · rw [hleaf'] at h; cases h
    · exact h
  have hrrin : blk rr.network = true := blk_iff.mpr hrrn
  have hrrC := ((hY ⟨l.sender, hlt⟩).2 hleaf').2 rr hrr hrrin
  unfold linkOK at hlink
  rw [hk] at hlink
  simp only [] at hlink
  have h1 := Array.all_eq_true'.mp hlink rr hrrC
  rw [hrrin] at h1
  simp only [Bool.not_true, Bool.false_or] at h1
  split at h1
  · rename_i e he
    split at h1
    · rename_i z hz
      simp only [Bool.and_eq_true] at h1
      obtain ⟨hzin, hres⟩ := h1
      have shk := shape_of (hc.shape ⟨l.sender, hlt⟩)
      obtain ⟨pk, hpk, _⟩ := shk.bgp
      have hadd := ((shape_of (hc.shape i)).links l hl).2.1
      have hex := exports_mem_keep hxs hpk hadd hrr hkeep he
      have hresv := resolved_of_base i (hY i).1 hq0 hres
      obtain ⟨y, hy, hsk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs
        (by rw [states_lt Y hlt]; exact hxs) e hex z hz hresv
      refine ⟨y, hy, ?_⟩
      have := congrArg Prod.fst hsk
      simp only [sourceKey] at this
      rw [this]
      exact blk_iff.mp hzin
    · cases h1
  · cases h1

/-- **The root originates the destination.** -/
theorem q_step_root (hc : Checks N leaf C rk root) (i : Fin N.size) (hi : i.val = root)
    (Y : Fin N.size → RouterState) (hY : ∀ k, Inv N leaf C k (Y k)) (hq0 : Q0 N i (Y i)) :
    Q N leaf i (N.system.update i Y #[]) := by
  apply q_of_cand hc i Y hY
  intro p cands hp hcands
  have hr := hc.rootOk
  rw [← hi, getD_eq i.isLt] at hr
  unfold rootOK at hr
  have hp' : N.routers[i.val].bgp = some p := hp
  rw [hp'] at hr
  simp only [List.any_eq_true] at hr
  obtain ⟨⟨name, mech⟩, hnm, hr⟩ := hr
  simp only [] at hr
  split at hr
  · cases hr
  · rename_i pol hpol
    obtain ⟨b, hb, hbc⟩ := Array.any_eq_true'.mp hr
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hbc
    obtain ⟨⟨⟨⟨_, hnr⟩, hadm⟩, hmet⟩, hred⟩ := hbc
    split at hred
    · rename_i y hy
      obtain ⟨rs, hmain, hbase⟩ := hq0
      have hbm : b ∈ (Y i).main := by
        rw [hmain]
        apply mem_mainRib_of_min (hbase b hb) hnr
        intro v _ _ _
        simp [Rib.morePreferred, Rib.mainPreference, hadm, hmet]
      obtain ⟨c, hc', hcn⟩ := cands_of_redistribute hcands hnm hpol hbm hy
      exact ⟨c, hc', hcn.trans (blk_iff.mp hred)⟩
    · cases hred


/-- **Every router reaches the destination**, in a network that passes the checks. -/
theorem reach_of_checks (h : allChecks N leaf C rk root = true) :
    N.system.EventuallyStable (Quiet N) N.init (Reach.Requirement N) := by
  have hc := checks_of h
  intro ψ hψ env henv
  have henv' : ∀ t i, env t i = #[] := henv
  have hInv : ∀ t k, Inv N leaf C k (N.system.run ψ env N.init t k) :=
    System.run_invariant_adm N.system (Quiet N) (Inv N leaf C) N.init (fun i => inv_empty i)
      (fun i Y x hx hY => by
        have hx : x = #[] := hx
        subst hx
        exact inv_step hc i Y hY) ψ env henv
  have hQ0 : ∀ i, ∃ T, ∀ t, T ≤ t → Q0 N i (N.system.run ψ env N.init t i) := fun i =>
    eventually_dep N.system ψ hψ env N.init (Inv N leaf C) hInv (fun _ _ => True) (Q0 N) i []
      (by simp) (fun t Y _ _ => by rw [henv' t i]; exact q0_step hc i Y)
  have hQ : ∀ n, ∀ i : Fin N.size, rk i = n →
      ∃ T, ∀ t, T ≤ t → Q N leaf i (N.system.run ψ env N.init t i) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro i hn
      by_cases hroot : i.val = root
      · exact eventually_dep N.system ψ hψ env N.init (Inv N leaf C) hInv (Q0 N) (Q N leaf) i [i]
          (fun j hj => by simp at hj; subst hj; exact hQ0 j)
          (fun t Y hY hR => by
            rw [henv' t i]; exact q_step_root hc i hroot Y hY (hR i (by simp)))
      · have hp := hc.parent i hroot
        unfold parentOK at hp
        obtain ⟨l, hl, hlc⟩ := Array.any_eq_true'.mp hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hlc
        obtain ⟨⟨hrk, hleaf⟩, hlink⟩ := hlc
        have hlt := ((shape_of (hc.shape i)).links l hl).1
        let k : Fin N.size := ⟨l.sender, hlt⟩
        have hik : i ≠ k := by
          intro hik
          have : rk i = rk l.sender := by rw [hik]
          omega
        have hQk := ih (rk l.sender) (by omega) k rfl
        refine eventually_dep N.system ψ hψ env N.init (Inv N leaf C) hInv
          (fun j x => Q0 N j x ∧ (j = k → Q N leaf j x)) (Q N leaf) i [i, k] ?_ ?_
        · intro j hj
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
          rcases hj with hj | hj <;> rw [hj]
          · obtain ⟨T, hT⟩ := hQ0 i
            exact ⟨T, fun t ht => ⟨hT t ht, fun h => absurd h hik⟩⟩
          · obtain ⟨T, hT⟩ := eventually_and (hQ0 k) hQk
            exact ⟨T, fun t ht => ⟨(hT t ht).1, fun _ => (hT t ht).2⟩⟩
        · intro t Y hY hR
          rw [henv' t i]
          exact q_step_child hc i l hl hlt hleaf hlink Y hY (hR i (by simp)).1
            ((hR k (by simp)).2 rfl)
  obtain ⟨T, hT⟩ := bound_list (List.finRange N.size)
    (fun i t => Q N leaf i (N.system.run ψ env N.init t i)) (fun i _ => hQ (rk i) i rfl)
  refine ⟨T, fun t ht i => ?_⟩
  obtain ⟨r, hr, hn, _⟩ := hT i (List.mem_finRange i) t ht
  exact ⟨r, hr, hn⟩

end

end FatTree.Trial
