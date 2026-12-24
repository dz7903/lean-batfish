import experiments.fattree.runs.trial.Inv

/-!
# The converges-before graph

Two converged predicates per router (`I = Bool`):

* `Q v false` (`ConnQ`): the router's main RIB resolves the addresses of its BGP neighbors
  (its connected routes), and `edge0_0`'s holds its connected route to the destination;
* `Q v true` (`SelQ`): the router selects a route for the destination, active in its main RIB
  (for `edge0_0`: one with BGP attributes, which it originated).

CB-roots: `Q v false` for every router (any update), and `Q e00 true` from `Q e00 false`.
CB-edges: from the router's `parentOf` in `Q _ true`, with its own `Q v false`, to `Q v true`.
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory
open Std.WP

attribute [local irreducible] network roleOf parentOf

def ConnQ (v : Fin network.size) (X : RouterState) : Prop :=
  (∀ l ∈ network.routers[v].bgpLinks,
    Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
  (v.val = 108 → ∃ c ∈ X.main, c.network = FatTree.dst ∧ c.bgp = none ∧
    c.generated = false ∧ c.protocol = .connected)

def SelQ (v : Fin network.size) (X : RouterState) : Prop :=
  ∃ r ∈ X.bgpBest, r.network = FatTree.dst ∧
    ((v.val ≠ 108 ∧ (Rib.ofRoutes X.main).isActive r = true) ∨
      (v.val = 108 ∧ r.bgp.isSome = true))

def Q (v : Fin network.size) : Bool → RouterState → Prop
  | false => ConnQ v
  | true => SelQ v

theorem stepCheck_ok : network.stepCheck = true := by
  have h' := checks_ok
  simp only [allChecks, Bool.and_eq_true] at h'
  exact h'.1.1.2

theorem upd (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network stepCheck_ok v Y x (by rw [hx]; simp)

theorem states_fin (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  unfold Network.states
  simp

/-- A triple whose condition on errors is false. -/
theorem triple_err_false {α : Type} {x : EvalM α} {Q : α → Prop} {E : String → Prop}
    (ht : Triple x True Q E) (hE : ∀ m, ¬ E m) : Triple x True Q (fun _ => False) := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => Triple.iff.mp ht trivial
  | error m => exact absurd (Triple.iff.mp ht trivial) (hE m)

theorem fin108 {v : Fin network.size} (h : v.val = 108) :
    network.routers[v] = network.routers[108]! := by
  obtain ⟨n, hn⟩ := v
  simp only at h
  subst h
  rw [getElem!_eq hn]
  rfl

/-! ## CB-roots -/

theorem conn_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x) : ConnQ v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := upd v Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hv := v.isLt
  rc_facts hv
  rw [getElem!_eq hv] at h12
  simp only [Array.all_eq_true', Bool.and_eq_true] at h12
  constructor
  · intro l hl
    have hc := (h12 l hl).2
    simp only [connOk, Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    obtain ⟨y, hy, ⟨⟨⟨⟨hnet, hadm⟩, hmet⟩, hnr⟩, hnf⟩⟩ := hc
    rw [hmain]
    exact resolvable_mainRib (mem_mainRib_of_zero (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hy))))) hnr
      (by simp [Rib.mainPreference, hadm, hmet])) hnf y.network.len.isLt hnet
  · intro h108
    obtain ⟨_, _, _, _, _, _, _, h8⟩ := e00_parts
    simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      Option.isNone_iff_eq_none] at h8
    obtain ⟨c, hc, ⟨⟨⟨⟨⟨⟨hcn, hcb⟩, hcg⟩, hca⟩, hcm⟩, hcnr⟩, hcp⟩⟩ := h8
    have hr : network.routers[v] = network.routers[108]! := fin108 h108
    rw [← hr] at hc
    refine ⟨c, ?_, hcn, hcb, hcg, hcp⟩
    rw [hmain]
    exact mem_mainRib_of_zero (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hc))))) hcnr (by simp [Rib.mainPreference, hca, hcm])


theorem import_protocol {c : Configuration} {s : Bgp.Session} {x y : Route}
    (h : Bgp.importRoute c s x = .ok (some y)) : y.protocol ≠ .connected := by
  unfold Bgp.importRoute at h
  simp only [pure, Except.pure, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals (try simp only [reduceCtorEq, Except.ok.injEq, Option.some.injEq] at h)
  all_goals first
    | (subst h; simp; done)
    | (subst h; rw [Policy.process_protocol ‹Policy.process _ _ _ = .ok _›]; split <;> simp; done)
    | (subst h; rw [Policy.process_protocol ‹Policy.process _ _ _ = .ok _›]; simp; done)
    | (cases h)

theorem redistribute_protocol {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {x y : Route}
    (h : Bgp.redistribute c p pol mech x = .ok (some y)) : y.protocol ≠ .connected := by
  unfold Bgp.redistribute at h
  split at h
  · simp [pure, Except.pure] at h
  · obtain ⟨o, ho, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    split at h
    · cases h; rw [Policy.process_protocol ho]; simp [Bgp.fromMainRib]
    · cases h

/-- `edge0_0`'s candidates are not connected routes. -/
theorem e00_cands {net : Array Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : network.routers[108]!.bgpCandidates net p X old oldMain input = .ok cands)
    (hp : network.routers[108]!.bgp = some p) {y : Route} (hy : y ∈ cands) :
    y.protocol ≠ .connected := by
  obtain ⟨_, hp', _, _, _, _, _⟩ := e00_facts
  rw [hp] at hp'
  cases hp'
  obtain ⟨h1, _, h3, _⟩ := e00_parts
  rw [hp] at h1
  simp only [Bool.and_eq_true] at h1
  have hagg := h1.2
  have h108 : 108 < network.size := by rw [size_eq]; decide
  have h11 : network.routers[108]!.externalPeers.isEmpty = true := by
    rc_facts h108
    exact h11
  rcases bgpCandidates_from h hy with ⟨pol, mech, x, _, hr⟩ | ⟨a, ha, _⟩ |
      ⟨l, _, k, _, xs, _, x, _, hi⟩ | ⟨a, _, e, he, _⟩ | ⟨ys, hys, hyy⟩
  · exact redistribute_protocol hr
  · simp only [Array.isEmpty_iff] at h3; rw [h3] at ha; simp at ha
  · exact import_protocol hi
  · simp only [Array.isEmpty_iff] at h11; rw [h11] at he; simp at he
  · obtain ⟨a, ha, _⟩ := Reasoning.aggregateRoutes_network hys y hyy
    simp only [Array.isEmpty_iff] at hagg; rw [hagg] at ha; simp at ha

theorem iface_nonRouting {ρ : Role} {x : Route} (h : Iface ρ x) (hne : ρ ≠ .e00) :
    x.nonRouting = false := by
  cases ρ <;> simp only [Iface] at h <;> first | exact absurd rfl hne | exact h.2.2.1 | exact h.2.2 | exact h.elim

/-- The update of router `v` keeps the block in its interface. -/
theorem step_keeps (hvc : ∀ l ∈ table.links, table.Vc l) (v : Fin network.size)
    (Y : Fin network.size → RouterState) {x : Input} (hx : FatTree.Quiet network v x)
    (hY : ∀ w : Fin network.size, KeepsBlockP block (P w) (Y w)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st) :
    KeepsBlockP block (P v) st := by
  have := step_blockP (M := M) hst (blockRouter hvc v) (states_inv hY _)
    (by rw [hx]; simp) (fun l _ => states_inv hY _) (fun l _ => states_inv hY _)
    (fun l _ => states_inv hY _)
  have hidx : network.routers[v].index = v.val := index_eq v.isLt
  rwa [hidx] at this

def e00Fin : Fin network.size := ⟨108, by rw [size_eq]; decide⟩

theorem e00_root (hvc : ∀ l ∈ table.links, table.Vc l) (Y : Fin network.size → RouterState)
    (x : Input) (hx : FatTree.Quiet network e00Fin x)
    (hY : ∀ w : Fin network.size, KeepsBlockP block (P w) (Y w))
    (hown : ConnQ e00Fin (Y e00Fin)) : SelQ e00Fin (network.system.update e00Fin Y x) := by
  obtain ⟨st, hst, heq⟩ := upd e00Fin Y x hx
  rw [heq]
  have hkeep := step_keeps hvc e00Fin Y hx hY hst
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨p, hp, hp1, hp2, hp3, hp4, hp5⟩ := e00_facts
  have hr : network.routers[e00Fin] = network.routers[108]! := by
    rw [getElem!_eq (by rw [size_eq]; decide)]; rfl
  rw [hr] at hbgp
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hidx : network.routers[108]!.index = 108 := by
    rw [← hr]; exact index_eq e00Fin.isLt
  have hold : network.states Y network.routers[108]!.index = Y e00Fin := by
    rw [hidx]; exact states_fin Y e00Fin
  obtain ⟨c, hcm, hcn, hcb, hcg, hcp⟩ := hown.2 rfl
  obtain ⟨_, _, _, h4, _⟩ := e00_parts
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp h4
  have ht := e00_redist_some pol p hp1 hp2 hpol c hcn hcb hcg hcp
  obtain ⟨o, ho, z, rfl, hzn⟩ := of_triple_ok ht
  rw [← cfg_e00] at ho
  obtain ⟨y, hy, hyn⟩ := bgpCandidates_orig hc (name := some "~BGP_REDISTRIBUTION_POLICY:default~")
    (mech := .redistribute) (pol := pol) (by simp [bgpOrigination, hp5, hp3])
    (by simp [cfg_e00, hpol]) (x := c) (by rw [hold]; exact hcm) ho
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (network.states Y network.routers[108]!.index).main)
      (network.states Y network.routers[108]!.index).bgp cands).2 := congrArg Prod.snd hres
  rw [← hbest] at hb
  have hbP : P e00Fin b := (Every.ofKeepsP hkeep).2.2.1 b hb (by
    show block b.network = true; simp [block, hbn, hyn, hzn])
  have hprot : b.protocol ≠ .connected := by
    rw [hbest] at hb
    exact e00_cands hc hp (mem_selectBgp (Or.inr hb))
  have hrole : roleOf e00Fin = .e00 := (role_e00 e00Fin.isLt).mpr rfl
  simp only [P, hrole, Iface] at hbP
  refine ⟨b, hb, hbn.trans (hyn.trans hzn), Or.inr ⟨rfl, ?_⟩⟩
  rcases hbP.2.2.2.2.2 with h | h
  · exact h
  · exact absurd h hprot


/-- The neighbor router `v` learns the destination from. -/
def parentFin (v : Fin network.size) : Fin network.size :=
  if h : parentOf v < network.size then ⟨parentOf v, h⟩ else v

/-- The link from the parent: it exists, and the parent is a router of the network. -/
theorem parent_link {v : Fin network.size} (h108 : v.val ≠ 108) :
    ∃ l ∈ network.routers[v].bgpLinks, l.sender = parentOf v ∧ parentOf v < network.size ∧
      (parentFin v).val = parentOf v ∧
      depth (roleOf (parentOf v)) + 1 = depth (roleOf v) := by
  have hv := v.isLt
  rc_facts hv
  rw [getElem!_eq hv] at h12 h16
  simp only [Bool.or_eq_true, beq_iff_eq, h108, false_or, Bool.and_eq_true,
    Array.any_eq_true', beq_iff_eq] at h16
  obtain ⟨⟨l, hl, hls⟩, hd⟩ := h16
  simp only [Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq] at h12
  have hlt := (h12 l hl).1.1.1
  rw [hls] at hlt
  exact ⟨l, hl, hls, hlt, by simp [parentFin, hlt], hd⟩

theorem edge_update (hvc : ∀ l ∈ table.links, table.Vc l) (v : Fin network.size)
    (h108 : v.val ≠ 108) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x)
    (hY : ∀ w : Fin network.size, KeepsBlockP block (P w) (Y w))
    (hsrc : SelQ (parentFin v) (Y (parentFin v))) (hown : ConnQ v (Y v)) :
    SelQ v (network.system.update v Y x) := by
  have hv := v.isLt
  have hidx : network.routers[v].index = v.val := index_eq hv
  obtain ⟨l, hl, hls, hplt, hpf, _⟩ := parent_link h108
  obtain ⟨u, hu⟩ : ∃ u, u = parentFin v := ⟨_, rfl⟩
  rw [← hu] at hsrc hpf
  obtain ⟨r0, hr0, hr0n, hact⟩ := hsrc
  have hPr0 : P u r0 := (Every.ofKeepsP (hY u)).2.2.1 r0 hr0 (by
    show block r0.network = true; simp [block, hr0n])
  have hsu : l.sender = u.val := by rw [hls, hpf]
  -- The route the parent selected has BGP attributes.
  have hbs : r0.bgp.isSome = true := by
    by_cases hu108 : u.val = 108
    · rcases hact with h | h
      · exact absurd hu108 h.1
      · exact h.2
    · exact bgp_isSome u.isLt hu108 hPr0
  -- The link delivers a route.
  have hmem := spec_mem hl (s := delSpec network.routers[v] l) (by
    unfold specsOf delSpec
    exact List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, by simp [index_eq hv, hls]⟩)
  have hPr0' : Iface (roleOf l.sender) r0 := by rw [hsu]; exact hPr0
  have ht := hvc _ hmem r0 (fun p hp => by cases hp; exact hr0n) ⟨hPr0', by simpa [delSpec] using hbs⟩
  simp only [delSpec] at ht
  have ht' := triple_err_false ht (fun m hm => by simp [table] at hm)
  obtain ⟨e, he, z, hz, hzn, hznh⟩ := through_of_triple ht'
  -- The update of `v`.
  obtain ⟨st, hst, heq⟩ := upd v Y x hx
  rw [heq]
  have hkeep := step_keeps hvc v Y hx hY hst
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  rc_facts hv
  rw [getElem!_eq hv] at h10 h12 h13
  obtain ⟨p, hp, hmp⟩ : ∃ p, network.routers[v].bgp = some p ∧ (Bgp.ribSettings p).multipath = false := by
    revert h10
    cases network.routers[v].bgp with
    | none => simp
    | some p => intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨p, rfl, h.2⟩
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  have hlt : l.sender < network.routers.size := by rw [hls]; exact hplt
  have hk : network.routers[l.sender]? = some network.routers[l.sender] :=
    Array.getElem?_eq_getElem hlt
  have hap : l.session.reverse.additionalPaths = false := by
    simp only [Array.all_eq_true'] at h12
    have := (h12 l hl)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.1.1.2
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  -- The parent sends the route.
  have hsend : e ∈ xs := by
    have hlt' : l.sender < network.size := hlt
    rc_facts hlt'
    rw [getElem!_eq hlt'] at h10
    obtain ⟨pk, hpk⟩ : ∃ pk, network.routers[l.sender].bgp = some pk := by
      revert h10
      cases network.routers[l.sender].bgp with
      | none => simp
      | some pk => intro _; exact ⟨pk, rfl⟩
    have hst' : network.states Y l.sender = Y u := by rw [hsu]; exact states_fin Y u
    refine exports_mem' hxs hpk hap (by rw [hst']; exact hr0) ?_ ?_
    · rcases hact with ⟨_, h⟩ | ⟨hu108, _⟩
      · left; rw [hst']; exact h
      · right
        have hr108 : network.routers[l.sender] = network.routers[108]! := by
          rw [getElem!_eq (by omega)]; simp [hsu, hu108]
        obtain ⟨_, _, _, _, _, _, hp5⟩ := e00_facts
        refine ⟨by rw [hr108]; exact hp5, ?_⟩
        have hrole : roleOf u = .e00 := (role_e00 u.isLt).mpr hu108
        simp only [P, hrole, Iface] at hPr0
        have hrf := hPr0.2.2.2.2.1
        revert hrf hbs
        cases r0.bgp <;> simp
    · have hcfg : table.cfg l.sender = network.routers[l.sender].config := by
        simp only [table]; rw [getElem!_eq (by omega)]
      rw [← hcfg]; exact he
  -- `v` imports it: a candidate for the destination.
  have hcv : table.cfg network.routers[v].index = network.routers[v].config := by
    simp only [table]; rw [hidx, getElem!_eq hv]; rfl
  rw [hcv] at hz
  have hstv : network.states Y network.routers[v].index = Y v := by
    rw [hidx]; exact states_fin Y v
  obtain ⟨y, hy, hsk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hsend z hz (by
    unfold resolvedIn
    rw [hznh]
    simp only [Bool.or_eq_true]
    right
    rw [hstv]
    exact hown.1 l hl)
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hsk
    simp only [sourceKey] at this
    rw [this, hzn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (network.states Y network.routers[v].index).main)
      (network.states Y network.routers[v].index).bgp cands).2 := congrArg Prod.snd hres
  rw [← hbest] at hb
  have hbn' : b.network = FatTree.dst := hbn.trans hyn
  -- Selected, it is active in the main RIB.
  have hbP : P v b := (Every.ofKeepsP hkeep).2.2.1 b hb (by
    show block b.network = true; simp [block, hbn'])
  have hne : roleOf v ≠ .e00 := fun h => h108 ((role_e00 hv).mp h)
  have hbnr : b.nonRouting = false := iface_nonRouting hbP hne
  have hbase : network.routers[v].base.all (outsideB block ·.network) = true := by
    simp only [Array.all_eq_true'] at h13 ⊢
    intro y hy
    have := h13 y hy
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with h | ⟨_, h⟩
    · exact h
    · exact absurd h h108
  obtain ⟨others, hout, hmain⟩ := step_main_blockP (M := M) hst (blockRouter hvc v) hbase
    (states_inv hY _) (fun l _ => states_inv hY _) (fun l _ => states_inv hY _)
  rw [hp] at hmain
  simp only [exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
  obtain ⟨w, hw, hwn⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn', hbnr⟩
  have hwo := mem_mainRib hw
  rcases Array.mem_append.mp hwo with hwo | hwo
  · exact absurd (show block w.network = true by simp [block, hwn]) (hout w hwo)
  · refine ⟨w, (Array.mem_filter.mp hwo).1, hwn, Or.inl ⟨h108, ?_⟩⟩
    rw [hmain]
    exact isActive_mainRib hw


/-! ## The graph -/

open IndexedCBGraph

def roots : List (Root network.size Bool) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := false }) ++
    [{ router := e00Fin, own := [false], concl := true }]

def edges : List (Edge network.size Bool) :=
  ((List.finRange network.size).filter (fun v => v.val != 108)).map fun v =>
    { src := parentFin v, prem := true, dst := v, own := [false], concl := true }

theorem parent_ne {v : Fin network.size} (h108 : v.val ≠ 108) : parentFin v ≠ v := by
  obtain ⟨_, _, _, _, hpf, hd⟩ := parent_link h108
  intro h
  rw [h] at hpf
  rw [← hpf] at hd
  omega

def graph (hvc : ∀ l ∈ table.links, table.Vc l) :
    SystemCBGraph network.system (FatTree.Quiet network) Bool {} where
  Inv v X := KeepsBlockP block (P v) X
  Q v i X := Q v i X
  roots := roots
  edges := edges
  edge_ne e he := by
    simp only [edges, List.mem_map, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne,
      ne_eq] at he
    obtain ⟨v, hv, rfl⟩ := he
    exact parent_ne hv
  inv_empty v := keepsBlockP_empty
  inv_update v Y x hx hY := inv_update hvc v Y x hx hY
  root_update r hr Y x hx hY hown := by
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at hr
    rcases hr with ⟨v, rfl⟩ | rfl
    · exact conn_update v Y x hx
    · exact e00_root hvc Y x hx hY (hown false (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    simp only [edges, List.mem_map, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne,
      ne_eq] at he
    obtain ⟨v, hv, rfl⟩ := he
    exact edge_update hvc v hv Y x hx hY hsrc (hown false (by simp))

/-- Every router's `Q v true` is derived from the roots in 7 rounds (`closure`, computed). -/
theorem closure_ok : (List.finRange network.size).all
    (fun v => decide ((v, true) ∈ closure roots edges 7)) = true := by native_decide

/-! ## The property -/

theorem valleyFree_of (Y : Fin network.size → RouterState) (i : Fin network.size)
    (hInv : KeepsBlockP block (P i) (Y i)) (r : Route) (hr : r ∈ (Y i).bgpBest)
    (hrn : r.network = FatTree.dst) : FatTree.ValleyFree network i r := by
  have hP : P i r := (Every.ofKeepsP hInv).2.2.1 r hr (by
    show block r.network = true; simp [block, hrn])
  obtain ⟨l, hl, hpath⟩ := paths_spec (iface_paths hP)
  have hv := i.isLt
  rc_facts hv
  simp only [List.all_eq_true] at h18
  have hc := h18 l hl
  unfold vfCheck at hc
  rw [dif_pos hv] at hc
  unfold FatTree.ValleyFree
  rw [pathTiers_eq, hpath]
  revert hc
  cases tiersOf ⟨i.val, hv⟩ (l.map AsSet.single).toArray with
  | none => simp
  | some ts => intro hc; exact ⟨ts, rfl, upThenDown_of hc⟩

theorem valley_free_of (hvc : ∀ l ∈ table.links, table.Vc l) :
    network.system.EventuallyStable (FatTree.Quiet network) network.init
      (FatTree.ValleyFree.Requirement network) := by
  refine (graph hvc).eventuallyStable (X := network.init) (fun v => keepsBlockP_empty)
    ((List.finRange network.size).map (fun v => (v, true))) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    have := List.all_eq_true.mp closure_ok v (List.mem_finRange v)
    exact connected_of_mem_closure (k := 7) (of_decide_eq_true this)
  · intro Y hInv hQ i
    have hs : SelQ i (Y i) := hQ (i, true) (by simp)
    obtain ⟨r, hr, hrn, _⟩ := hs
    refine ⟨⟨r, hr, hrn⟩, ?_⟩
    intro r' ⟨hr', hr'n⟩
    exact valleyFree_of Y i (hInv i) r' hr' hr'n

end FatTree.Guarded.K12.Trial
