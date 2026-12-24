import experiments.fattree.runs.trial.Main

/-!
# The converges-before graph

Two converged predicates per router (index `Bool`):

* `false` (`NhQ`): the next hops of all the router's BGP sessions resolve in its main RIB (and,
  at `edge0_0`, the main RIB holds its connected route for the destination). A CB-root at every
  router: the configured connected routes are in the main RIB after any update.
* `true` (`SelQ`): the router selects a BGP route for the destination that it exports: one
  active in its main RIB, or (at `edge0_0`) one it originated. A CB-root at `edge0_0` (from its
  own `false`), and a CB-edge over every session of `delivT`, from the sender's `true` and the
  receiver's own `false`.
-/

namespace FatTree.Open.K20.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Reasoning
open LeanBatfish.Theory IndexedCBGraph Std.WP

attribute [local irreducible] network snapshot role

def NhQ (v : Fin network.size) (x : RouterState) : Prop :=
  (∀ l ∈ (rt v).bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  (v.val = originIdx → ∃ y ∈ x.main, connRoute y = true)

def SelQ (x : RouterState) : Prop :=
  ∃ b ∈ x.bgpBest, b.network = FatTree.dst ∧ b.bgp.isSome = true ∧
    ((Rib.ofRoutes x.main).isActive b = true ∨ b.bgp.map (·.receivedFrom) = some .self)

def Qf (v : Fin network.size) : Bool → RouterState → Prop
  | false => NhQ v
  | true => fun x => SelQ x

/-! ## Facts of the checks, by router -/

theorem bgp_some (v : Fin network.size) : ∃ p, (rt v).bgp = some p ∧
    p.aggregates.all (outsideB blk ·.network) = true ∧ (Bgp.ribSettings p).multipath = false ∧
    ((bgpOrigination (rt v).config p).all fun (name, _) => chkOrig v (rt v).config name) = true := by
  have h := (facts v).proc
  unfold chkProc at h
  split at h
  · rename_i p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨p, hp, h.1.1, h.1.2, h.2⟩
  · cases h

theorem link_facts {v : Fin network.size} {l : BgpLink} (hl : l ∈ (rt v).bgpLinks) :
    ∃ hs : l.sender < network.size, l.sender ≠ v.val ∧ l.session.reverse.additionalPaths = false ∧
      ∃ y ∈ (rt v).base, y.nonRouting = false ∧ y.nonForwarding = false ∧ y.admin = 0 ∧
        y.metric = 0 ∧ y.network = Prefix.make l.session.remoteIp y.network.len := by
  have h := (facts v).links
  simp only [chkLinks, Array.all_eq_true'] at h
  have h := h l hl
  simp only [chkLink, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Array.any_eq_true',
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hs, hne⟩, hadd⟩, -⟩, y, hy, ⟨⟨⟨⟨hnr, hnf⟩, ha⟩, hm⟩, hn⟩⟩ := h
  exact ⟨hs, hne, hadd, y, hy, hnr, hnf, ha, hm, hn⟩

theorem exportBgp (v : Fin network.size) : (rt v).config.exportBgpFromBgpRib = true := by
  have h := (facts v).conn
  simp only [chkConn, Bool.and_eq_true] at h
  exact h.1

theorem conn_facts {v : Fin network.size} (hv : v.val = originIdx) :
    (∃ y ∈ (rt v).base, connRoute y = true) ∧
    ∃ p, (rt v).bgp = some p ∧ (p.redistributionPolicy.bind (rt v).config.routingPolicies.find?).isSome := by
  have h := (facts v).conn
  simp only [chkConn, Bool.and_eq_true, hv, bne_self_eq_false, Bool.false_or] at h
  obtain ⟨-, hb, hp⟩ := h
  refine ⟨?_, ?_⟩
  · rw [Array.any_eq_true] at hb
    obtain ⟨i, hi, h⟩ := hb
    exact ⟨_, Array.getElem_mem hi, h⟩
  split at hp
  · exact ⟨_, ‹_›, hp⟩
  · cases hp

theorem tier_eq (v : Fin network.size) :
    FatTree.tier (FatTree.hostOf network v) = some (tierOfRole (role v)) := by
  have h := (facts v).role
  simp only [chkRole, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- The configured routes of a router other than `edge0_0` are outside the block. -/
theorem base_outside {v : Fin network.size} (hv : v.val ≠ originIdx) :
    (rt v).base.all (outsideB blk ·.network) = true := by
  have h := (facts v).base
  simp only [chkBase, Array.all_eq_true'] at h ⊢
  intro y hy
  have := h y hy
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at this
  rcases this with h | ⟨⟨⟨h, -⟩, -⟩⟩
  · simp [outsideB, h]
  · exact absurd h hv

/-! ## One update -/

/-- The candidates of a router's BGP RIB are BGP routes of its interface. -/
theorem cands_fit (v : Fin network.size) {Y : network.system.States} (hY : ∀ w, Inv w (Y w))
    {x : Input} {p : BgpProcess} (hp : (rt v).bgp = some p) {cands : Array Route}
    (h : (rt v).bgpCandidates network.routers p (network.states Y) (network.states Y (rt v).index)
      (Rib.ofRoutes (network.states Y (rt v).index).main) x = .ok cands) :
    Every (FitsP blk (PB v)) cands := by
  have hidx := index_eq v
  obtain ⟨_, hp', hagg, -, -⟩ := bgp_some v
  rw [hp] at hp'; cases hp'
  have hloc := (facts v).loc
  simp only [chkLocal, Bool.and_eq_true] at hloc
  have hb := brp v
  refine bgpCandidates_fits (Pold := P v) (Pk := P) (M := fun _ _ => True) h hloc.2 hagg
    ?_ ?_ (fun l hl k hk => hb.bgp.addPaths l hl k hk) (fun l hl k hk => hb.bgp.generated l hl k hk)
    (fun l hl k hk x hx hxin => send_fits hl hk hx hxin) ?_ (fun _ _ _ => trivial)
    (fun l _ => (Every.ofKeepsP (states_keeps hY l.sender)).1)
    (fun l _ => (Every.ofKeepsP (states_keeps hY l.sender)).2.2.1)
  · intro name mech hnm pol hpol x _ hxin
    exact fits_origination v hp hnm hpol hxin
  · intro ip s hs x _ hxin y hy
    have he := (facts v).ext
    simp only [chkExt, Array.all_eq_true'] at he
    exact (import_none_of_rejects (he _ hs) (by simpa [InBlock, blk] using hxin) hy).elim
  · have := (Every.ofKeepsP (states_keeps hY (rt v).index)).1
    rw [hidx] at this ⊢
    exact this

theorem update_parts (v : Fin network.size) (Y : network.system.States) {x : Input}
    (hx : FatTree.Open network v x) :
    ∃ (st : RouterState) (p : BgpProcess) (cands : Array Route), network.system.update v Y x = st ∧ (rt v).bgp = some p ∧
      (rt v).step network.routers (network.states Y) x = .ok st ∧
      (rt v).bgpCandidates network.routers p (network.states Y) (network.states Y (rt v).index)
        (Rib.ofRoutes (network.states Y (rt v).index).main) x = .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p)
        (Rib.ofRoutes (network.states Y (rt v).index).main) (network.states Y (rt v).index).bgp cands ∧
      ∃ ospfRes isisRes stat gens,
        st.main = mainRib ((rt v).base ++ stat ++ gens ++ ospfRes ++ isisRes ++
          (exposed (Bgp.ribSettings p) st.bgp st.bgpBest).filter (!·.nonRouting)) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y hx
  obtain ⟨p, hp, -⟩ := bgp_some v
  obtain ⟨ospfRes, isisRes, stat, gens, -, -, hbgp, -, -, -, -, hmain⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨st, p, cands, heq, hp, hst, hc, hsel, ospfRes.2.2.2.2, isisRes.2.2, stat, gens, ?_⟩
  rw [hmain, hp]

theorem states_gen_fin (N : Network) (Y : Fin N.size → RouterState) (v : Fin N.size) :
    N.states Y v.val = Y v := by
  unfold Network.states
  rw [dif_pos v.isLt]

theorem states_fin (Y : network.system.States) (v : Fin network.size) :
    network.states Y v.val = Y v := states_gen_fin network Y v

theorem states_idx (Y : network.system.States) (v : Fin network.size) :
    network.states Y (rt v).index = Y v := by
  rw [index_eq, states_fin]

theorem memL {y : Route} {a b c d e f : Array Route} (hy : y ∈ a) : y ∈ a ++ b ++ c ++ d ++ e ++ f :=
  Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hy))))

/-! ## The roots -/

theorem nh_root (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : FatTree.Open network v x) : NhQ v (network.system.update v Y x) := by
  obtain ⟨st, p, cands, heq, hp, hst, hc, hsel, ospfRes, isisRes, stat, gens, hmain⟩ :=
    update_parts v Y hx
  rw [heq]
  constructor
  · intro l hl
    obtain ⟨_, _, _, y, hy, hnr, hnf, ha, hm, hn⟩ := link_facts hl
    rw [hmain]
    exact resolvable_mainRib (mem_mainRib_of_zero (memL hy) hnr ⟨ha, hm⟩) hnf
      y.network.len.isLt hn
  · intro hv
    obtain ⟨⟨y, hy, hcr⟩, -⟩ := conn_facts hv
    have hcr' := hcr
    simp only [connRoute, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcr'
    refine ⟨y, ?_, hcr⟩
    rw [hmain]
    exact mem_mainRib_of_zero (memL hy) hcr'.1.1.1.2 ⟨hcr'.1.1.2, hcr'.1.2⟩

/-- A route that a router originates is offered to its BGP RIB, as a candidate of the same
prefix. -/
theorem cands_of_originated {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hnm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main) {z : Route}
    (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ c ∈ cands, c.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hnm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
  obtain ⟨zs, hzs⟩ := collect_each horig hnm'
  have hzo : z ∈ originated := by
    refine collect_mem horig hnm' hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y, hy, hyn⟩ := localBest_nonempty (p := p) hzo
  obtain ⟨c, hc, hck⟩ := evictSameSource_source
    (Array.mem_append_left _ (Array.mem_append_left _ hy) : y ∈ localBest p originated ++ _ ++ aggs)
  refine ⟨c, hc, ?_⟩
  have := congrArg Prod.fst hck
  simp only [sourceKey] at this
  rw [this, hyn]

theorem origin_root (v : Fin network.size) (hv : v.val = originIdx) (Y : network.system.States)
    (x : Input) (hx : FatTree.Open network v x) (hY : ∀ w, Inv w (Y w)) (hown : NhQ v (Y v)) :
    SelQ (network.system.update v Y x) := by
  obtain ⟨st, p, cands, heq, hp, hst, hc, hsel, -⟩ := update_parts v Y hx
  rw [heq]
  obtain ⟨y, hy, hcr⟩ := hown.2 hv
  have hcr' := hcr
  simp only [connRoute, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at hcr'
  obtain ⟨⟨⟨⟨⟨⟨hnet, hproto⟩, hbn⟩, -⟩, -⟩, -⟩, hgen⟩ := hcr'
  obtain ⟨-, p', hp', hsome⟩ := conn_facts hv
  rw [hp] at hp'; cases hp'
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨_, hp'', -, -, horig⟩ := bgp_some v
  rw [hp] at hp''; cases hp''
  have hnm : (p.redistributionPolicy, OriginMechanism.redistribute) ∈ bgpOrigination (rt v).config p := by
    unfold bgpOrigination; split <;> simp
  have ho := List.all_eq_true.mp horig _ hnm
  simp only [chkOrig, hpol, hv, originIdx, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at ho
  have hb : y.isBgpRoute = false := by simp [Route.isBgpRoute, hbn]
  have hred := redist_origin (p := p) (mech := .redistribute) ho hnet hb
  have hy' : y ∈ (network.states Y (rt v).index).main := by rw [states_idx]; exact hy
  cases hr : Bgp.redistribute (rt v).config p pol .redistribute y with
  | error m => rw [hr] at hred; exact hred.elim
  | ok o =>
    rw [hr] at hred
    cases o with
    | none => simp [Staged.Holds, hproto] at hred
    | some z =>
      obtain ⟨-, -, hzn⟩ := hred
      obtain ⟨c, hcm, hcn⟩ := cands_of_originated hc hnm hpol hy' hr
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (network.states Y (rt v).index).main)
        (old := (network.states Y (rt v).index).bgp) hcm
      have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
          (Rib.ofRoutes (network.states Y (rt v).index).main) (network.states Y (rt v).index).bgp
          cands).2 := by rw [← hsel]
      have hbc := mem_selectBgp (Or.inr hb)
      have hbdst : b.network = FatTree.dst := by rw [hbn, hcn, hzn]
      obtain ⟨hPb, hbs⟩ := cands_fit v hY hp hc b hbc (by simp [InBlock, blk, hbdst])
      have hr : role v = .origin := (origin_iff v).mpr hv
      simp only [P, hr, PR] at hPb
      refine ⟨b, by rw [hbest]; exact hb, hbdst, hbs, Or.inr ?_⟩
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hbs
      have := hPb.2.1
      simp only [ha, Option.map_some, Option.getD_some] at this ⊢
      rw [this]

/-! ## The edges -/

theorem nonRouting_of_P {k : Nat} (hk : role k ≠ .origin) {x : Route} (hx : P k x) :
    x.nonRouting = false := by
  unfold P at hx
  revert hx hk
  cases role k <;> intro hk hx <;> simp only [PR] at hx <;> simp_all

theorem exposed_best {p : BgpProcess} (v : Fin network.size) (hp : (rt v).bgp = some p)
    (kept best : Array Route) : exposed (Bgp.ribSettings p) kept best = best := by
  obtain ⟨_, hp', -, hm, -⟩ := bgp_some v
  rw [hp] at hp'; cases hp'
  simp [exposed, hm]

theorem deliver_edge {u v : Fin network.size} {l : BgpLink} (hl : l ∈ (rt v).bgpLinks)
    (hlu : l.sender = u.val) (hdel : delivers (role u) (role v) = true) (Y : network.system.States)
    (x : Input) (hx : FatTree.Open network v x) (hY : ∀ w, Inv w (Y w)) (hsrc : SelQ (Y u))
    (hown : NhQ v (Y v)) : SelQ (network.system.update v Y x) := by
  obtain ⟨st, p, cands, heq, hp, hst, hc, hsel, -⟩ := update_parts v Y hx
  rw [heq]
  obtain ⟨b, hb, hbn, hbs, hbk⟩ := hsrc
  have hPb : P u b := (Every.ofKeepsP (hY u)).2.2.1 b hb (by simp [InBlock, blk, hbn])
  -- The session's condition, by the solver.
  have hmem : ({ sender := l.sender, receiver := v, session := l.session, label := (role l.sender, role v) } : LinkSpec (Role × Role)) ∈ delivEntries v l := by
    simp [delivEntries, hlu, hdel]
  have hvc := delivOk _ (deliv_mem hl _ hmem) b (fun _ h => by cases h; exact hbn)
    ⟨by simpa [P, hlu] using hPb, hbs⟩
  obtain ⟨e, he, z, hz, hQz⟩ := through_of_triple hvc
  have hk : network.routers[l.sender]? = some (rt u) := by
    rw [hlu]; exact Array.getElem?_eq_getElem u.isLt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hsu : network.states Y l.sender = Y u := by rw [hlu, states_fin]
  rw [hsu] at hxs
  obtain ⟨pu, hpu, -, -, -⟩ := bgp_some u
  obtain ⟨-, -, hap, -⟩ := link_facts hl
  have he' : Bgp.exportRoute (rt u).config l.session.reverse b = .ok (some e) := by
    rw [config_eq u, ← hlu]; exact he
  have hkeep : (Rib.ofRoutes (Y u).main).isActive b = true ∨
      ((rt u).config.exportBgpFromBgpRib = true ∧ b.bgp.map (·.receivedFrom) = some .self) := by
    rcases hbk with h | h
    · exact Or.inl h
    · exact Or.inr ⟨exportBgp u, h⟩
  have hex := exports_mem' hxs hpu hap hb hkeep he'
  have hres : resolvedIn (Rib.ofRoutes (network.states Y (rt v).index).main) z = true := by
    unfold resolvedIn
    rw [hQz.2]
    simp only [Bool.or_eq_true, beq_iff_eq]
    right
    rw [states_idx]
    exact hown.1 l hl
  have hcfgv : (rt v).config = configAt snapshot v := config_eq v
  rw [← hsu] at hxs
  have hz' : Bgp.importRoute (rt v).config l.session e = .ok (some z) := by rw [hcfgv]; exact hz
  obtain ⟨c, hcm, hck⟩ := (bgpCandidates_mem hc).2 l hl (rt u) hk xs hxs e hex z hz' hres
  have hcn : c.network = FatTree.dst := by
    have := congrArg Prod.fst hck
    simp only [sourceKey] at this
    rw [this, (importRoute_network hz').1, (exportRoute_network he').1, hbn]
  -- A best path for the destination, and one in the main RIB.
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (network.states Y (rt v).index).main) (network.states Y (rt v).index).bgp
      cands).2 := by rw [← hsel]
  have hrv : role v ≠ .origin := by
    intro h; rw [h] at hdel; cases role u <;> simp [delivers] at hdel
  have hv0 : v.val ≠ originIdx := fun h => hrv ((origin_iff v).mpr h)
  have hfit : ∀ y ∈ st.bgpBest, y.network = FatTree.dst → PB v y := by
    intro y hy hyn
    rw [hbest] at hy
    exact cands_fit v hY hp hc y (mem_selectBgp (Or.inr hy)) (by simp [InBlock, blk, hyn])
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y (rt v).index).main)
    (old := (network.states Y (rt v).index).bgp) hcm
  rw [← hbest, hcn] at * 
  have hb'P := hfit b' hb' hb'n
  obtain ⟨others, hout, hmain⟩ := step_main_blockP hst (brp v) (base_outside hv0)
    (states_keeps hY _) (fun l _ => states_keeps hY l.sender) (fun l _ => states_keeps hY l.sender)
  rw [hp] at hmain
  simp only [exposed_best v hp] at hmain
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b', Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [nonRouting_of_P hrv hb'P.1]⟩),
      hb'n, nonRouting_of_P hrv hb'P.1⟩
  have hyo := mem_mainRib hy
  rcases Array.mem_append.mp hyo with hyo | hyo
  · exact absurd (by simp [InBlock, blk, hyn]) (hout y hyo)
  · have hyb := (Array.mem_filter.mp hyo).1
    refine ⟨y, hyb, hyn, (hfit y hyb hyn).2, Or.inl ?_⟩
    rw [hmain]
    exact isActive_mainRib hy

end FatTree.Open.K20.Proof
