import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph of `reach`, from the checks

`reachOfOk` proves the property from `allOk = true`, which `Solution.lean` gets by
`native_decide`.

* Invariant: the routes for the destination are among `UD v` (`KeepsBlock`, kept by
  `step_block`), and every route is usable for forwarding (`AllFwd`, kept by `step_fwd`).
* `Q v .conn`: the main RIB resolves the next hops of the routes `v` learns, and holds `v`'s own
  routes for the destination. A CB-root at every router.
* `Q v .dst`: `v` selects a BGP route for the destination that it exports. A CB-root at
  `edge0_0`, with `conn`; a CB-edge over each link whose check `edgeOk` passes, with `conn` of
  the receiving router.
-/

namespace FatTree.Irregular.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph LeanBatfish.Reasoning

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

/-- The invariant. -/
def Inv (v : Fin network.size) (X : RouterState) : Prop :=
  KeepsBlock blockD (UD v.val) X ∧ AllFwd X

/-- The converged predicates. -/
def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn, X => (∀ nh ∈ nhs v, Bgp.resolvable (Rib.ofRoutes X.main) nh = true) ∧
      ∀ c ∈ origs v, c ∈ X.main
  | .dst, X => ∃ r ∈ X.bgpBest, r.network = dst ∧ r.bgp.isSome = true ∧
      ((Rib.ofRoutes X.main).isActive r = true ∨
        ((rt v).config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self))

section
variable (hok : allOk = true)
include hok

theorem ok_parts : network.stepCheck = true ∧
    (∀ v, routerOk v = true) ∧ (∀ v : Fin network.size, v.val ≠ e00 → relayOk v = true) ∧
    (∃ h : e00 < network.size, originOk ⟨e00, h⟩ = true ∧ connOk ⟨e00, h⟩ = true) ∧
    edgesOk = true := by
  unfold allOk at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hs, hr⟩, ho⟩, he⟩ := hok
  refine ⟨hs, fun v => (hr v).1, fun v hv => ((hr v).2.resolve_left hv), ?_, he⟩
  split at ho
  · rename_i h
    simp only [Bool.and_eq_true] at ho
    exact ⟨h, ho⟩
  · cases ho

theorem routerOk_parts (v : Fin network.size) :
    (rt v).index = v.val ∧ network.blockRouterCheck blockD UD menu (rt v) = true ∧
    fwdRouterB (rt v) = true ∧ (∀ l ∈ (rt v).bgpLinks, l.sender < network.size) ∧
    (∀ nh ∈ nhs v, ∃ b ∈ (rt v).base, b.nonRouting = false ∧
      b.network = Prefix.make nh b.network.len) ∧
    (∀ c ∈ origs v, c.nonRouting = false ∧ ∀ y ∈ UD v.val, y.network = c.network →
      Rib.morePreferred (Rib.mainPreference c) (Rib.mainPreference y) = false → y = c) := by
  have h := (ok_parts hok).2.1 v
  simp only [routerOk, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', Array.any_eq_true',
    decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hidx, hblk⟩, hfwd⟩, hsend⟩, hnh⟩, horig⟩ := h
  refine ⟨hidx, hblk, hfwd, hsend, ?_, ?_⟩
  · intro nh hnh'
    obtain ⟨b, hb, hb'⟩ := hnh nh hnh'
    exact ⟨b, hb, hb'⟩
  · intro c hc
    obtain ⟨hnr, hall⟩ := horig c hc
    refine ⟨hnr, fun y hy hyn hmp => ?_⟩
    rcases hall y hy with h | h
    · simp [hyn, hmp] at h
    · exact h

theorem relayOk_parts (v : Fin network.size) (hv : v.val ≠ e00) :
    ∃ p, (rt v).bgp = some p ∧ (Bgp.ribSettings p).multipath = false ∧
      (rt v).base.all (outsideB blockD ·.network) = true ∧
      ∀ x ∈ UD v.val, x.network = dst → x.bgp.isSome = true ∧ x.nonRouting = false := by
  have h := (ok_parts hok).2.2.1 v hv
  unfold relayOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hp, hbase⟩, hU⟩ := h
  split at hp
  · rename_i p hp'
    refine ⟨p, hp', by simpa using hp, hbase, fun x hx hxn => ?_⟩
    simp only [Array.all_eq_true'] at hU
    have := hU x hx
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.resolve_left (fun h => h hxn)
  · cases hp

omit hok in
theorem edgeOk_parts {u v : Fin network.size} {l : BgpLink} (h : edgeOk u v l = true) :
    l.sender = u.val ∧ l.session.reverse.additionalPaths = false ∧ (∃ p, (rt u).bgp = some p) ∧
    ∀ x ∈ UD u.val, x.network = dst → x.bgp.isSome = true → ∃ e z nh,
      Bgp.exportRoute (rt u).config l.session.reverse x = .ok (some e) ∧
      Bgp.importRoute (rt v).config l.session e = .ok (some z) ∧ z.network = dst ∧
      z.nextHop = .ip nh ∧ nh ∈ nhs v := by
  unfold edgeOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Option.isSome_iff_exists,
    Array.all_eq_true'] at h
  obtain ⟨⟨⟨hs, hap⟩, hp⟩, hU⟩ := h
  refine ⟨hs, hap, hp, fun x hx hxn hxb => ?_⟩
  have := hU x hx
  have hno : ¬ ((x.network != dst || x.bgp.isNone) = true) := by
    simp [hxn, Option.isNone_iff_eq_none, ← Option.isSome_iff_ne_none, hxb]
  simp only [Bool.or_eq_true] at this
  rcases this with h1 | h2
  · exact absurd (by simpa using h1) hno
  · split at h2
    · rename_i e he
      split at h2
      · rename_i z hz
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        obtain ⟨hzn, hnh⟩ := h2
        split at hnh
        · rename_i nh hznh
          exact ⟨e, z, nh, he, hz, hzn, hznh, by simpa using hnh⟩
        · cases hnh
      · cases h2
    · cases h2

theorem edgesOk_parts {e : Edge network.size Idx} (he : e ∈ edges) :
    e.src ≠ e.dst ∧ e.dst.val ≠ e00 ∧ e.prem = .dst ∧ e.own = [.conn] ∧ e.concl = .dst ∧
      ∃ l ∈ (rt e.dst).bgpLinks, edgeOk e.src e.dst l = true := by
  have h := (ok_parts hok).2.2.2.2
  unfold edgesOk at h
  simp only [List.all_eq_true] at h
  have := h e he
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Array.any_eq_true'] at this
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := this
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## The invariant -/

omit hok in
theorem states_val (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states, v.2]

omit hok in
theorem states_inv {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blockD (UD k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · rename_i h
    exact hY ⟨k, h⟩
  · exact ⟨keepsBlock_empty, by simp [AllFwd, RouterState.routes, Every]⟩

/-- An update succeeds and keeps the invariant. -/
theorem update_inv (v : Fin network.size) {Y : Fin network.size → RouterState} {x : Input}
    (hx : x = #[]) (hY : ∀ w, Inv w (Y w)) :
    ∃ st, (rt v).step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st ∧ Inv v st := by
  obtain ⟨hidx, hblk, hfwd, _⟩ := routerOk_parts hok v
  obtain ⟨st, hst, hupd⟩ := update_ok network (ok_parts hok).1 v Y x (by simp [hx])
  replace hst : (rt v).step network.routers (network.states Y) x = .ok st := hst
  refine ⟨st, hst, hupd, ?_, ?_⟩
  · have := step_block (menu := menu) hst hblk
      (by rw [hidx]; exact (states_inv hY v.val).1) (by simp [hx])
      (fun l _ => (states_inv hY l.sender).1) (fun l _ => (states_inv hY l.sender).1)
      (fun l _ => (states_inv hY l.sender).1)
    rwa [hidx] at this
  · exact step_fwd hst hfwd (fun k => (states_inv hY k).2) (by simp [hx])

/-- What the main RIB of an update holds: its base routes resolve the next hops, and it keeps
the router's own routes for the destination. -/
theorem root_conn (v : Fin network.size) {Y : Fin network.size → RouterState} {x : Input}
    (hx : x = #[]) (hY : ∀ w, Inv w (Y w)) : Q v .conn (network.system.update v Y x) := by
  obtain ⟨st, hst, hupd, hinv⟩ := update_inv hok v hx hY
  rw [hupd]
  obtain ⟨_, _, _, _, hnh, horig⟩ := routerOk_parts hok v
  obtain ⟨ospfRes, isisRes, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨fun nh hnh' => ?_, fun c hc => ?_⟩
  · obtain ⟨b, hb, hbnr, hbn⟩ := hnh nh hnh'
    have key : ∃ y ∈ st.main, y.network = b.network := by
      rw [hmain]; exact mainRib_nonempty ⟨b, by simp [Array.mem_append, hb], rfl, hbnr⟩
    obtain ⟨y, hy, hyn⟩ := key
    have hyf : y.nonForwarding = false := hinv.2.tables.1 y hy
    rw [hmain] at hy ⊢
    exact resolvable_mainRib hy hyf b.network.len.isLt (hyn.trans hbn)
  · obtain ⟨hcnr, hcy⟩ := horig c hc
    have hc' := Array.mem_filter.mp hc
    have key : ∃ y ∈ st.main, y.network = c.network ∧
        Rib.morePreferred (Rib.mainPreference c) (Rib.mainPreference y) = false := by
      rw [hmain]
      unfold mainRib
      exact bestBy_least (Array.mem_filter.mpr ⟨by simp [Array.mem_append, hc'.1], by simp [hcnr]⟩)
    obtain ⟨y, hy, hyn, hmp⟩ := key
    have hyU : y ∈ UD v.val := hinv.1.1 y (by simp [Array.mem_append, hy])
      (by show blockD y.network = true; rw [hyn]; exact hc'.2)
    rw [← hcy y hyU hyn hmp]
    exact hy

omit hok in
/-- The parts of `originOk`. -/
theorem originOk_parts (o : Fin network.size) (h : originOk o = true) :
    (rt o).config.exportBgpFromBgpRib = true ∧ ∃ p, (rt o).bgp = some p ∧
    (∀ nm ∈ bgpOrigination (rt o).config p, ∀ pol,
      nm.1.bind (rt o).config.routingPolicies.find? = some pol → ∀ x ∈ UD o.val,
      x.network = dst → ∀ y, Bgp.redistribute (rt o).config p pol nm.2 x = .ok (some y) →
      y.bgp.isSome = true) ∧
    (∃ c ∈ origs o, ∃ nm ∈ bgpOrigination (rt o).config p, ∃ pol,
      nm.1.bind (rt o).config.routingPolicies.find? = some pol ∧ ∃ y,
      Bgp.redistribute (rt o).config p pol nm.2 c = .ok (some y) ∧ y.network = dst) ∧
    (∀ a ∈ UD o.val, a.network = dst → a.bgp.isSome = false → ∀ b ∈ UD o.val,
      b.network = dst → b.bgp.isSome = true →
      ¬ ((Bgp.ribSettings p).localOriginationTieBreaker != .noPreference &&
        (a.bgp.getD {}).originMechanism != (b.bgp.getD {}).originMechanism &&
        (a.bgp.getD {}).isTrackableLocal && (b.bgp.getD {}).isTrackableLocal) = true ∧
      ¬ ((Bgp.ribSettings p).localOriginationTieBreaker != .noPreference &&
        (b.bgp.getD {}).originMechanism != (a.bgp.getD {}).originMechanism &&
        (b.bgp.getD {}).isTrackableLocal && (a.bgp.getD {}).isTrackableLocal) = true ∧
      Bgp.prefCmp a b < 0 ∧ Bgp.prefCmp b a > 0) ∧
    (∀ x ∈ UD o.val, x.network = dst → x.bgp.isSome = true →
      x.bgp.map (·.receivedFrom) = some .self) := by
  unfold originOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hexp, h⟩ := h
  refine ⟨hexp, ?_⟩
  split at h
  · cases h
  · rename_i p hp
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Array.all_eq_true',
      Array.any_eq_true'] at h
    obtain ⟨⟨⟨hA, hB⟩, hC⟩, hD⟩ := h
    refine ⟨p, hp, ?_, ?_, ?_, ?_⟩
    · intro nm hnm pol hpol x hx hxn y hy
      have := hA nm hnm
      simp only [hpol, Array.all_eq_true'] at this
      have := this x hx
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hxn, not_true_eq_false, false_or, hy] at this
      exact this
    · obtain ⟨c, hc, nm, hnm, h⟩ := hB
      split at h
      · rename_i pol hpol
        split at h
        · rename_i y hy
          exact ⟨c, hc, nm, hnm, pol, hpol, y, hy, by simpa using h⟩
        · cases h
      · cases h
    · intro a ha han hab b hb hbn hbb
      have := hC a ha
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, han, not_true_eq_false, false_or, hab,
        Bool.false_eq_true, Array.all_eq_true'] at this
      have := this b hb
      simp only [hbn, not_true_eq_false, false_or,
        Option.isNone_iff_eq_none, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
      rcases this with h1 | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      · simp [h1] at hbb
      · exact ⟨by simpa using h1, by simpa using h2, h3, h4⟩
    · intro x hx hxn hxb
      have := hD x hx
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hxn, not_true_eq_false, false_or,
        Option.isNone_iff_eq_none, beq_iff_eq] at this
      rcases this with h1 | h1
      · simp [h1] at hxb
      · exact h1

omit hok in
/-- The candidates of the BGP RIB include a route from the same source as each locally
originated route that competes. -/
theorem cands_orig {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain input = .ok cands) :
    ∃ originated, Router.collect (bgpOrigination r.config p) (fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | none => pure #[]
        | some pol => Router.collect old.main.toList fun x =>
          return (← Bgp.redistribute r.config p pol mech x).toArray) = .ok originated ∧
      ∀ z ∈ localBest p originated, ∃ y ∈ cands, sourceKey y = sourceKey z := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨originated, horig, fun z hz =>
    evictSameSource_source (Array.mem_append_left _ (Array.mem_append_left _ hz))⟩

/-- **The CB-root at `edge0_0`**: with its connected route in its main RIB, it selects a route
for the destination it originated. -/
theorem root_dst (o : Fin network.size) (ho : originOk o = true) {Y : Fin network.size → RouterState}
    {x : Input} (hx : x = #[]) (hY : ∀ w, Inv w (Y w)) (hconn : Q o .conn (Y o)) :
    Q o .dst (network.system.update o Y x) := by
  obtain ⟨st, hst, hupd, hinv⟩ := update_inv hok o hx hY
  rw [hupd]
  obtain ⟨hidx, hblk, _⟩ := routerOk_parts hok o
  obtain ⟨hexp, p, hp, hA, hB, hC, hD⟩ := originOk_parts o ho
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [hidx, states_val] at hbgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hbest := congrArg Prod.snd hsel
  simp only at hbest
  have hblkB : bgpBlockB network blockD UD menu (rt o) = true := by
    simp only [Network.blockRouterCheck, Bool.and_eq_true] at hblk; exact hblk.2
  have hfits := bgpCandidates_block hp hcands hblkB (by rw [hidx]; exact (hY o).1)
    (by simp [hx]) (fun l _ => (states_inv hY l.sender).1)
  rw [hidx] at hfits
  obtain ⟨originated, horig, hlb⟩ := cands_orig hcands
  obtain ⟨c, hc, ⟨name, mech⟩, hnm, pol, hpol, y, hy, hyn⟩ := hB
  have hcm : c ∈ (Y o).main := hconn.2 c hc
  have hyo : y ∈ originated := by
    obtain ⟨zs, hzs⟩ := collect_each horig hnm
    refine collect_mem horig hnm hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := c) (Array.mem_toList_iff.mpr hcm) (zs := #[y])
      (by simp [hy, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨w, hw, hwn⟩ := localBest_network p hyo
  have hwb : w.bgp.isSome = true := by
    obtain ⟨⟨name', mech'⟩, hnm', zs, hzs, hwz⟩ := mem_collect horig (mem_localBest hw)
    simp only at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hwz
    · rename_i pol' hpol'
      obtain ⟨x', hx', zs', hzs', hwz'⟩ := mem_collect hzs hwz
      have hred := mem_ret_toArray hzs' hwz'
      have hxn : x'.network = dst := (redistribute_network hred).symm.trans (hwn.trans hyn)
      have hxU : x' ∈ UD o.val := (hY o).1.1 x'
        (by simp [Array.mem_append, Array.mem_toList_iff.mp hx'])
        (by show blockD x'.network = true; simp [blockD, hxn])
      exact hA (name', mech') hnm' pol' hpol' x' hxU hxn w hred
  obtain ⟨s, hs, hsk⟩ := hlb w hw
  have hsn : s.network = dst := by
    have := congrArg (·.1) hsk; simp only [sourceKey] at this; rw [this, hwn, hyn]
  have hsb : s.bgp.isSome = true := by
    have := congrArg (fun k => k.2.1.isSome) hsk
    simp only [sourceKey, Option.isSome_map] at this
    rw [this, hwb]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y o).main) (old := (Y o).bgp) hs
  have hbb : b.bgp.isSome = true := by
    refine selectBgp_dominant (p := dst) (S := fun x => x.bgp.isSome = true) ⟨s, hs, hsn, hsb⟩
      ?_ b hb (hbn.trans hsn)
    intro c' hc' hc'n hnS s' hs' hs'n hS' igp arr
    have hc'U := hfits c' hc' (by simp [InBlock, blockD, hc'n])
    have hs'U := hfits s' hs' (by simp [InBlock, blockD, hs'n])
    obtain ⟨h1, h2, h3, h4⟩ := hC c' hc'U hc'n (by simpa using hnS) s' hs'U hs'n hS'
    refine ⟨?_, ?_⟩
    · rw [Bgp.comparePreference_eq_prefCmp _ _ _ _ _ h1 (by omega)]; exact h3
    · rw [Bgp.comparePreference_eq_prefCmp _ _ _ _ _ h2 (by omega)]; exact h4
  rw [← hbest] at hb
  have hbU : b ∈ UD o.val := hinv.1.1 b (by simp [Array.mem_append, hb])
    (by show blockD b.network = true; simp [blockD, hbn, hsn])
  exact ⟨b, hb, hbn.trans hsn, hbb, Or.inr ⟨hexp, hD b hbU (hbn.trans hsn) hbb⟩⟩

/-- **A CB-edge**: once `e.src` selects and exports a route for the destination, and `e.dst`'s
main RIB resolves its next hops, `e.dst` selects a route for the destination that is active. -/
theorem edge_dst (e : Edge network.size Idx) (he : e ∈ edges) {Y : Fin network.size → RouterState}
    {x : Input} (hx : x = #[]) (hY : ∀ w, Inv w (Y w)) (hQu : Q e.src .dst (Y e.src))
    (hQv : Q e.dst .conn (Y e.dst)) : Q e.dst .dst (network.system.update e.dst Y x) := by
  obtain ⟨_, hv, _, _, _, l, hl, hlok⟩ := edgesOk_parts hok he
  obtain ⟨hs, hap, ⟨pu, hpu⟩, hexp⟩ := edgeOk_parts hlok
  obtain ⟨pv, hpv, hmp, hbase, hUv⟩ := relayOk_parts hok e.dst hv
  obtain ⟨r, hr, hrn, hrb, hkeep⟩ := hQu
  have hrU : r ∈ UD e.src.val := (hY e.src).1.1 r (by simp [Array.mem_append, hr])
    (by show blockD r.network = true; simp [blockD, hrn])
  obtain ⟨ex, z, nh, hex, hz, hzn, hznh, hnh⟩ := hexp r hrU hrn hrb
  obtain ⟨st, hst, hupd, hinv⟩ := update_inv hok e.dst hx hY
  rw [hupd]
  obtain ⟨hidx, hblk, _⟩ := routerOk_parts hok e.dst
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  rw [hidx, states_val] at hbgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hpv hbgp
  have hbest := congrArg Prod.snd hsel
  simp only at hbest
  have hk : network.routers[l.sender]? = some (rt e.src) := by
    rw [hs]; exact Array.getElem?_eq_getElem e.src.2
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hxs' := hxs
  rw [hs, states_val] at hxs'
  have hexm : ex ∈ xs := exports_mem' hxs' hpu hap hr hkeep hex
  have hres : resolvedIn (Rib.ofRoutes (Y e.dst).main) z = true := by
    unfold resolvedIn; rw [hznh]; simp [hQv.1 nh hnh]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl (rt e.src) hk xs hxs ex hexm z hz hres
  have hyn : y.network = dst := by
    have := congrArg (·.1) hyk; simp only [sourceKey] at this; rw [this, hzn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings pv)
    (main := Rib.ofRoutes (Y e.dst).main) (old := (Y e.dst).bgp) hy
  rw [← hbest] at hb
  have hbU : b ∈ UD e.dst.val := hinv.1.1 b (by simp [Array.mem_append, hb])
    (by show blockD b.network = true; simp [blockD, hbn, hyn])
  obtain ⟨_, hbnr⟩ := hUv b hbU (hbn.trans hyn)
  obtain ⟨others, hothers, hmain⟩ := step_main_block (menu := menu) hst hblk hbase
    (by rw [hidx, states_val]; exact (hY _).1) (fun l _ => (states_inv hY l.sender).1)
    (fun l _ => (states_inv hY l.sender).1)
  rw [hpv] at hmain
  simp only at hmain
  have hexpo : exposed (Bgp.ribSettings pv) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  rw [hexpo] at hmain
  have key : ∃ y ∈ st.main, y.network = dst := by
    rw [hmain]
    exact mainRib_nonempty
      ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn.trans hyn, hbnr⟩
  obtain ⟨y', hy', hy'n⟩ := key
  have hy'b : y' ∈ st.bgpBest := by
    have h1 := hy'
    rw [hmain] at h1
    rcases Array.mem_append.mp (mem_mainRib h1) with h3 | h3
    · exact absurd (by simp [InBlock, blockD, hy'n]) (hothers y' h3)
    · exact (Array.mem_filter.mp h3).1
  have hy'U : y' ∈ UD e.dst.val := hinv.1.1 y' (by simp [Array.mem_append, hy'])
    (by show blockD y'.network = true; simp [blockD, hy'n])
  refine ⟨y', hy'b, hy'n, (hUv y' hy'U hy'n).1, Or.inl ?_⟩
  rw [hmain] at hy' ⊢
  exact isActive_mainRib hy'

/-! ## The CB-graph -/

omit hok in
theorem mem_roots {o : Fin network.size} {r : Root network.size Idx} (hr : r ∈ roots o) :
    (∃ v, r = { router := v, own := [], concl := .conn }) ∨
      r = { router := o, own := [.conn], concl := .dst } := by
  unfold roots at hr
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton] at hr
  rcases hr with ⟨v, rfl⟩ | rfl
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr rfl

/-- The CB-graph, with `edge0_0` at `o`. -/
def graph (o : Fin network.size) (ho : originOk o = true) :
    SystemCBGraph network.system (Quiet network) Idx ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots o
  edges := edges
  edge_ne e he := (edgesOk_parts hok he).1
  inv_empty _ := ⟨keepsBlock_empty, by simp [AllFwd, RouterState.routes, Every]⟩
  inv_update v Y x hx hY := by
    obtain ⟨st, _, hupd, hinv⟩ := update_inv hok v hx hY
    rw [hupd]; exact hinv
  root_update r hr Y x hx hY hown := by
    rcases mem_roots hr with ⟨v, rfl⟩ | rfl
    · exact root_conn hok v hx hY
    · exact root_dst hok o ho hx hY (hown .conn (by simp))
  edge_update e he Y x hx hY hQ hown := by
    obtain ⟨_, _, hprem, hown', hconcl, _⟩ := edgesOk_parts hok he
    rw [hconcl]
    rw [hprem] at hQ
    exact edge_dst hok e he hx hY hQ (hown .conn (by simp [hown']))

theorem graph_roots (o : Fin network.size) (ho : originOk o = true) :
    (graph hok o ho).roots = roots o := rfl

theorem graph_edges (o : Fin network.size) (ho : originOk o = true) :
    (graph hok o ho).edges = edges := rfl

/-- **The property**, from the checks. -/
theorem reachOfOk :
    network.system.EventuallyStable (Quiet network) network.init (Reach.Requirement network) := by
  obtain ⟨he, ho, hc⟩ := (ok_parts hok).2.2.2.1
  refine (graph hok ⟨e00, he⟩ ho).eventuallyStable (X := network.init)
    (fun v => (graph hok ⟨e00, he⟩ ho).inv_empty v)
    ((List.finRange network.size).map (·, Idx.dst)) ?_ _ ?_
  · intro f hf
    simp only [List.mem_map, List.mem_finRange, true_and] at hf
    obtain ⟨v, rfl⟩ := hf
    unfold connOk at hc
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at hc
    have h2 : (closure (roots ⟨e00, he⟩) edges 8).contains (v, Idx.dst) = true := hc v
    have h3 : (v, Idx.dst) ∈ closure (roots ⟨e00, he⟩) edges 8 := List.contains_iff_mem.mp h2
    rw [graph_roots, graph_edges]
    exact connected_of_mem_closure (R := roots ⟨e00, he⟩) (E := edges) h3
  · intro Y _ hQ i
    obtain ⟨r, hr, hrn, _⟩ := hQ (i, .dst) (by simp)
    exact ⟨r, hr, hrn⟩

end

end FatTree.Irregular.K12.Trial
