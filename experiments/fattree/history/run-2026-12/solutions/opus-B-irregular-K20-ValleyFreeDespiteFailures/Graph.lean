import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph, for any network that passes the checks

For a network `N` and candidate routes `U` with `allChecks N U = true`:

* the invariant of router `v`: its routes for the destination are among `U v` (`KeepsBlock`);
* `Q v .conn`: the addresses of `v`'s BGP neighbors resolve in its main RIB, and its main RIB
  has its base routes for the destination; a CB-root of every router;
* `Q v .reach`: `v` selects a route for the destination, not a connected route, that it keeps
  for export; a CB-root of the origin (given its `.conn`), and a CB-edge over each link whose
  sender sends all its candidates (given the receiver's `.conn`).
-/

namespace FatTree.Irregular.K20.CB

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

variable {N : Network} {U : Nat → Array Route}

/-! ## The checks -/

theorem stepCheck_of (h : allChecks N U = true) : N.stepCheck = true := by
  simp only [allChecks, Bool.and_eq_true] at h; exact h.1

theorem routerCheck_of (h : allChecks N U = true) (v : Fin N.size) : routerCheck N U v = true := by
  simp only [allChecks, Bool.and_eq_true, List.all_eq_true] at h
  exact h.2 v (List.mem_finRange v)

structure RouterFacts (N : Network) (U : Nat → Array Route) (v : Fin N.size) : Prop where
  index : N.routers[v].index = v.val
  block : N.blockRouterCheck blk U menu N.routers[v] = true
  conn : connOkB N v = true
  noSelf : ∀ l ∈ N.routers[v].bgpLinks, l.sender ≠ v.val
  valley : ∀ x ∈ U v, blk x.network = true → valleyFreeB N v x = true
  bgp : ∃ p, N.routers[v].bgp = some p ∧ (Bgp.ribSettings p).multipath = false
  kind : (if isOrigin N v then originCheck N U v else otherCheck N U v) = true

theorem facts (h : allChecks N U = true) (v : Fin N.size) : RouterFacts N U v := by
  have hr := routerCheck_of h v
  simp only [routerCheck, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true', bne_iff_ne, ne_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at hr
  obtain ⟨⟨⟨⟨⟨⟨hidx, hblock⟩, hconn⟩, hself⟩, hvalley⟩, hbgp⟩, hkind⟩ := hr
  refine ⟨hidx, hblock, hconn, hself, ?_, ?_, hkind⟩
  · intro x hx hb
    rcases hvalley x hx with h | h
    · rw [hb] at h; cases h
    · exact h
  · split at hbgp
    · rename_i p hp
      exact ⟨p, hp, by simpa using hbgp⟩
    · cases hbgp

/-! ## States and updates -/

theorem states_val (Y : Fin N.size → RouterState) (v : Fin N.size) : N.states Y v.val = Y v := by
  simp [Network.states]

theorem states_keeps {Y : Fin N.size → RouterState}
    (hY : ∀ w : Fin N.size, KeepsBlock blk (U w) (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

theorem update_step (h : allChecks N U = true) (v : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ st, N.routers[v].step N.routers (N.states Y) #[] = .ok st ∧
      N.system.update v Y #[] = st :=
  update_ok N (stepCheck_of h) v Y #[] (by simp)

theorem keeps_step (h : allChecks N U = true) {v : Fin N.size} {Y : Fin N.size → RouterState}
    (hY : ∀ w : Fin N.size, KeepsBlock blk (U w) (Y w)) {st : RouterState}
    (hst : N.routers[v].step N.routers (N.states Y) #[] = .ok st) : KeepsBlock blk (U v) st := by
  have hf := facts h v
  have := step_block (U := U) (menu := menu) hst hf.block (states_keeps hY _) (by simp)
    (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
  rwa [hf.index] at this

theorem mem_U_of_best {v : Fin N.size} {x : RouterState} (hx : KeepsBlock blk (U v) x) {r : Route}
    (hr : r ∈ x.bgpBest) (hb : blk r.network = true) : r ∈ U v :=
  hx.1 r (by simp [hr]) hb

theorem blk_iff {p : Prefix} : blk p = true ↔ p = dst := by
  simp [blk]

/-! ## The predicates -/

/-- The invariant: router `v`'s routes for the destination are among `U v`. -/
def Inv (U : Nat → Array Route) (v : Fin N.size) (x : RouterState) : Prop :=
  KeepsBlock blk (U v) x

/-- The converged predicates. -/
def Q (N : Network) (v : Fin N.size) : Idx → RouterState → Prop
  | .conn, x => (∀ nh ∈ nhs N v, Bgp.resolvable (Rib.ofRoutes x.main) nh = true) ∧
      ∀ c ∈ needC N v, c ∈ x.main
  | .reach, x => ∃ r ∈ x.bgpBest, r.network = dst ∧ r.protocol ≠ .connected ∧ keepB N v x r = true

/-! ## Verification conditions -/

theorem mem_base {c : Route} {base a b d e f : Array Route} (h : c ∈ base) :
    c ∈ base ++ a ++ b ++ d ++ e ++ f := by
  simp [h]


theorem root_conn (h : allChecks N U = true) (v : Fin N.size) (Y : Fin N.size → RouterState) :
    Q N v .conn (N.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_step h v Y
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hf := facts h v
  constructor
  · intro nh hnh
    have hc := hf.conn
    simp only [connOkB, List.all_eq_true, Array.any_eq_true'] at hc
    obtain ⟨c, hcb, hc⟩ := hc nh hnh
    simp only [zeroRoute, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, hnet⟩ := hc
    rw [hmain]
    exact resolvable_mainRib (mem_mainRib_zero (mem_base hcb) hnr ha hm) hnf c.network.len.isLt
      hnet
  · intro c hc
    simp only [needC, List.mem_filter, Array.mem_toList_iff, zeroRoute, Bool.and_eq_true,
      beq_iff_eq, Bool.not_eq_true'] at hc
    obtain ⟨hcb, _, ⟨⟨ha, hm⟩, hnr⟩, _⟩ := hc
    rw [hmain]
    exact mem_mainRib_zero (mem_base hcb) hnr ha hm

theorem root_reach (h : allChecks N U = true) (v : Fin N.size) (hv : isOrigin N v = true)
    (Y : Fin N.size → RouterState) (hY : ∀ w : Fin N.size, KeepsBlock blk (U w) (Y w))
    (hown : Q N v .conn (Y v)) : Q N v .reach (N.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_step h v Y
  rw [heq]
  have hf := facts h v
  have hkeeps := keeps_step h hY hst
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  rw [hf.index, states_val] at hbgp
  obtain ⟨p, hp, _⟩ := hf.bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hkind := hf.kind
  simp only [hv, ite_true, originCheck, hp, Bool.and_eq_true, Array.isEmpty_iff, List.any_eq_true,
    Array.all_eq_true', Bool.or_eq_true, beq_iff_eq] at hkind
  obtain ⟨⟨hann, hagg, c, hcn, ⟨name, mech⟩, hnm, hred⟩, hU⟩ := hkind
  split at hred
  · rename_i pol hpol
    split at hred
    · rename_i y hy
      obtain ⟨y', hy', hyn⟩ := bgpCandidates_originated hc hnm hpol (hown.2 c hcn) hy
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy'
      have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
          cands).2 := by rw [← hsel]
      have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
      have hbp := bgpCandidates_protocol hc hann hagg b hbc
      rw [← hbest] at hb
      have hbblk : blk b.network = true := by rw [hbn, hyn]; exact hred
      have hbU := mem_U_of_best hkeeps hb hbblk
      refine ⟨b, hb, blk_iff.mp hbblk, hbp, ?_⟩
      rcases hU b hbU with (h1 | h1) | h1
      · rw [hbblk] at h1; cases h1
      · exact absurd h1 hbp
      · simp only [keepB, h1.2, beq_self_eq_true, Bool.and_true, Bool.or_eq_true]
        exact Or.inl h1.1
    · cases hred
  · cases hred

theorem mem_edges {e : Edge N.size Idx} (he : e ∈ edges N U) :
    ∃ v : Fin N.size, isOrigin N v = false ∧ ∃ l ∈ N.routers[v].bgpLinks,
      ∃ hl : l.sender < N.size, l.sender ≠ v.val ∧ linkGood N U v l = true ∧
      e = { src := ⟨l.sender, hl⟩, prem := .reach, dst := v, own := [.conn], concl := .reach } := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and] at he
  obtain ⟨v, hv⟩ := he
  split at hv
  · cases hv
  · rename_i hvo
    simp only [List.mem_filterMap, Array.mem_toList_iff] at hv
    obtain ⟨l, hl, hle⟩ := hv
    simp only [edgeOf] at hle
    split at hle
    · rename_i hs
      split at hle
      · rename_i hg
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hg
        simp only [Option.some.injEq] at hle
        exact ⟨v, by simpa using hvo, l, hl, hs, hg.1, hg.2, hle.symm⟩
      · cases hle
    · cases hle

theorem edge_reach (h : allChecks N U = true) {e : Edge N.size Idx} (he : e ∈ edges N U)
    (Y : Fin N.size → RouterState) (hY : ∀ w : Fin N.size, KeepsBlock blk (U w) (Y w))
    (hsrc : Q N e.src .reach (Y e.src)) (hown : Q N e.dst .conn (Y e.dst)) :
    Q N e.dst .reach (N.system.update e.dst Y #[]) := by
  obtain ⟨v, hvo, l, hl, hls, hne, hgood, rfl⟩ := mem_edges he
  simp only at hsrc hown ⊢
  obtain ⟨st, hst, heq⟩ := update_step h v Y
  rw [heq]
  have hf := facts h v
  have hkeeps := keeps_step h hY hst
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  rw [hf.index, states_val] at hbgp
  obtain ⟨p, hp, hmp⟩ := hf.bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  -- The route the sender selects, and what the link makes of it.
  obtain ⟨r, hr, hrn, hrp, hrk⟩ := hsrc
  have hrblk : blk r.network = true := blk_iff.mpr hrn
  have hrU : r ∈ U l.sender := mem_U_of_best (hY _) hr hrblk
  simp only [linkGood] at hgood
  split at hgood
  · cases hgood
  rename_i k hk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true] at hgood
  obtain ⟨⟨hkb, hap⟩, hall⟩ := hgood
  obtain ⟨pk, hpk⟩ := Option.isSome_iff_exists.mp hkb
  have hkr : N.routers[l.sender] = k := by
    rw [Array.getElem?_eq_some_iff] at hk; obtain ⟨_, hk⟩ := hk; exact hk
  rcases hall r hrU with (h1 | h1) | h1
  · rw [hrblk] at h1; cases h1
  · exact absurd (by simpa using h1) hrp
  split at h1
  · rename_i e' he'
    split at h1
    · rename_i z hz
      obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
      have hxs' : k.exports (Y ⟨l.sender, hls⟩) l.session.reverse = .ok xs := by
        rw [← states_val Y ⟨l.sender, hls⟩]; exact hxs
      have hkeep : (k.config.exportBgpFromBgpRib && (r.bgp.map (·.receivedFrom)) == some .self) = true ∨
          (Rib.ofRoutes (Y ⟨l.sender, hls⟩).main).isActive r = true := by
        simp only [keepB, Bool.or_eq_true] at hrk
        subst hkr
        exact hrk
      have hemem := exports_mem_keep hxs' hpk hap hr hkeep he'
      have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
        simp only [nhOk] at h1
        unfold resolvedIn
        split
        · rename_i nh hnh
          rw [hnh] at h1
          simp only [List.contains_iff_mem] at h1
          simp [hown.1 nh h1]
        · rfl
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs e' hemem z hz hres
      have hyn : y.network = dst := by
        have h1 : y.network = z.network := congrArg Prod.fst hyk
        rw [h1, (Reasoning.importRoute_network hz).1, (Reasoning.exportRoute_network he').1, hrn]
      obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
        (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
      have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
          cands).2 := by rw [← hsel]
      rw [← hbest] at hb
      -- The main RIB has a best path for the destination, which is active.
      have hother := hf.kind
      simp only [hvo, Bool.false_eq_true, ite_false, otherCheck, Bool.and_eq_true,
        Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hother
      obtain ⟨hbase, hU⟩ := hother
      obtain ⟨others, hothers, hmain⟩ := step_main_block (U := U) (menu := menu) hst hf.block
        (Array.all_eq_true'.mpr fun x hx => by simp [outsideB, hbase x hx]) (states_keeps hY _)
        (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
      simp only [hp, exposed, hmp, Bool.not_false, ite_true] at hmain
      have hbblk : blk b.network = true := blk_iff.mpr (hbn.trans hyn)
      have hbU := mem_U_of_best hkeeps hb hbblk
      have hbnr : b.nonRouting = false := by
        rcases hU b hbU with h2 | h2
        · rw [hbblk] at h2; cases h2
        · exact h2.1
      obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
        ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩),
          hbn.trans hyn, hbnr⟩
      have hy'best : y' ∈ st.bgpBest := by
        rcases Array.mem_append.mp (mem_mainRib hy') with h2 | h2
        · exact absurd (blk_iff.mpr hy'n) (hothers y' h2)
        · exact (Array.mem_filter.mp h2).1
      have hy'U := mem_U_of_best hkeeps hy'best (blk_iff.mpr hy'n)
      refine ⟨y', hy'best, hy'n, ?_, ?_⟩
      · rcases hU y' hy'U with h2 | h2
        · rw [blk_iff.mpr hy'n] at h2; cases h2
        · exact h2.2
      · simp only [keepB, Bool.or_eq_true]
        right
        rw [hmain]
        exact isActive_mainRib hy'
    · cases h1
  · cases h1

/-! ## The CB-graph -/

instance (N : Network) : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)

/-- **The CB-graph** of a network that passes the checks. -/
def graph (h : allChecks N U = true) : SystemCBGraph N.system (Quiet N) Idx ({} : RouterState) where
  Inv v x := Inv U v x
  Q v i x := Q N v i x
  roots := roots N
  edges := edges N U
  edge_ne e he := by
    obtain ⟨v, _, l, _, hls, hne, _, rfl⟩ := mem_edges he
    intro heq
    exact hne (congrArg Fin.val heq)
  inv_empty _ := keepsBlock_empty
  inv_update v Y x hx hY := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨st, hst, heq⟩ := update_step h v Y
    show Inv U v (N.system.update v Y #[])
    rw [heq]
    exact keeps_step h hY hst
  root_update r hr Y x hx hY hown := by
    have hx : x = #[] := hx
    subst hx
    simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_filter] at hr
    rcases hr with ⟨v, rfl⟩ | ⟨v, hv, rfl⟩
    · exact root_conn h v Y
    · exact root_reach h v hv Y hY (hown .conn (by simp))
  edge_update e he Y x hx hY hsrc hown := by
    have hx : x = #[] := hx
    subst hx
    obtain ⟨v, _, l, _, hls, _, _, rfl⟩ := mem_edges he
    exact edge_reach h he Y hY hsrc (hown .conn (by simp))

/-! ## The requirement -/

theorem upThenDown_of {l : List Nat} (h : upThenDownB l = true) : UpThenDown l := by
  simp only [upThenDownB, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨k, _, h1, h2⟩ := h
  exact ⟨l.take k, l.drop k, (List.take_append_drop k l).symm, h1, h2⟩

theorem valleyFree_of {v : Fin N.size} {r : Route} (h : valleyFreeB N v r = true) :
    ValleyFree N v r := by
  unfold valleyFreeB at h
  split at h
  · rename_i l hl
    exact ⟨l, hl, upThenDown_of h⟩
  · cases h

theorem requirement (h : allChecks N U = true) (Y : Fin N.size → RouterState)
    (hY : ∀ v : Fin N.size, KeepsBlock blk (U v) (Y v))
    (hQ : ∀ f ∈ targets N, Q N f.1 f.2 (Y f.1)) :
    ValleyFreeDespiteFailures.Requirement N Y := by
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · have hmem : (i, Idx.reach) ∈ targets N := by
      simp only [targets, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        Prod.mk.injEq, and_true]
      exact ⟨i, by simpa [IsEdge] using hi, rfl⟩
    obtain ⟨r, hr, hrn, _⟩ := hQ _ hmem
    exact ⟨r, hr, hrn⟩
  · obtain ⟨hr, hrn⟩ := hr
    have hb : blk r.network = true := blk_iff.mpr hrn
    exact valleyFree_of ((facts h i).valley r (mem_U_of_best (hY i) hr hb) hb)

theorem failed_links (h : allChecks N U = true) (F : List (Fin N.size × Fin N.size))
    (hF : ∀ l ∈ F, Link N l.1 l.2) :
    ∀ x ∈ bothWays N F, x.1 ≠ x.2 ∧ ∃ y ∈ F, sameLink x y = true := by
  intro x hx
  simp only [bothWays, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
  obtain ⟨l, hl, hlj⟩ := hF _ hij
  have hne : i ≠ j := by
    intro heq
    exact (facts h i).noSelf l hl (hlj.trans (congrArg Fin.val heq).symm)
  rcases hx with rfl | rfl
  · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
  · exact ⟨Ne.symm hne, (i, j), hij, by simp [sameLink]⟩

theorem chains_of (hc : chainsCheckWith N (roots N) (edges N U) 9 = true) :
    ∀ f ∈ targets N, chainsOk (roots N) (edges N U) 9 f.1 f.2
      (certWith N (Search.make (roots N) (edges N U)) 9 f) = true := by
  simpa [chainsCheckWith, List.all_eq_true] using hc

/-- **Eventual stability, by the CB-graph**: with any 9 failed links, every edge router
eventually reaches the destination, along valley-free paths only. -/
theorem stable (h : allChecks N U = true)
    (hc : chainsCheckWith N (roots N) (edges N U) 9 = true)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2) (hk : F.length ≤ 9) :
    N.system.EventuallyStableExcept (bothWays N F) (Quiet N) N.init
      (ValleyFreeDespiteFailures.Requirement N) :=
  (graph h).eventuallyStable_chains (X := N.init) (fun _ => keepsBlock_empty) (targets N) 9
    (certWith N (Search.make (roots N) (edges N U)) 9) (chains_of hc) _
    (fun Y hY hQ => requirement h Y hY hQ) (bothWays N F) F hk (failed_links h F hF)

end FatTree.Irregular.K20.CB
