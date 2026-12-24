import experiments.fattree.runs.trial.Step

/-! What a router selects for the destination. -/

namespace FatTree.Plain.K20.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning
attribute [local irreducible] FatTree.Plain.K20.network
set_option linter.unusedSimpArgs false

/-- A router selects a route for the destination, and all it selects have the shortest
length. -/
def Best (i : Nat) (x : RouterState) : Prop :=
  (∃ y ∈ x.bgpBest, y.network = FatTree.dst) ∧
  ∀ y ∈ x.bgpBest, y.network = FatTree.dst → y.asPath.length = D i ∧ ∃ a, y.bgp = some a ∧ a.communities = {}

theorem walk_noconf : ∀ {p : List AsSet} {i : Nat}, Walk i p → ∀ s ∈ p, s.confederation = false
  | [], _, _, _, hs => absurd hs List.not_mem_nil
  | s0 :: rest, _, ⟨l, _, hs0, hw⟩, s, hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · unfold segAs at hs0; split at hs0
      · rename_i h1 h2; exact h2
      · cases hs0
    · exact walk_noconf hw s hs

theorem length_of_walk {p : AsPath} {i : Nat} (h : Walk i p.toList) : p.length = p.size := by
  unfold AsPath.length
  rw [Array.filter_eq_self.mpr]
  intro s hs
  simp [walk_noconf h s (Array.mem_toList_iff.mpr hs)]

theorem walk_mem : ∀ {p : List AsSet} {k : Nat}, k < 500 → Walk k p → ∀ s ∈ p,
    ∃ m, m < 500 ∧ segAs s = some (asnOf m) ∧ D m < p.length
  | [], _, _, _, _, hs => absurd hs List.not_mem_nil
  | s0 :: rest, k, hk, ⟨l, hl, hs0, hw⟩, s, hs => by
    have lf := linkFacts hk hl
    rcases List.mem_cons.mp hs with rfl | hs
    · refine ⟨l.sender, lf.sender, hs0, ?_⟩
      have := walk_len rest l.sender lf.sender hw
      simp only [List.length_cons]; omega
    · obtain ⟨m, hm, hsm, hd⟩ := walk_mem lf.sender hw s hs
      exact ⟨m, hm, hsm, by simp only [List.length_cons]; omega⟩

theorem contains_seg {s : AsSet} {a b : Nat} (h : segAs s = some a) :
    Bgp.AsSet.contains s b = (b == a) := by
  unfold segAs at h; split at h
  · rename_i a' h1 h2
    simp only [Option.some.injEq] at h; subst h
    unfold Bgp.AsSet.contains
    have : s.asns = #[a'] := Array.toList_inj.mp (by simp [h1])
    rw [this]; simp [Array.contains]
  · cases h

/-- The path a router learns from a parent does not contain its own AS. -/
theorem not_contains {i : Nat} (hi : i < 500) {l : BgpLink} (hl : l ∈ (rt i).bgpLinks)
    (hpar : D l.sender + 1 = D i) {x : Route} (hw : Walk l.sender x.asPath.toList)
    (hlen : x.asPath.length = D l.sender) :
    Bgp.AsPath.containsAs (#[AsSet.single (asnOf l.sender)] ++ x.asPath) (asnOf i) = false := by
  have lf := linkFacts hi hl
  cases hc : Bgp.AsPath.containsAs (#[AsSet.single (asnOf l.sender)] ++ x.asPath) (asnOf i)
  · rfl
  exfalso
  unfold Bgp.AsPath.containsAs at hc
  obtain ⟨s, hs, hcs⟩ := Array.any_eq_true'.mp hc
  rcases Array.mem_append.mp hs with hs | hs
  · simp only [List.mem_toArray, List.mem_singleton, Array.mem_toArray] at hs
    subst hs
    rw [contains_seg (segAs_single _)] at hcs
    have := asn_inj hi lf.sender (beq_iff_eq.mp hcs)
    rw [← this] at hpar; omega
  · obtain ⟨m, hm, hsm, hd⟩ := walk_mem lf.sender hw s (Array.mem_toList_iff.mpr hs)
    rw [contains_seg hsm] at hcs
    have := asn_inj hi hm (beq_iff_eq.mp hcs)
    subst this
    rw [Array.length_toList, ← length_of_walk hw, hlen] at hd
    omega

theorem cand_learned {i : Nat} (hi : i < 500) (hne : i ≠ e0) {p : BgpProcess} (hp : (rt i).bgp = some p)
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {cands : Array Route}
    (h : (rt i).bgpCandidates network.routers p X old oldMain #[] = .ok cands) {c : Route}
    (hc : c ∈ cands) (hcd : c.network = FatTree.dst) :
    ∃ l ∈ (rt i).bgpLinks, ∃ x ∈ (X l.sender).bgpBest, x.network = FatTree.dst ∧ LearnedFrom i l x c := by
  rcases cand_dst hi hp h hc hcd with ⟨he, _⟩ | ⟨l, hl, xs, hxs, x, hx, hz⟩
  · exact absurd he hne
  · have lf := linkFacts hi hl
    obtain ⟨x', hx', hexp⟩ := exports_from hxs lf.addp lf.krib lf.gen hx
    have hlearn := learned_of hi hl hexp hz
    exact ⟨l, hl, x', hx', by rw [← hlearn.network]; exact hcd, hlearn⟩

theorem prefCmp_lt {c s : Route} {bc bs : BgpAttrs} (hc : c.bgp = some bc) (hs : s.bgp = some bs)
    (h1 : bc.weight = 0) (h2 : bs.weight = 0) (h3 : bc.localPreference = BgpAttrs.defaultLocalPreference)
    (h4 : bs.localPreference = BgpAttrs.defaultLocalPreference)
    (hpc : c.protocol = .bgp) (hps : s.protocol = .bgp) (hlt : bs.asPath.length < bc.asPath.length) :
    Bgp.prefCmp c s < 0 ∧ Bgp.prefCmp s c > 0 := by
  have hne : ¬ bc.asPath.length < bs.asPath.length := by omega
  constructor
  · simp [Bgp.prefCmp, hc, hs, h1, h2, h3, h4, hpc, hps, Bgp.cmpHigher, Bgp.cmpLower, hlt, hne]
  · simp [Bgp.prefCmp, hc, hs, h1, h2, h3, h4, hpc, hps, Bgp.cmpHigher, Bgp.cmpLower, hlt, hne]

def BestArr (i : Nat) (B : Array Route) : Prop :=
  (∃ y ∈ B, y.network = FatTree.dst) ∧
  ∀ y ∈ B, y.network = FatTree.dst → y.asPath.length = D i ∧ ∃ a, y.bgp = some a ∧ a.communities = {}

theorem learned_len {i : Nat} (hi : i < 500) {l : BgpLink} (hl : l ∈ (rt i).bgpLinks) {x z : Route}
    (h : LearnedFrom i l x z) (hw : Walk i z.asPath.toList) : D i ≤ z.asPath.length := by
  rw [length_of_walk hw]
  have := walk_len _ i hi hw
  simpa using this

/-- **Selection away from `e0`**: given a candidate of the shortest length, the router selects
only such candidates. -/
theorem sel_nonE0 {i : Nat} (hi : i < 500) (hne : i ≠ e0) {p : BgpProcess} (hp : (rt i).bgp = some p)
    {X : Nat → RouterState} (hX : ∀ k, Inv k (X k)) {old : RouterState} {oldMain : Rib}
    {cands : Array Route}
    (h : (rt i).bgpCandidates network.routers p X old oldMain #[] = .ok cands)
    (hS : ∃ s ∈ cands, s.network = FatTree.dst ∧ s.asPath.length = D i) :
    BestArr i (selectBgp (Bgp.ribSettings p) oldMain old.bgp cands).2 := by
  obtain ⟨s0, hs0, hs0d, _⟩ := hS
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p) (main := oldMain) (old := old.bgp) hs0
    exact ⟨b, hb, by rw [hbn, hs0d]⟩
  · intro y hy hyd
    have hyc : y ∈ cands := mem_selectBgp (Or.inr hy)
    refine ⟨?_, ?_⟩
    · refine selectBgp_dominant (S := fun y => y.asPath.length = D i) ⟨s0, hs0, hs0d, by assumption⟩ ?_ y hy hyd
      intro c hc hcd hcs s hs hsd hss igp arr
      obtain ⟨lc, hlc, xc, _, _, hLc⟩ := cand_learned hi hne hp h hc hcd
      obtain ⟨ls, hls, xs, _, _, hLs⟩ := cand_learned hi hne hp h hs hsd
      obtain ⟨bc, hbc, wc, lpc, mc, _⟩ := hLc.bgp
      obtain ⟨bs, hbs, ws, lps, ms, _⟩ := hLs.bgp
      have hlen := learned_len hi hlc hLc (cand_walk hi hp hX h hc hcd)
      have hlt : bs.asPath.length < bc.asPath.length := by
        rw [← asPath_of_bgp hbc, ← asPath_of_bgp hbs]
        have hcs2 : ¬ c.asPath.length = D i := hcs
        have hss2 : s.asPath.length = D i := hss
        omega
      obtain ⟨p1, p2⟩ := prefCmp_lt hbc hbs wc ws lpc lps hLc.protocol hLs.protocol hlt
      exact Bgp.beats_of_prefCmp _ (by simp [hbs, ms, BgpAttrs.isTrackableLocal])
        (by simp [hbc, mc, BgpAttrs.isTrackableLocal]) p1 p2 igp arr
    · obtain ⟨l, hl, x, _, _, hL⟩ := cand_learned hi hne hp h hyc hyd
      obtain ⟨b, hb, _, _, _, _, _, _, hcm, _⟩ := hL.bgp
      exact ⟨b, hb, hcm⟩

/-- **Selection at `e0`**: it selects its own route, with an empty path. -/
theorem sel_e0 {p : BgpProcess} (hp : (rt e0).bgp = some p)
    {X : Nat → RouterState} (hX : ∀ k, Inv k (X k)) {old : RouterState} {oldMain : Rib}
    {cands : Array Route}
    (h : (rt e0).bgpCandidates network.routers p X old oldMain #[] = .ok cands)
    (hS : ∃ s ∈ cands, s.network = FatTree.dst) :
    BestArr e0 (selectBgp (Bgp.ribSettings p) oldMain old.bgp cands).2 := by
  obtain ⟨s0, hs0, hs0d⟩ := hS
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p) (main := oldMain) (old := old.bgp) hs0
    exact ⟨b, hb, by rw [hbn, hs0d]⟩
  · intro y hy hyd
    have hyc : y ∈ cands := mem_selectBgp (Or.inr hy)
    rcases cand_dst e0_lt hp h hyc hyd with ⟨_, hpath, hsome, hcm⟩ | ⟨l, hl, xs, hxs, x, hx, hz⟩
    · refine ⟨by rw [hpath, D_e0]; rfl, ?_⟩
      cases hb : y.bgp with
      | none => rw [hb] at hsome; cases hsome
      | some a => exact ⟨a, rfl, by simpa [Route.communities, hb] using hcm⟩
    · exfalso
      have lf := linkFacts e0_lt hl
      obtain ⟨x', hx', hexp⟩ := exports_from hxs lf.addp lf.krib lf.gen hx
      have hL := learned_of e0_lt hl hexp hz
      obtain ⟨b, hb, _, _, _, _, hpath, hnc, _⟩ := hL.bgp
      have hw := cand_walk e0_lt hp hX h hyc hyd
      rw [asPath_of_bgp hb] at hw
      obtain ⟨s, hs, hseg⟩ := walk_e0 _ _ hw (by rw [hpath]; simp)
      have : Bgp.AsPath.containsAs b.asPath (asnOf e0) = true := by
        unfold Bgp.AsPath.containsAs
        exact Array.any_eq_true'.mpr ⟨s, Array.mem_toList_iff.mp hs, by rw [contains_seg hseg]; simp⟩
      rw [hnc] at this; cases this

end FatTree.Plain.K20.Sol
