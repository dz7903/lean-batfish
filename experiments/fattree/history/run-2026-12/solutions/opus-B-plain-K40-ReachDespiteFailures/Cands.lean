import experiments.fattree.runs.trial.Facts

/-!
# The invariant, and what a router's BGP candidates are
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model Reasoning

/-- A route for the destination at router `i`: its AS path walks down the distances to the
origin and is at least as long as the distance of `i`; it has no communities and MED 0. -/
def DstOk (N : Network) (i : Nat) (y : Route) : Prop :=
  ∃ a, y.bgp = some a ∧ GoodL a.asPath.toList ∧ dR N i ≤ a.asPath.size ∧ a.communities = {} ∧
    y.metric = 0

/-- A best path of router `i`. -/
def BestOk (N : Network) (i : Nat) (y : Route) : Prop :=
  y.bgp.isSome = true ∧ y.generated = false ∧ (y.network = dst → DstOk N i y)

/-- The routes router `i` is configured with. -/
def baseOf (N : Network) (i : Nat) : Array Route := (N.routers[i]?.map (·.base)).getD #[]

/-- The invariant of router `i`. -/
def InvN (N : Network) (i : Nat) (s : RouterState) : Prop :=
  AllFwd s ∧ (∀ y ∈ s.bgpBest, BestOk N i y) ∧ (∀ y ∈ s.main, y.isBgpRoute = false → y ∈ baseOf N i)

theorem invN_empty (N : Network) (i : Nat) : InvN N i {} := by
  refine ⟨?_, by simp, by simp⟩
  simp [AllFwd, RouterState.routes, Every]

/-- A candidate learned from a neighbor. -/
def Learned (N : Network) (i : Nat) (X : Nat → RouterState) (y : Route) : Prop :=
  ∃ r ∈ N.routers[i]?, ∃ l ∈ r.bgpLinks, ∃ x ∈ (X l.sender).bgpBest, ∃ a, x.bgp = some a ∧
    BestOk N l.sender x ∧ Hop l.session.reverse l.session x a y

/-- What a candidate of router `i` is. -/
def CandOk (N : Network) (org i : Nat) (X : Nat → RouterState) (y : Route) : Prop :=
  y.bgp.isSome = true ∧ y.generated = false ∧
  (y.network = dst →
    (i = org ∧ y.nonRouting = true ∧ (y.bgp.map (·.asPath)) = some #[] ∧
      (y.bgp.map (·.communities)) = some {} ∧ y.metric = 0 ∧
      (y.bgp.map (·.receivedFrom)) = some .self) ∨
    (i ≠ org ∧ Learned N i X y))

theorem redOk {org i : Nat} {y : Route} (h : redOkB org i y = true) :
    y.bgp.isSome = true ∧ y.generated = false ∧ (y.network = dst →
      i = org ∧ (y.bgp.map (·.asPath)) = some #[] ∧
      (y.bgp.map (·.communities)) = some {} ∧ y.metric = 0 ∧
      (y.bgp.map (·.receivedFrom)) = some .self) := by
  simp only [redOkB, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun hn => ?_⟩
  rcases h3 with h3 | h3
  · exact absurd hn h3
  · obtain ⟨⟨⟨⟨h4, h5⟩, h6⟩, h7⟩, h8⟩ := h3
    exact ⟨h4, h5, h6, h7, h8⟩

theorem containsAs_cons (s : AsSet) (p : AsPath) (b : Nat) :
    Bgp.AsPath.containsAs (#[s] ++ p) b = Bgp.AsPath.containsAs (s :: p.toList).toArray b := by
  simp [Bgp.AsPath.containsAs]

/-- The candidates of router `i`'s BGP RIB, when every router is within the invariant. -/
theorem cands_ok {N : Network} {org : Nat} {cdst : Route} (hc : netCheck N org cdst = true)
    {i : Nat} (hi : i < N.size) {X : Nat → RouterState} (hX : ∀ k, InvN N k (X k))
    {p : BgpProcess} (hp : N.routers[i].bgp = some p) {oldMain : Rib} {cands : Array Route}
    (h : N.routers[i].bgpCandidates N.routers p X (X i) oldMain #[] = .ok cands) :
    ∀ y ∈ cands, CandOk N org i X y := by
  obtain ⟨_, ⟨ro, hof⟩, hrf⟩ := check_parts hc
  have hf := hrf i hi
  obtain ⟨p', hp', hagg, _, _, hred⟩ := hf.bgp
  rw [hp] at hp'; cases hp'
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, hannd, h⟩ := bind_ok h
  obtain ⟨received, hrecv, h⟩ := bind_ok h
  obtain ⟨external, hextl, h⟩ := bind_ok h
  obtain ⟨aggs, haggs, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  intro y hy
  have hy := mem_evictSameSource hy
  simp only [Array.mem_append] at hy
  rcases hy with (hy | hy) | hy
  · -- Originated by redistribution of a route of the old main RIB.
    obtain ⟨⟨name, mech⟩, hnm, zs, hzs, hy⟩ := mem_collect horig (mem_localBest hy)
    simp only [] at hzs
    split at hzs
    · simp [pure, Except.pure] at hzs; subst hzs; simp at hy
    · rename_i pol hpol
      obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
      have hred' := mem_ret_toArray hws hy
      have hx := Array.mem_toList_iff.mp hx
      by_cases hxb : x.isBgpRoute = true
      · rw [redistribute_bgpRoute hxb] at hred'; cases hred'
      · have hxbase : x ∈ N.routers[i].base := by
          have := (hX i).2.2 x hx (by simpa using hxb)
          simpa [baseOf, Array.getElem?_eq_getElem hi] using this
        have hnm' : (name, mech) ∈ bgpOrigination N.routers[i].config p := hnm
        obtain ⟨h1, h2, h3⟩ := redOk (hred (name, mech) hnm' pol hpol x hxbase y hred')
        refine ⟨h1, h2, fun hn => Or.inl ?_⟩
        obtain ⟨h4, h5, h6, h7, h8⟩ := h3 hn
        exact ⟨h4, redistribute_nonRouting hred', h5, h6, h7, h8⟩
  · have hy := (Array.mem_filter.mp hy).1
    simp only [Array.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · obtain ⟨a, ha, _⟩ := mem_collect hannd hy
      rw [hf.ann] at ha; simp at ha
    · obtain ⟨l, hl, zs, hzs, hy⟩ := mem_collect hrecv hy
      have hl := Array.mem_toList_iff.mp hl
      obtain ⟨⟨k, hlf⟩, _, _⟩ := hf.links l hl
      simp only [hlf.sender, bind, Except.bind] at hzs
      split at hzs
      · cases hzs
      · rename_i xs hxs
        obtain ⟨x, hx, ws, hws, hy⟩ := mem_collect hzs hy
        have himp := mem_ret_toArray hws hy
        have hx := Array.mem_toList_iff.mp hx
        obtain ⟨r, hr, hexp⟩ := exports_from hxs hlf.krib (by simp [Bgp.Session.reverse, hlf.ebgp])
          hlf.gen hx
        obtain ⟨pre, hpre, hxpre⟩ := exportRoute_inv hlf.trivial hexp
        obtain ⟨a, hra, rfl⟩ := preExport_inv (by simp [Bgp.Session.reverse, hlf.ebgp]) hpre
        obtain ⟨b, ip, hxb, hcont, hip, hyimp⟩ := importRoute_inv hlf.ebgp hlf.noImport himp
        have hop := hop_of (by simp [Bgp.Session.reverse, hlf.ebgp]) hlf.sc hlf.se hxpre hxb hip hyimp
        have hbest := (hX l.sender).2.1 r hr
        refine ⟨by simp [hop.bgp], by rw [hop.generated]; exact hbest.2.1, fun hn => Or.inr ⟨?_, ?_⟩⟩
        · -- The origin refuses routes for the destination: their paths contain its AS.
          intro hio
          subst hio
          have hrn : r.network = dst := by rw [← hop.network]; exact hn
          obtain ⟨a', ha', hgood, hlen, _, _⟩ := hbest.2.2 hrn
          rw [hra] at ha'; cases ha'
          have hbp : b.asPath = #[AsSet.single l.session.remoteAs] ++ a.asPath := by
            rw [hxpre] at hxb
            simp [Bgp.postExport, preOut, Bgp.Session.reverse, hlf.ebgp, hra] at hxb
            rw [← hxb]
          have hgood' : GoodL (AsSet.single l.session.remoteAs :: a.asPath.toList) := by
            refine goodL_cons_single ?_ ?_ hgood
            · rw [hlf.remoteAs]; simpa [dR] using hlen
            · intro hnil
              have : dR N l.sender = 0 := by
                have : a.asPath.size = 0 := by simpa using congrArg List.length hnil
                omega
              rw [hlf.remoteAs]; exact dAs_eq_zero this
          have := containsAs_origin (by simp) hgood'
          rw [hbp, hlf.localAs, hof.as, containsAs_cons, this] at hcont
          cases hcont
        · exact ⟨N.routers[i], by simp [Array.getElem?_eq_getElem hi], l, hl, r, hr, a, hra, hbest,
            hop⟩
    · obtain ⟨a, ha, _⟩ := mem_collect hextl hy
      simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network haggs y hy
    rw [hagg] at ha; simp at ha

end FatTree.Trial
