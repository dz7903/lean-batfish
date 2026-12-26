import experiments.fattree.runs.trial.Steps

/-!
# One router's update in the fat trees

Checks on a router (`routerOkG`) under which its update has a simple shape: no OSPF, IS-IS,
static or generated routes; one BGP process without multipath, announcements or aggregates;
connected routes for the addresses of its BGP neighbors.
-/

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning LeanBatfish.Policy

/-- A forwarding connected route of distance 0 for a prefix containing `ip`, and no
non-forwarding base route for that prefix. -/
def connB (r : Router) (ip : Ip) : Bool :=
  r.base.any fun b => !b.nonRouting && b.admin == 0 && b.network == Prefix.make ip b.network.len &&
    r.base.all fun y => y.network != b.network || !y.nonForwarding

def routerOkG (i : Nat) (r : Router) : Bool :=
  r.index == i && r.ospf.isNone && r.isis.isNone && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty && r.announcements.isEmpty && r.config.keepsAdmin &&
  r.externalPeers.isEmpty &&
  (match r.bgp with
   | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
   | none => false) &&
  r.bgpLinks.all fun l =>
    decide (1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) &&
      connB r l.session.remoteIp

structure RouterG (i : Nat) (r : Router) : Prop where
  index : r.index = i
  ospf : r.ospf = none
  isis : r.isis = none
  stat : r.conditionalStatics = #[]
  gen : r.vrf.generatedRoutes = #[]
  ann : r.announcements = #[]
  admin : r.config.keepsAdmin = true
  ext : r.externalPeers = #[]
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false
  links : ∀ l ∈ r.bgpLinks,
    1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session) ∧
      connB r l.session.remoteIp = true

theorem RouterG.of {i : Nat} {r : Router} (h : routerOkG i r = true) : RouterG i r := by
  simp only [routerOkG, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Array.isEmpty_iff, Array.all_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10⟩
  split at h9
  · rename_i p hp
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at h9
    exact ⟨p, hp, h9.1, h9.2⟩
  · cases h9

/-- The shape of an update. -/
theorem step_shape {net : Array Router} {r : Router} {i : Nat} (hg : RouterG i r)
    {X : Nat → RouterState} {input : Input} {st : RouterState}
    (h : r.step net X input = .ok st) :
    ∃ p cands, r.bgp = some p ∧ p.aggregates = #[] ∧
      r.bgpCandidates net p X (X r.index) (Rib.ofRoutes (X r.index).main) input = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main)
        (X r.index).bgp cands).2 ∧
      st.main = mainRib (r.base ++ st.bgpBest.filter (!·.nonRouting)) := by
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ :=
    step_parts h
  obtain ⟨p, hp, hagg, hmp⟩ := hg.bgp
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨p, cands, hp, hagg, hc, congrArg Prod.snd hres, ?_⟩
  have ho : ospfRes.2.2.2.2 = #[] := by
    unfold Router.ospfStep at hospf
    simp [hg.ospf, pure, Except.pure] at hospf
    subst hospf; rfl
  have hi : isisRes.2.2 = #[] := by
    unfold Router.isisStep at hisis
    simp [hg.isis, pure, Except.pure] at hisis
    subst hisis; rfl
  have hs : stat = #[] := by
    unfold Router.activeStatics at hstat
    simp [hg.stat, Router.collect, pure, Except.pure] at hstat
    exact hstat
  have hgn : gens = #[] := by
    unfold Router.generated at hgens
    simp [hg.gen, pure, Except.pure] at hgens
    exact hgens
  rw [hmain, ho, hi, hs, hgn, hp]
  simp only [Array.append_empty]
  unfold exposed
  simp [hmp]

/-- After an update, the next hop of every BGP neighbor resolves. -/
theorem conn_after {net : Array Router} {r : Router} {i : Nat} (hg : RouterG i r)
    {X : Nat → RouterState} {input : Input} {st : RouterState}
    (h : r.step net X input = .ok st) :
    ∀ l ∈ r.bgpLinks, Bgp.resolvable (Rib.ofRoutes st.main) l.session.remoteIp = true := by
  obtain ⟨p, cands, hp, hagg, hc, hbest, hmain⟩ := step_shape hg h
  intro l hl
  obtain ⟨_, hconn⟩ := hg.links l hl
  unfold connB at hconn
  simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at hconn
  obtain ⟨b, hb, ⟨⟨⟨hbnr, hbadm⟩, hbnet⟩, hball⟩⟩ := hconn
  have hoff : ∃ x ∈ r.base ++ st.bgpBest.filter (!·.nonRouting), x.network = b.network ∧
      x.nonRouting = false := ⟨b, Array.mem_append_left _ hb, rfl, hbnr⟩
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty hoff
  have hmin := mainRib_min hy b (Array.mem_append_left _ hb) hyn.symm hbnr
  have hy0 : y.admin = 0 := by omega
  have hyf : y.nonForwarding = false := by
    rcases Array.mem_append.mp (mem_mainRib hy) with hyb | hyf
    · rcases hball y hyb with h1 | h1
      · exact absurd hyn h1
      · exact h1
    · exfalso
      obtain ⟨hyb, hynr⟩ := Array.mem_filter.mp hyf
      have hyc : y ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hyb))
      have := bgpCandidates_admin hc hg.admin hg.ann hagg (m := 1)
        (by intro e he; rw [hg.ext] at he; simp at he) (fun l hl => (hg.links l hl).1) y hyc
        (by simpa using hynr)
      omega
  rw [hmain]
  exact resolvable_mainRib hy hyf b.network.len.isLt (by rw [hyn]; exact hbnet)

/-- A candidate for `d` gives a best path for `d`. -/
theorem best_of_cand {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route} {c : Route}
    (hc : c ∈ cands) : ∃ b ∈ (selectBgp st main old cands).2, b.network = c.network :=
  selectBgp_nonempty hc

end Trial
