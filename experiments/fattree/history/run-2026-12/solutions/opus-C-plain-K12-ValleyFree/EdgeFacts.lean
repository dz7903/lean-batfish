import experiments.fattree.runs.trial.CBBase

/-! # Facts for the CB-edges: configuration checks and lemmas about one router's sends -/

namespace FatTree.Plain.K12.Proof

set_option maxRecDepth 100000

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-- The configuration facts of router `r` (index `i`) the CB-edges use: each neighbor's address
is on a connected subnet; neighbors have distinct addresses; no multipath; no link to itself. -/
def edgeFactsOf (r : Router) (i : Nat) : Bool :=
  (r.bgpLinks.all fun l => r.base.any fun c =>
    c.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ && !c.nonForwarding &&
      !c.nonRouting && c.admin == 0 && c.metric == 0) &&
  (r.bgpLinks.all fun l1 => r.bgpLinks.all fun l2 =>
    l1.sender == l2.sender || l1.session.remoteIp != l2.session.remoteIp) &&
  (r.bgpLinks.all fun l => l.sender != i) &&
  (match r.bgp with
    | some p => !(Bgp.ribSettings p).multipath
    | none => false)

def edgeFacts : Bool :=
  (List.range network.size).all fun i =>
    if h : i < network.size then edgeFactsOf (network.routers[i]'h) i else false

theorem edgeFacts_ok : edgeFacts = true := by native_decide

theorem edge_facts (i : Fin network.size) : edgeFactsOf (network.routers[i.val]'i.isLt) i.val = true := by
  have := List.all_eq_true.mp edgeFacts_ok i (List.mem_range.mpr i.isLt)
  rw [dif_pos i.isLt] at this
  exact this

/-- A router sends, over a session without add-path, the export of each best path it keeps:
active in its main RIB, or (as Cisco-style routers do) one it originated. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ (r.bgp.map (·.receivedFrom)) = some .self)) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · rcases hkeep with hact | ⟨hc, hself⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [hc, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

/-- A neighbor's address resolves in a main RIB that holds the connected routes. -/
theorem resolvable_of_conn (v : Fin network.size) {X : RouterState} (hX : ConnQ v X)
    {l : BgpLink} (hl : l ∈ (network.routers[v.val]'v.isLt).bgpLinks) :
    Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true := by
  have hf := edge_facts v
  unfold edgeFactsOf at hf
  simp only [Bool.and_eq_true] at hf
  have := Array.all_eq_true'.mp hf.1.1.1 l hl
  obtain ⟨c, hc, hcc⟩ := Array.any_eq_true'.mp this
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcc
  obtain ⟨⟨⟨⟨hn, hf'⟩, hnr⟩, ha⟩, hm⟩ := hcc
  obtain ⟨_, hact⟩ := hX c hc hnr ha hm
  unfold Bgp.resolvable
  have h := lpm_nonempty (by decide : 31 < 33) (rib := Rib.ofRoutes X.main) (r := c)
    (by
      unfold Rib.isActive at hact
      rw [← hn]
      exact Array.contains_iff_mem.mp hact) hf'
  simp [h]

end FatTree.Plain.K12.Proof
