import experiments.fattree.runs.trial.Inv

/-!
# What one update does, on this network

The main RIB an update builds is the selection among the router's connected routes and its
best BGP paths (no static, generated, OSPF or IS-IS routes); its connected routes are all in it;
a neighbor's address on a link resolves in it; and a router sends the export of each best path
that is active in its main RIB or that it originated.
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-- A routing route of distance 0 and metric 0 is in the main RIB. -/
theorem mem_mainRib_of_zero {rs : Array Route} {b : Route} (hb : b ∈ rs) (hnr : b.nonRouting = false)
    (ha : b.admin = 0) (hm : b.metric = 0) : b ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hb, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- The main RIB after an update. -/
theorem step_main (v : Fin network.size) {X : Nat → RouterState} {st : RouterState}
    (hst : network.routers[v].step network.routers X #[] = .ok st) :
    ∃ rs, st.main = mainRib rs ∧ (∀ b ∈ network.routers[v].base, b ∈ rs) ∧
      (∀ b ∈ st.bgpBest, b.nonRouting = false → b ∈ rs) ∧
      (∀ y ∈ rs, y ∈ network.routers[v].base ∨ y ∈ st.bgpBest) := by
  obtain ⟨-, hstat, hgen, hospf, hisis, -, -, -, -, -, -, -, ⟨p, hp, -, hmp⟩, -⟩ := shape v
  simp only [Fin.getElem_fin] at hstat hgen hospf hisis hp hst ⊢
  obtain ⟨ospfRes, isisRes, stat, gens, hospfS, hisisS, -, hstatS, hgensS, -, -, hmain⟩ :=
    step_parts hst
  have hs : stat = #[] := by
    unfold Router.activeStatics at hstatS
    rw [hstat] at hstatS
    simp [Router.collect, pure, Except.pure] at hstatS
    exact hstatS
  have hg : gens = #[] := by
    unfold Router.generated at hgensS
    rw [hgen] at hgensS
    simp [pure, Except.pure] at hgensS
    exact hgensS
  have ho : ospfRes.2.2.2.2 = #[] := by
    unfold Router.ospfStep at hospfS
    rw [hospf] at hospfS
    simp [pure, Except.pure] at hospfS
    rw [← hospfS]
  have hi : isisRes.2.2 = #[] := by
    unfold Router.isisStep at hisisS
    rw [hisis] at hisisS
    simp [pure, Except.pure] at hisisS
    rw [← hisisS]
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmp]
  rw [hs, hg, ho, hi, hp] at hmain
  simp only [hexp] at hmain
  refine ⟨_, hmain, fun b hb => by simp [hb], fun b hb hnr => by simp [hb, hnr], fun y hy => ?_⟩
  simp only [Array.append_empty, Array.mem_append, Array.mem_filter] at hy
  rcases hy with hy | ⟨hy, -⟩
  · exact Or.inl hy
  · exact Or.inr hy

/-! ## Converged predicates -/

/-- The predicates of the CB-graph. -/
inductive Idx
  | conn
  | best
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- `conn`: the neighbors' addresses on the router's links resolve in its main RIB, and at
`edge0_0` the main RIB has a connected route to the destination; `best`: the router selects a
BGP route for the destination, which is active in its main RIB or which it originated. -/
def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn, x =>
      (∀ l ∈ network.routers[v].bgpLinks,
        Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
      (v.val = 12 → ∃ c ∈ x.main, c.network = FatTree.dst ∧ c.bgp = none ∧
        c.generated = false ∧ c.protocol = .connected)
  | .best, x => ∃ b ∈ x.bgpBest, b.network = FatTree.dst ∧ b.bgp.isSome = true ∧
      ((Rib.ofRoutes x.main).isActive b = true ∨ b.bgp.map (·.receivedFrom) = some .self)

/-- After an update, a router's main RIB has its connected routes. -/
theorem conn_update (v : Fin network.size) {X : Nat → RouterState} {st : RouterState}
    (hst : network.routers[v].step network.routers X #[] = .ok st) : Q v .conn st := by
  obtain ⟨rs, hm, hb, -, -⟩ := step_main v hst
  have hz := (shape v).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbase : ∀ b ∈ network.routers[v].base, b ∈ mainRib rs := fun b hbm => by
    obtain ⟨ha, hme, hnr⟩ := hz b hbm
    exact mem_mainRib_of_zero (hb b (by simpa [Fin.getElem_fin] using hbm)) hnr ha hme
  refine ⟨fun l hl => ?_, fun hi => ?_⟩
  · obtain ⟨-, -, -, -, y, hy, hnet, hnf⟩ := linkFacts v hl
    rw [hm]
    exact resolvable_mainRib (hbase y hy) hnf (by decide) hnet
  · obtain ⟨c, hc, hcb⟩ := ((shape v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hi).2
    obtain ⟨h1, h2, h3⟩ := ((shape v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hi).1 c hc hcb
    rw [hm]
    exact ⟨c, hbase c hc, inBlock_iff.mp hcb, h1, h2, h3⟩

/-- A neighbor's address on a link resolves. -/
theorem resolvable_of_conn (v : Fin network.size) {x : RouterState} (h : Q v .conn x)
    {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true :=
  h.1 l hl

/-- A router sends, over a session without add-path, the export of each best path active in
its main RIB or originated by it. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ r.bgp.map (·.receivedFrom) = some .self))
    {e : Route} (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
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
    · rcases hkeep with hact | ⟨hexp, hrf⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · simp [hexp, hrf, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end FatTree.Guarded.K4.Proof
