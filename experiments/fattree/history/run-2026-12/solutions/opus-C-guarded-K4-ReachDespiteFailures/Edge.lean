import experiments.fattree.runs.trial.Steps

/-!
# The CB-edges: a route for the destination crosses a link

Once a neighbor selects a route for the destination (active in its main RIB, or originated by
it) and the neighbors' addresses resolve in the router's main RIB, the router's update selects a route
for the destination, active in its new main RIB. The route crosses the link by the condition
`deliver` of the link (`links_ok`, by the solver).
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

theorem deliverable_ne {s t : Role} (h : deliverable s t = true) : t ≠ .e0 := by
  cases s <;> cases t <;> simp_all [deliverable]

theorem states_eq (Y : Fin network.size → RouterState) (u : Fin network.size) :
    network.states Y u.val = Y u := dif_pos u.isLt

/-- After an update of a router other than `edge0_0` that has a candidate for the destination,
the router selects a route for it, active in its main RIB. -/
theorem best_of_cand (v : Fin network.size) (hv : v.val ≠ 12) (Y : network.system.States)
    (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) #[] = .ok st)
    (hinv : Inv v st) {c : Route}
    (hc : ∃ b ∈ st.bgpBest, b.network = c.network) (hcn : c.network = FatTree.dst) :
    Q v .best st := by
  obtain ⟨rs, hm, -, hbest, hsub⟩ := step_main v hst
  obtain ⟨b, hb, hbn⟩ := hc
  rw [hcn] at hbn
  have hPb : P v.val b := (Every.ofKeepsP hinv).2.2.1 b hb (inBlock_iff.mpr hbn)
  obtain ⟨-, hbnr, -⟩ := iface_bgp hv hPb
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨b, hbest b hb hbnr, hbn, hbnr⟩
  have hyb : y ∈ st.bgpBest := by
    rcases hsub y (mem_mainRib hy) with hyb | hyb
    · have := (shape v).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hv y hyb
      simp [block, hyn] at this
    · exact hyb
  have hPy : P v.val y := (Every.ofKeepsP hinv).2.2.1 y hyb (inBlock_iff.mpr hyn)
  refine ⟨y, hyb, hyn, (iface_bgp hv hPy).2.2, Or.inl ?_⟩
  rw [hm]
  exact isActive_mainRib hy

/-- **A CB-edge**: over a link that delivers, a router whose neighbor selected a route for the
destination selects one too. -/
theorem edge_vc (v u : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hu : l.sender = u.val) (hd : deliverable (roleOf u.val) (roleOf v.val) = true)
    (Y : network.system.States) (x : Input) (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w))
    (hsrc : Q u .best (Y u)) (hown : Q v .conn (Y v)) :
    Q v .best (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y hx
  have hinv : Inv v st := heq ▸ inv_update v Y x hx hY
  rw [heq]
  have hx' : x = #[] := hx
  subst hx'
  have hv : v.val ≠ 12 := fun h => deliverable_ne hd (by rw [h]; rfl)
  have hidx : network.routers[v].index = v.val := (shape v).1
  obtain ⟨p, hp, -⟩ := (shape v).2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, hbgp, -⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  -- The neighbor's route and its transfer.
  obtain ⟨b, hb, hbn, hbs, hkeep⟩ := hsrc
  have hPb : P u.val b := (Every.ofKeepsP (hY u)).2.2.1 b hb (inBlock_iff.mpr hbn)
  rw [← hu] at hPb hd
  obtain ⟨e, he, z, hz, hznh, hzn⟩ := through_of_triple (deliver_vc v hl hd b hPb hbn hbs)
  have hk : network.routers[l.sender]? = some network.routers[u] := by
    rw [hu]; simp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hsu : network.states Y l.sender = Y u := by rw [hu]; exact states_eq Y u
  rw [hsu] at hxs
  obtain ⟨pu, hpu, -⟩ := (shape u).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hexpu : network.routers[u].config.exportBgpFromBgpRib = true :=
    (shape u).2.2.2.2.2.2.2.2.2.2.2.1
  have he' : Bgp.exportRoute network.routers[u].config l.session.reverse b = .ok (some e) := by
    rw [config_eq u, ← hu]; exact he
  have hex := exports_mem' hxs hpu (linkFacts v hl).2.2.1 hb
    (hkeep.imp id fun h => ⟨hexpu, h⟩) he'
  have hz' : Bgp.importRoute network.routers[v].config l.session e = .ok (some z) := by
    rw [config_eq v]; exact hz
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[v].index).main) z =
      true := by
    have hsv : network.states Y v.val = Y v := states_eq Y v
    rw [hidx, hsv]
    unfold resolvedIn
    rw [hznh]
    simp [resolvable_of_conn v hown hl]
  obtain ⟨c, hcm, hck⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs (by rw [hsu]; exact hxs) e
    hex z hz' hres
  have hcn : c.network = FatTree.dst := by
    have := congrArg Prod.fst hck
    simp only [sourceKey] at this
    rw [this, hzn]
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[v].index).main)
    (old := (network.states Y network.routers[v].index).bgp) hcm
  rw [← hsel] at hb'
  exact best_of_cand v hv Y hY hst hinv ⟨b', hb', hb'n⟩ hcn

end FatTree.Guarded.K4.Proof
