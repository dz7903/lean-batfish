import experiments.fattree.runs.trial.Inv
import experiments.fattree.runs.trial.Update

/-!
# The converged predicates and their verification conditions

* `Conn v`: router `v`'s main RIB resolves the addresses of its BGP neighbors, and holds its
  connected routes to the destination (only `edge0_0` has one). A CB-root, with no premise.
* `Sel v`: router `v` selects a BGP route for the destination, and every route for it in its
  main RIB and best paths is exactly `dist (kind v)` long. A CB-root at `edge0_0` (from its own
  `Conn`), and a CB-edge over each link from a router at distance `d` to one at `d + 1`.
-/

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

attribute [local irreducible] network snapshot

def Conn (v : Fin network.size) (x : RouterState) : Prop :=
  (∀ l ∈ network.routers[v].bgpLinks,
    Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  (∀ c ∈ network.routers[v].base, c.network = dst → c ∈ x.main)

def Sel (v : Fin network.size) (x : RouterState) : Prop :=
  (∃ r ∈ x.bgpBest, r.network = dst ∧ r.bgp.isSome) ∧
  ∀ r ∈ x.main ++ x.bgpBest, r.network = dst → Short (dist (kind v.val)) r

theorem states_fin (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states, v.2]

theorem step_of (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : x = #[]) : ∃ st, network.routers[v].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y x = st := by
  subst hx
  exact update_ok network stepCheck_ok v Y #[] (by simp)

/-- **CB-root**: an update reaches `Conn`. -/
theorem conn_step (v : Fin network.size) (Y : Fin network.size → RouterState) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) #[] = .ok st) :
    Conn v st := by
  obtain ⟨ospfRes, isisRes, stat, gens, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  have hb : ∀ c ∈ network.routers[v].base, c.nonRouting = false → c.admin = 0 → c.metric = 0 →
      c ∈ st.main := by
    intro c hc h1 h2 h3
    rw [hmain]
    refine mem_mainRib_zero ?_ h1 h2 h3
    simp only [Array.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))
  refine ⟨fun l hl => ?_, fun c hc hn => ?_⟩
  · obtain ⟨-, -, -, -, -, ⟨c, hc, h1, h2, h3, h4, h5⟩, -⟩ := f_links v l hl
    have hcm := hb c hc h3 h1 h2
    rw [hmain] at hcm ⊢
    exact resolvable_mainRib hcm h4 (by decide) h5
  · rcases f_base v c hc with h | ⟨-, -, -, -, h1, h2, h3⟩
    · simp [outsideB, blk, hn] at h
    · exact hb c hc h3 h1 h2

end FatTree.Plain.K40.Sol

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

attribute [local irreducible] network snapshot

/-- `edge0_0`. -/
def o : Fin network.size := ⟨1200, by rw [size_eq]; decide⟩

theorem o_router : network.routers[o] = network.routers[1200]! := by
  rw [getElem!_pos network.routers 1200 o.2]; rfl

theorem kind_o : kind o.val = 0 := kind1200

theorem fits_short0 {r : Route} (h : Iface 0 r) : Short 0 r := by
  intro a ha
  have := (AsPath.render_eq_empty_iff _).mp (h.2 a ha).1
  rw [this]; rfl

set_option maxRecDepth 100000 in
/-- **CB-root** at `edge0_0`: with its connected route to the destination in its main RIB, an
update selects a BGP route for it. -/
theorem sel_o (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w)) (hC : Conn o (Y o))
    {st : RouterState}
    (hst : network.routers[o].step network.routers (network.states Y) #[] = .ok st) :
    Sel o st := by
  have hinv := inv_step o Y hY hst
  have hidx := f_index o
  obtain ⟨pO, hp, -⟩ := f_bgp o
  have hname : pO.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" := by
    have h := bgpO1; rw [← o_router, hp] at h; simpa using h
  have hname2 : pO.independentNetworkPolicy = none := by
    have h := bgpO2; rw [← o_router, hp] at h; simpa using h
  have hcfg : network.routers[o].config = configAt snapshot 1200 := cfg_eq o
  obtain ⟨-, -, -, hagg⟩ := f_bgp o
  obtain ⟨ospfRes, isisRes, stat, gens, -, -, hbs, -, -, -, -, hmain⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbs
  rw [hidx, states_fin] at hcands
  -- Every candidate for the destination is a BGP route with an empty path.
  have hfit : Every (FitsP blk (PreOf 0)) cands := by
    refine bgpCandidates_fits (Q := PreOf 0) (Pold := P o.val) (Pk := P)
      (M := fun _ _ => False) hcands (f_ann o) (by
        obtain ⟨p', hp', -, hagg'⟩ := f_bgp o
        rw [hp] at hp'; cases hp'; exact hagg') ?_ ?_ ?_ ?_ ?_ (Every.ofKeepsP (hY o)).1 (by simp)
      (fun l _ => (Every.ofKeepsP (keeps_states Y hY _)).1)
      (fun l _ => (Every.ofKeepsP (keeps_states Y hY _)).2.2.1)
    · intro name mech hm pol hpol x hx hin
      rw [hcfg] at hm hpol ⊢
      have hx0 : Iface 0 x := by unfold P at hx; rw [kind_o] at hx; exact hx
      exact fitsOptP_of_triple (orig_fits pO hname hname2 name mech hm pol hpol x hx0 (net_of_inBlock hin))
    · intro ip s hs
      rw [f_ext o] at hs; simp at hs
    · intro l hl k _; exact (f_links o l hl).2.2.1
    · intro l hl k _; exact (f_links o l hl).2.2.2.2.1
    · intro l hl k hk x hx hin
      refine (send_ok o hl hk hx hin).mono fun z hz => ?_
      rw [kind_o] at hz
      exact hz.elim
  -- Its connected route gives a candidate for the destination.
  obtain ⟨c0, hc0, hc0n, hc0b, hc0g, hc0p⟩ := baseO
  rw [← o_router] at hc0
  have hc0m : c0 ∈ (Y o).main := hC.2 c0 hc0 hc0n
  obtain ⟨pol, hpol⟩ : ∃ pol, (configAt snapshot 1200).routingPolicies.find?
      "~BGP_REDISTRIBUTION_POLICY:default~" = some pol := Option.isSome_iff_exists.mp polO
  obtain ⟨oy, hoy, y, rfl, hyn, hy0⟩ := of_triple_ok (orig_some pO pol hpol c0 hc0b hc0g hc0p hc0n)
  have hcands' := hcands
  unfold Router.bgpCandidates at hcands'
  obtain ⟨originated, horig, h1⟩ := bind_ok hcands'
  obtain ⟨announced, -, h1⟩ := bind_ok h1
  obtain ⟨received, -, h1⟩ := bind_ok h1
  obtain ⟨external, -, h1⟩ := bind_ok h1
  obtain ⟨aggs, -, h1⟩ := bind_ok h1
  simp only [pure, Except.pure, Except.ok.injEq] at h1
  have hmem : (pO.redistributionPolicy, OriginMechanism.redistribute) ∈
      (if network.routers[o].config.exportBgpFromBgpRib then
        [(pO.redistributionPolicy, OriginMechanism.redistribute),
          (pO.independentNetworkPolicy, OriginMechanism.network)]
      else [(pO.redistributionPolicy, OriginMechanism.redistribute)]) := by
    split <;> simp
  obtain ⟨zs, hzs⟩ := collect_each horig hmem
  have hyz : y ∈ zs := by
    simp only [hname, Option.bind_some, hcfg, hpol] at hzs
    refine collect_mem hzs (x := c0) (zs := #[y]) (Array.mem_toList_iff.mpr hc0m) ?_ (by simp)
    simp [hoy, bind, Except.bind, pure, Except.pure]
  have hyo : y ∈ originated := collect_mem horig hmem hzs hyz
  obtain ⟨y', hy', hy'n⟩ := localBest_net pO originated y hyo
  obtain ⟨y'', hy'', hy''k⟩ : ∃ y'' ∈ cands, sourceKey y'' = sourceKey y' := by
    rw [← h1]
    exact evictSameSource_source (Array.mem_append_left _ (Array.mem_append_left _ hy'))
  have hy''n : y''.network = dst := by
    have := congrArg Prod.fst hy''k
    simp only [sourceKey] at this
    rw [this, hy'n, hyn]
  -- The selection.
  rw [hidx, states_fin] at hsel
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings pO) (Rib.ofRoutes (Y o).main) (Y o).bgp cands).2 := by
    rw [← hsel]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings pO) (main := Rib.ofRoutes (Y o).main)
    (old := (Y o).bgp) hy''
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hbd : b.network = dst := hbn.trans hy''n
  obtain ⟨-, a, ha, -⟩ := hfit b hbc (by simp [InBlock, blk, hbd])
  refine ⟨⟨b, hbest ▸ hb, hbd, by simp [ha]⟩, fun r hr hrn => ?_⟩
  have hk := Every.ofKeepsP hinv
  have hin : InBlock blk r := by simp [InBlock, blk, hrn]
  have h0 : Iface 0 r := by
    have : P o.val r := by
      rcases Array.mem_append.mp hr with h | h
      · exact hk.1 r h hin
      · exact hk.2.2.1 r h hin
    unfold P at this; rwa [kind_o] at this
  rw [kind_o]
  exact fits_short0 h0

end FatTree.Plain.K40.Sol
