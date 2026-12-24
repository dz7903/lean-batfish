import experiments.fattree.runs.trial.Edge

/-!
# The CB-root: `edge0_0` originates the destination

Once its main RIB has its connected route to the destination, `edge0_0` redistributes its connected route to the
destination (`redist_deliver`, by the solver) and selects a route for it that it originated.
-/
namespace FatTree.Guarded.K4.Proof
open LeanBatfish LeanBatfish.Model
open LeanBatfish.Staged LeanBatfish.Smt Std.WP

theorem setIfInBounds_net {acc : Array Route} {i : Nat} (hi : i < acc.size) {r : Route}
    (hr : acc[i].network = r.network) :
    (∀ q, (∃ y ∈ acc, y.network = q) → ∃ y ∈ acc.setIfInBounds i r, y.network = q) ∧
      ∃ y ∈ acc.setIfInBounds i r, y.network = r.network := by
  have hs : (acc.setIfInBounds i r).size = acc.size := Array.size_setIfInBounds
  have hri : r ∈ acc.setIfInBounds i r := by
    refine Array.mem_iff_getElem.mpr ⟨i, by rw [hs]; exact hi, ?_⟩
    rw [Array.getElem_setIfInBounds hi]; simp
  refine ⟨fun q ⟨y, hy, hyq⟩ => ?_, r, hri, rfl⟩
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
  by_cases hij : i = j
  · subst hij; exact ⟨r, hri, by rw [← hyq, hr]⟩
  · refine ⟨acc[j], Array.mem_iff_getElem.mpr ⟨j, by rw [hs]; exact hj, ?_⟩, hyq⟩
    rw [Array.getElem_setIfInBounds hj]; simp [hij]

theorem localBest_step_net (p : BgpProcess) (acc : Array Route) (r : Route) :
    let acc' := (let mech := (r.bgp.map (·.originMechanism)).getD .learned
      match acc.findIdx? fun o => o.network == r.network &&
          (o.bgp.map (·.originMechanism)).getD .learned == mech with
      | none => acc.push r
      | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc)
    (∀ q, (∃ y ∈ acc, y.network = q) → ∃ y ∈ acc', y.network = q) ∧
      ∃ y ∈ acc', y.network = r.network := by
  intro acc'
  simp only [acc']
  split
  · exact ⟨fun q ⟨y, hy, hq⟩ => ⟨y, Array.mem_push_of_mem _ hy, hq⟩, r, by simp, rfl⟩
  · rename_i i hi
    obtain ⟨hlt, hpi, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp hi
    simp only [Bool.and_eq_true, beq_iff_eq] at hpi
    split
    · rw [Array.set!_eq_setIfInBounds]
      exact setIfInBounds_net hlt hpi.1
    · exact ⟨fun q h => h, acc[i], Array.getElem_mem _, hpi.1⟩

theorem localBest_net (p : BgpProcess) {rs : Array Route} {x : Route} (hx : x ∈ rs) :
    ∃ y ∈ localBest p rs, y.network = x.network := by
  unfold localBest
  rw [← Array.foldl_toList]
  have hx' := Array.mem_toList_iff.mpr hx
  suffices h : ∀ (l : List Route) (acc : Array Route),
      (∀ q, (∃ y ∈ acc, y.network = q) → ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
          y.network = q) ∧
      ∀ x ∈ l, ∃ y ∈ l.foldl (fun acc r =>
        let mech := (r.bgp.map (·.originMechanism)).getD .learned
        match acc.findIdx? fun o => o.network == r.network &&
            (o.bgp.map (·.originMechanism)).getD .learned == mech with
        | none => acc.push r
        | some i => if localBest.less p mech r acc[i]! then acc.set! i r else acc) acc,
          y.network = x.network from (h rs.toList #[]).2 x hx'
  intro l
  induction l with
  | nil => intro acc; simp
  | cons a l ih =>
    intro acc
    obtain ⟨h1, h2⟩ := localBest_step_net p acc a
    obtain ⟨ih1, ih2⟩ := ih _
    refine ⟨fun q hq => ih1 q (h1 q hq), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ih1 _ h2
    · exact ih2 x hx

/-- **The CB-root**: `edge0_0`, whose main RIB has its connected routes, selects a route for
the destination that it originated. -/
theorem root_vc (i : Fin network.size) (hi : i.val = 12) (Y : network.system.States) (x : Input)
    (hx : Quiet network i x) (hY : ∀ w, Inv w (Y w)) (hown : Q i .conn (Y i)) :
    Q i .best (network.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq i Y hx
  rw [heq]
  have hx' : x = #[] := hx
  subst hx'
  have hidx : network.routers[i].index = i.val := (shape i).1
  have hsi : network.states Y i.val = Y i := states_eq Y i
  obtain ⟨p, hp, -⟩ := (shape i).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hexp : network.routers[i].config.exportBgpFromBgpRib = true :=
    (shape i).2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, hbgp, -⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  -- `edge0_0`'s connected route to the destination, in its main RIB.
  obtain ⟨c0, hc0, hc0n, hc0bgp, hc0g, hc0p⟩ := hown.2 hi
  have hc0m : c0 ∈ (network.states Y network.routers[i].index).main := by
    rw [hidx, hsi]; exact hc0
  -- Its configuration and process.
  have hlt : 12 < network.size := by rw [size_eq]; decide
  have hr : network.routers[i] = network.routers[12]! := by
    rw [getElem!_pos network.routers 12 hlt]; simp [hi]
  obtain ⟨p', hp', hred, -⟩ := edge0_0_bgp
  rw [← hr, hp] at hp'
  cases hp'
  have hcfg : network.routers[i].config = snapshot.configs[12]! := by rw [hr]; exact config_12
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp edge0_0_policy
  obtain ⟨z, hz, hzn⟩ : ∃ z, Bgp.redistribute network.routers[i].config p pol .redistribute c0 =
      .ok (some z) ∧ z.network = FatTree.dst := by
    obtain ⟨o, ho, z, rfl, hzn⟩ := of_triple_ok (redist_deliver p pol hpol c0 hc0bgp hc0g hc0p
      hc0n)
    exact ⟨z, by rw [hcfg]; exact ho, hzn⟩
  -- The candidates include what it originates.
  have hcand : ∃ c ∈ cands, c.network = FatTree.dst := by
    have hc2 := hc
    unfold Router.bgpCandidates at hc2
    obtain ⟨originated, horig, hc2⟩ := bind_ok hc2
    obtain ⟨_, -, hc2⟩ := bind_ok hc2
    obtain ⟨_, -, hc2⟩ := bind_ok hc2
    obtain ⟨_, -, hc2⟩ := bind_ok hc2
    obtain ⟨_, -, hc2⟩ := bind_ok hc2
    simp only [pure, Except.pure, Except.ok.injEq] at hc2
    simp only [hexp, ↓reduceIte] at horig
    have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
        [(p.redistributionPolicy, OriginMechanism.redistribute),
         (p.independentNetworkPolicy, OriginMechanism.network)] := by simp
    obtain ⟨zs, hzs⟩ := collect_each horig hmem
    have hzs' := hzs
    simp only [hred, Option.bind_some, hcfg ▸ hpol] at hzs'
    have hzz : z ∈ zs := collect_mem hzs' (Array.mem_toList_iff.mpr hc0m) (zs := #[z])
      (by have hz' := hz; simp only [Fin.getElem_fin] at hz'; simp [hz', bind, Except.bind, pure, Except.pure]) (by simp)
    have hzo : z ∈ originated := collect_mem horig hmem hzs hzz
    obtain ⟨y, hy, hyn⟩ := localBest_net p hzo
    obtain ⟨c, hc', hck⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
      (Array.mem_append_left _ (Array.mem_append_left _ hy))
    refine ⟨c, hc2 ▸ hc', ?_⟩
    have := congrArg Prod.fst hck
    simp only [sourceKey] at this
    rw [this, hyn, hzn]
  obtain ⟨c, hcm, hcn⟩ := hcand
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[i].index).main)
    (old := (network.states Y network.routers[i].index).bgp) hcm
  rw [← hsel] at hb
  rw [hcn] at hbn
  -- Every candidate fits the interface and is a BGP route.
  have hfits := bgpCandidates_fits (block := block)
    (Q := fun z => P i.val z ∧ z.bgp.isSome = true) (Pold := P i.val) (Pk := P)
    (M := fun _ _ => False) hc
    (by have h := (shape i).2.2.2.2.2.2.2.2.1; simp only [Fin.getElem_fin] at h; simp [h])
    (by obtain ⟨p'', hp'', hagg, -⟩ := (shape i).2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [hp] at hp''; cases hp''; simp [hagg])
    (fun name mech hm pol hpol x hx hin => origination i p hp name mech hm pol hpol x hx hin)
    (fun ip s hs => by
      have h := (shape i).2.2.2.2.2.2.2.2.2.1; simp only [Fin.getElem_fin] at h; simp [h] at hs)
    (fun l hl _ _ => (linkFacts i hl).2.2.1)
    (fun l hl _ _ => by simp [(linkFacts i hl).2.2.2.1])
    (fun l hl k hk x hx hin => send_fits i hl hk x hx hin)
    (by rw [hidx, hsi]; exact (Every.ofKeepsP (hY i)).1)
    (by simp)
    (fun l _ => (Every.ofKeepsP (states_keeps hY l.sender)).1)
    (fun l _ => (Every.ofKeepsP (states_keeps hY l.sender)).2.2.1)
  have hbc : b ∈ cands := mem_selectBgp (Or.inr (by rw [← hsel]; exact hb))
  obtain ⟨hPb, hbs⟩ := hfits b hbc (inBlock_iff.mpr hbn)
  refine ⟨b, hb, hbn, hbs, Or.inr ?_⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hbs
  have hPb' : Iface .e0 b := by rw [hi] at hPb; exact hPb
  have := (hPb'.2 a ha).2.2.2.2
  simp [ha, this]

end FatTree.Guarded.K4.Proof
