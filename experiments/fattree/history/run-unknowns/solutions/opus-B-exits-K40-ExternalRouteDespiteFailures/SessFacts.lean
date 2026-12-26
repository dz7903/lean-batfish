import experiments.fattree.runs.trial.Final

/-! # The session facts, from `QsortMem` and the checks -/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

attribute [local irreducible] network

theorem fragOk_router (v : Fin n) : FragOk network.routers[v].config := by
  have hc := stepCheck_eq
  simp only [stepCheck', Bool.and_eq_true, Array.all_eq_true'] at hc
  exact fragOk_of (hc.1 _ (Array.getElem_mem _))

theorem atomsOk_router (hatoms : atomsAll = true) (v : Fin n) :
    atomsOk network.routers[v].config = true :=
  List.all_eq_true.mp hatoms v (List.mem_finRange v)

theorem tierRank_lt (v : Fin n) : tierRank v < 3 := by
  unfold tierRank tier
  split
  · simp
  · split
    · simp
    · split <;> simp

/-- The checks of a session, from `allSessions`. -/
theorem sess_of_all {S : List Nat} (h : allSessions S = true) {v : Fin n} {l : BgpLink}
    (hl : l ∈ network.routers[v].bgpLinks) (hs : l.sender < n) :
    sessStatic v l ⟨l.sender, hs⟩ = true ∧ (pipe S v l ⟨l.sender, hs⟩).isSome = true := by
  have := List.all_eq_true.mp h v (List.mem_finRange v)
  have := Array.all_eq_true'.mp this l hl
  simp only [hs, dite_true, Bool.and_eq_true] at this
  exact this

theorem sessStatic_pols {v u : Fin n} {l : BgpLink} (h : sessStatic v l u = true) :
    polsOk network.routers[u].config network.routers[v].config
      l.session.reverse.localEnd.af.exportPolicy l.session.localEnd.af.importPolicy = true := by
  unfold sessStatic at h
  simp only [Bool.and_eq_true] at h
  exact h.2

theorem sessOk_of {v : Fin n} {l : BgpLink} (hatoms : atomsAll = true) (hs : l.sender < n)
    (hst : sessStatic v l ⟨l.sender, hs⟩ = true) :
    SessOk network.routers[(⟨l.sender, hs⟩ : Fin n)].config network.routers[v].config l.session
      (tierRank ⟨l.sender, hs⟩) (tierRank v) := by
  have hst0 := hst
  unfold sessStatic at hst
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hst
  have heb := hst.1.1.1.1.1
  have hsend := hst.1.1.1.1.2
  have hmode := hst.1.1.1.2
  have hrv := hst.1.1.2
  have hru := hst.1.2
  have hpol := sessStatic_pols hst0
  refine ⟨fragOk_router ⟨l.sender, hs⟩, fragOk_router v, atomsOk_router hatoms ⟨l.sender, hs⟩,
    atomsOk_router hatoms v, heb, hsend, hmode, hrv, hru, hpol⟩

theorem getElem_mk {α : Type} (a : Array α) (k : Nat) (h : k < a.size) :
    a[(⟨k, h⟩ : Fin a.size)] = a[k] := rfl

theorem transferOk_goodS (hq : QsortMem) (p : Prefix) (S S' : List Nat) (hcls : cls S = cls S')
    (hsess : allSessions S' = true) (hatoms : atomsAll = true) :
    TransferOk network p (GoodS S) := by
  intro v l hl hs r x y _ hgood hexp himp
  obtain ⟨hst, hpipe⟩ := sess_of_all hsess hl hs
  have hso := sessOk_of hatoms hs hst
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hpipe
  unfold pipe at hb
  rw [← hcls] at hb
  rw [getElem_mk network.routers l.sender hs] at hso hb
  exact transfer_core hq hso hb hgood hexp himp

theorem transferLive_goodS (hq : QsortMem) (p : Prefix) (S S' : List Nat) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8)
    (hcls : cls S = cls S') (hsess : allSessions S' = true) (hatoms : atomsAll = true) :
    TransferLive network p (GoodS S) (OpenL S) := by
  intro v l hl hopen hs r hrp hgood
  obtain ⟨hs', hpass⟩ := hopen
  unfold passes at hpass
  obtain ⟨x', y', hexp', himp'⟩ := passesG_spec hpass
  obtain ⟨hst, hpipe⟩ := sess_of_all hsess hl hs
  have hso := sessOk_of hatoms hs hst
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hpipe
  unfold pipe at hb
  rw [← hcls] at hb
  have hrep := rep_class hq S ⟨l.sender, hs⟩
  rw [getElem_mk network.routers l.sender hs] at hso hb
  rw [getElem_mk network.routers l.sender hs'] at hexp'
  have hne : cls S (isCoreB ⟨l.sender, hs⟩) Bgp.noExport = false :=
    cls_other hS (by decide) (by decide) (by decide) _
  have hna : cls S (isCoreB ⟨l.sender, hs⟩) Bgp.noAdvertise = false :=
    cls_other hS (by decide) (by decide) (by decide) _
  obtain ⟨e, z, h1, h2, h3, h4⟩ := live_core hq hso hb hne hna hrep hexp' himp' hgood
  exact ⟨e, z, h1, h2, h3.trans hrp, h4⟩

theorem annν_congr {S S' : List Nat} (h : ∀ t, t ∈ S ↔ t ∈ S') : annν S = annν S' := by
  funext x
  unfold annν
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨t, ht, h'⟩ => ⟨t, (h t).mp ht, h'⟩, fun ⟨t, ht, h'⟩ => ⟨t, (h t).mpr ht, h'⟩⟩

theorem wanPipe_congr {cv : Configuration} {i : Option String} {S S' : List Nat}
    {νv : Community → Bool} (h : annν S = annν S') : wanPipe cv i S νv = wanPipe cv i S' νv := by
  unfold wanPipe; rw [h]

theorem wan_of_all {S : List Nat} (h : wanAll S = true) {v : Fin n}
    {e : Ip × Bgp.Session} (he : e ∈ network.routers[v].externalPeers) :
    asRank e.2.localAs = tierRank v ∧
      wanPipe network.routers[v].config e.2.localEnd.af.importPolicy S (cls S (isCoreB v)) = true := by
  have := List.all_eq_true.mp h v (List.mem_finRange v)
  have := Array.all_eq_true'.mp this e he
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this

theorem wanOk_goodS (hq : QsortMem) (p : Prefix) (S S' : List Nat) (W : List (Fin n))
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hmem : ∀ t, t ∈ S ↔ t ∈ S') (hwan : wanAll S' = true)
    (hatoms : atomsAll = true) : WanOk network p S W (GoodS S) := by
  intro v x hx a ha e y he himp hyp
  have hnet : a.2.network = p := (Reasoning.importRoute_network himp).1.symm.trans hyp
  have hin := hx.2.1 a ha hnet
  obtain ⟨net, asPath, comms, med, origin, hform⟩ := hx.1 a ha
  have he' := Array.mem_of_find?_eq_some he
  obtain ⟨hrank, hw⟩ := wan_of_all hwan he'
  rw [← cls_congr hmem, ← wanPipe_congr (annν_congr hmem)] at hw
  rw [hform] at himp hin
  exact (wan_core hq (fragOk_router v) (atomsOk_router hatoms v) hrank (tierRank_lt v) hS hw hin).1 y himp

theorem wanLive_goodS (hq : QsortMem) (p : Prefix) (hp : External p) (S S' : List Nat)
    (W : List (Fin n)) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hmem : ∀ t, t ∈ S ↔ t ∈ S')
    (hwan : wanAll S' = true) (hatoms : atomsAll = true) : WanLive network p S W (GoodS S) := by
  intro c hcore hW x hx
  obtain ⟨a, ha, hnet, e, hemem, he1⟩ := hx.2.2 hcore hW
  obtain ⟨e', he'⟩ : ∃ e', network.routers[c].externalPeers.find? (·.1 == a.1) = some e' := by
    apply Option.isSome_iff_exists.mp
    rw [Array.find?_isSome]
    exact ⟨e, hemem, by simp [he1]⟩
  have he'1 : e'.1 = a.1 := by
    have := Array.find?_some he'
    simpa using this
  have hin := hx.2.1 a ha hnet
  obtain ⟨net, asPath, comms, med, origin, hform⟩ := hx.1 a ha
  obtain ⟨hrank, hw⟩ := wan_of_all hwan (Array.mem_of_find?_eq_some he')
  rw [← cls_congr hmem, ← wanPipe_congr (annν_congr hmem)] at hw
  rw [hform] at hin
  have hnet' : net = p := by rw [hform] at hnet; exact hnet
  subst hnet'
  obtain ⟨z, hz, hzn, hznh⟩ :=
    (wan_core hq (fragOk_router c) (atomsOk_router hatoms c) hrank (tierRank_lt c) hS hw hin).2 hp
  refine ⟨a, ha, e', he', z, ?_, hzn, ?_⟩
  · rw [hform]; exact hz
  · rw [hznh, he'1]

end FatTree.Exits.K40.Trial
