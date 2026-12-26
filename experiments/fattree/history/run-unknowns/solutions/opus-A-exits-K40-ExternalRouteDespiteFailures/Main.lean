import experiments.fattree.runs.trial.Final
import experiments.fattree.spec.Properties.External

/-! # The property for any network that passes the checks -/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree

theorem ext_of_good {τ : Nat} {S : List Nat} {r : Route} (hg : Good τ S r) :
    (communitiesOf r).contains externalTag = true := by
  apply hg.known
  simp [knownOf, knownAt, downTag, externalTag]

theorem tenants_of_good {τ : Nat} {S : List Nat} {r : Route} (hg : Good τ S r) : ForTenants S r := by
  intro t h1 h8
  have key : knownOf (knownAt τ S) (tenantTag t) = some (S.contains t) := by
    have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := { decide := true }) [knownOf, knownAt, tenantsKnown, downTag, externalTag,
        tenantTag, Bgp.noExport, Bgp.noAdvertise, List.range, List.range.loop]
  have := hg.known _ _ key
  show r.communities.contains (tenantTag t) = true ↔ t ∈ S
  rw [this]
  simp


theorem main_generic {N : Network} (hstep : NF.SO.Model.Network.stepCheck N = true)
    (hsafe : safeCheck N = true) (hlive : liveCheck N = true) (hself : selfCheck N = true)
    (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2)
    (F : List (Fin N.size × Fin N.size)) (hF : ∀ l ∈ F, Link N l.1 l.2)
    (W : List (Fin N.size)) (hk : F.length + W.length ≤ 7) :
    N.system.EventuallyStableExcept (bothWays N F) (Announced N p S W)
      N.init (External.Requirement N p S) := by
  obtain ⟨S', hS', hmem⟩ := norm_tenants S hS hne h2
  have hA : Announced N p S W = Announced N p S' W := by
    funext i x; simp only [Announced, InOrder, ForTenants, hmem]
  have hR : External.Requirement N p S = External.Requirement N p S' := by
    funext X; simp only [External.Requirement, ForTenants, hmem]
  rw [hA, hR]
  intro ψ hψ env henv
  have hnhs' : ∀ i (x : Input), Announced N p S' W i x → ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
    intro i x hx a ha
    obtain ⟨net, path, comms, med, origin, heq⟩ := hx.1 a ha
    rw [heq]; rfl
  have hInv : ∀ t i, Inv N p S' i (N.system.run ψ env N.init t i) :=
    System.run_invariant_adm N.system (Announced N p S' W) (Inv N p S') N.init
      (fun i y hy _ => by simp [Network.init] at hy)
      (fun i Y x hx hY => update_inv hstep hsafe hS' hp i Y x hx hY) ψ env henv
  have hBase : ∀ i, ∃ T, ∀ t, T ≤ t → HasBase N.routers[i] (N.system.run ψ env N.init t i) :=
    fun i => eventually_of_updates N.system ψ env N.init i _ (hψ.1 i) 0
      (fun s _ _ => update_hasBase hstep i _ _ (hnhs' i _ (henv _ i)))
  have hCore : ∀ c : Fin N.size, roleOf N.routers[c] = 2 → c ∉ W →
      (∀ e ∈ N.routers[c].externalPeers, wanOpenB N.routers[c] e S' = true) →
      ∃ T, ∀ t, T ≤ t → ∃ b ∈ (N.system.run ψ env N.init t c).bgpBest, b.network = p := by
    intro c hrole hW hwan
    obtain ⟨Tb, hTb⟩ := hBase c
    obtain ⟨Tf, hTf⟩ := hψ.2 c c (self_not_mem hF hself c) Tb
    have hrs := routerSafe_all hsafe c
    obtain ⟨pr, hpr, _⟩ := hrs.bgp
    apply eventually_of_updates N.system ψ env N.init c
      (fun (x : RouterState) => ∃ b ∈ x.bgpBest, b.network = p) (hψ.1 c) Tf
    intro s hs _
    have hx := henv (s + 1) c
    have hcore : IsCore N c := roleOf_eq_some hrole (by decide)
    obtain ⟨a, ha, hap, e, he, hea⟩ := hx.2.2 hcore hW
    obtain ⟨e', he'⟩ : ∃ e', N.routers[c].externalPeers.find? (·.1 == a.1) = some e' := by
      apply Option.isSome_iff_exists.mp
      apply Array.find?_isSome.mpr
      exact ⟨e, he, by simp [hea]⟩
    exact update_best_wan hstep hp c _ _ (hnhs' c _ (henv _ c)) hpr hrs.index (hTb _ (hTf (s + 1) (by omega)))
      ha hap (hx.2.1 a ha hap) (hx.1 a ha) he' (hwan e' (Array.mem_of_find?_eq_some he'))
  have hLink : ∀ (i j : Fin N.size) (l : BgpLink), l ∈ N.routers[i].bgpLinks → l.sender = j.val →
      linkOpenB N N.routers[i] l S' = true → (j, i) ∉ bothWays N F →
      (∃ T, ∀ t, T ≤ t → ∃ b ∈ (N.system.run ψ env N.init t j).bgpBest, b.network = p) →
      ∃ T, ∀ t, T ≤ t → ∃ b ∈ (N.system.run ψ env N.init t i).bgpBest, b.network = p := by
    intro i j l hl hlj hopen hji ⟨Tj, hTj⟩
    obtain ⟨Tb, hTb⟩ := hBase i
    obtain ⟨Tf1, hTf1⟩ := hψ.2 i i (self_not_mem hF hself i) Tb
    obtain ⟨Tf2, hTf2⟩ := hψ.2 j i hji Tj
    have hrs := routerSafe_all hsafe i
    obtain ⟨pr, hpr, _⟩ := hrs.bgp
    have hlt : l.sender < N.size := hlj ▸ j.isLt
    have hk : N.routers[l.sender]? = some N.routers[j] := by
      rw [Array.getElem?_eq_getElem hlt]
      congr 1
      simp only [hlj]
      rfl
    have hjj : (⟨l.sender, hlt⟩ : Fin N.size) = j := Fin.ext hlj
    apply eventually_of_updates N.system ψ env N.init i
      (fun (x : RouterState) => ∃ b ∈ x.bgpBest, b.network = p) (hψ.1 i) (max Tf1 Tf2)
    intro s hs _
    obtain ⟨b, hb, hbn⟩ := hTj _ (hTf2 (s + 1) (by omega))
    have hg := hInv (ψ.dataTime (s + 1) i j) j b (by simp [hb]) hbn
    refine update_best_link hstep i _ _ (hnhs' i _ (henv _ i)) hpr hrs.index (hTb _ (hTf1 (s + 1) (by omega)))
      hl hk hlt hopen (r0 := b) ?_ hbn hg
    rw [hjj]; exact hb
  have hEdge : ∀ i : Fin N.size, IsEdge N i →
      ∃ T, ∀ t, T ≤ t → ∃ b ∈ (N.system.run ψ env N.init t i).bgpBest, b.network = p := by
    intro i hi
    have hrole : roleOf N.routers[i] = 0 := roleOf_of_some hi
    have hel := liveCheck_at hlive i hrole S' hS'
    unfold edgeLiveB at hel
    simp only [Bool.and_eq_true, List.all_eq_true] at hel
    obtain ⟨hws, hwit⟩ := hel
    have hW := wsOk_sound hws
    let kills : (Fin N.size × Fin N.size) ⊕ Fin N.size → Nat × Nat → Prop := fun f w =>
      match f with
      | .inl (u, v) => (u.val = w.1 ∧ v.val = i.val) ∨ (u.val = i.val ∧ v.val = w.1) ∨
          (u.val = w.2 ∧ v.val = w.1) ∨ (u.val = w.1 ∧ v.val = w.2)
      | .inr c => c.val = w.2
    have huniq : ∀ f, ∀ w1 ∈ witnesses N i S', ∀ w2 ∈ witnesses N i S', kills f w1 → kills f w2 →
        w1 = w2 := by
      intro f w1 h1 w2 h2 k1 k2
      have n1 := hW.ne w1 h1
      have n2 := hW.ne w2 h2
      have c12 := hW.cross w1 h1 w2 h2
      have c21 := hW.cross w2 h2 w1 h1
      have c11 := hW.cross w1 h1 w1 h1
      have c22 := hW.cross w2 h2 w2 h2
      cases f with
      | inr c => exact hW.inj2 w1 h1 w2 h2 (by simp only [kills] at k1 k2; omega)
      | inl uv =>
        obtain ⟨u, v⟩ := uv
        simp only [kills] at k1 k2
        rcases k1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ | ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
        rcases k2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ | ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
        first
        | exact hW.inj1 w1 h1 w2 h2 (by omega)
        | exact hW.inj2 w1 h1 w2 h2 (by omega)
        | (exfalso; omega)
    obtain ⟨w, hw, halive⟩ := pigeon kills (F.map Sum.inl ++ W.map Sum.inr) (witnesses N i S')
      hW.nodup huniq (by simp only [List.length_append, List.length_map]; have := hW.len; omega)
    obtain ⟨r, ra, rc, h1, h2', h3, hrc, ⟨la, hla, hla1, hla2⟩, ⟨lc, hlc, hlc1, hlc2⟩, hwan⟩ :=
      witOk_sound (hwit w hw)
    have hj : w.1 < N.size := by
      rcases Nat.lt_or_ge w.1 N.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at h2'
    have hc : w.2 < N.size := by
      rcases Nat.lt_or_ge w.2 N.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at h3
    have hr : r = N.routers[i] := by
      rw [Array.getElem?_eq_getElem i.isLt] at h1; simp only [Option.some.injEq] at h1; rw [← h1]; rfl
    have hra : ra = N.routers[(⟨w.1, hj⟩ : Fin N.size)] := by
      rw [Array.getElem?_eq_getElem hj] at h2'; simp only [Option.some.injEq] at h2'; rw [← h2']; rfl
    have hrc' : rc = N.routers[(⟨w.2, hc⟩ : Fin N.size)] := by
      rw [Array.getElem?_eq_getElem hc] at h3; simp only [Option.some.injEq] at h3; rw [← h3]; rfl
    subst hr hra hrc'
    have hcW : (⟨w.2, hc⟩ : Fin N.size) ∉ W := fun hcw =>
      halive (.inr ⟨w.2, hc⟩) (by simp [hcw]) rfl
    have hji : ((⟨w.1, hj⟩ : Fin N.size), i) ∉ bothWays N F := by
      intro hm
      obtain ⟨u, v, huv, h⟩ := mem_bothWays hm
      apply halive (.inl (u, v)) (by simp [huv])
      simp only [kills]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    have hcj : ((⟨w.2, hc⟩ : Fin N.size), (⟨w.1, hj⟩ : Fin N.size)) ∉ bothWays N F := by
      intro hm
      obtain ⟨u, v, huv, h⟩ := mem_bothWays hm
      apply halive (.inl (u, v)) (by simp [huv])
      simp only [kills]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    exact hLink i ⟨w.1, hj⟩ la hla hla1 hla2 hji
      (hLink ⟨w.1, hj⟩ ⟨w.2, hc⟩ lc hlc hlc1 hlc2 hcj (hCore ⟨w.2, hc⟩ hrc hcW hwan))
  obtain ⟨T, hT⟩ := eventually_all (fun i => IsEdge N i)
    (fun i t => ∃ b ∈ (N.system.run ψ env N.init t i).bgpBest, b.network = p) hEdge
  refine ⟨T, fun t ht => ⟨fun i hi => ?_, fun i r hsel => ?_⟩⟩
  · obtain ⟨b, hb, hbn⟩ := hT i hi t ht
    exact ⟨b, hb, hbn⟩
  · have hg := hInv t i r (by simp [hsel.1]) hsel.2
    exact ⟨ext_of_good hg, tenants_of_good hg⟩

end FatTreeProof
