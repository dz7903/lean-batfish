import experiments.fattree.runs.trial.Glue

/-!
# What the gateways import from the WAN
-/

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy Company K4

theorem commW_sound {s0 : Nat} {r : Route} (hs : OfService s0 r) (hd : (communitiesOf r).contains downTag = false)
    (he : (communitiesOf r).contains externalTag = false) (hne : (communitiesOf r).contains Bgp.noExport = false)
    (hna : (communitiesOf r).contains Bgp.noAdvertise = false) :
    ∀ c b, commW s0 c = some b → r.communities.contains c = b := by
  have hcs : communitiesOf r = r.communities := rfl
  unfold OfService at hs
  rw [hcs] at hs hd he hne hna
  intro c b hc
  unfold commW commK at hc
  split at hc
  · rename_i e; simp at e hc; subst e; subst hc; exact he
  split at hc
  · rename_i e; simp at e hc; subst e; subst hc; exact hd
  split at hc
  · rename_i e; simp at e hc; subst e; subst hc
    have := hs 1 (by omega) (by omega)
    rw [Bool.eq_iff_iff, this, beq_iff_eq]; exact eq_comm
  split at hc
  · rename_i e; simp at e hc; subst e; subst hc
    have := hs 2 (by omega) (by omega)
    rw [Bool.eq_iff_iff, this, beq_iff_eq]; exact eq_comm
  split at hc
  · rename_i e; simp at e hc; subst e; subst hc
    have := hs 3 (by omega) (by omega)
    rw [Bool.eq_iff_iff, this, beq_iff_eq]; exact eq_comm
  split at hc
  · rename_i e; simp at e hc; subst e; subst hc; exact hne
  split at hc
  · rename_i e; simp at e hc; subst e; subst hc; exact hna
  · cases hc

theorem wan_import {p : Prefix} {t d s0 : Nat} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hp : InDest d p)
    (ht1 : 1 ≤ t) (ht4 : t ≤ 4) {i : Fin N.size} (hroot : rootB i = true) {a : Ip × Route}
    (hann : ∃ network asPath communities med origin, a.2 = announcement a.1 network asPath communities med origin)
    (hnet : a.2.network = p) (hio : InOrder t s0 a.2) {sess : Bgp.Session}
    (hwan : wanOk t d s0 i sess = true) (hloc : 4200000000 ≤ sess.localAs) :
    ∃ z, Bgp.importRoute N.routers[i].config sess a.2 = .ok (some z) ∧ z.nextHop = .ip a.1 ∧ PI p t s0 i z := by
  obtain ⟨net, asPath, comms, med, origin, ha2⟩ := hann
  obtain ⟨hcl, hsv, ⟨asns, hpath, hasns⟩, hdn, hex, hnex, hnadv⟩ := hio
  have hshape : Shape t true a.2.asPath :=
    ⟨[], asns, by simpa using hpath, by simp, fun x hx => (hasns x hx).2,
      fun u hu1 hu4 => by have := hcl u hu1 hu4; simp only [InClass, hpath] at this; exact this, fun _ => rfl⟩
  have hK := commW_sound hsv hdn hex hnex hnadv
  unfold wanOk at hwan
  split at hwan
  · cases hwan
  · rename_i ipol hipol
    split at hwan
    · cases hwan
    · rename_i outs houts
      have hloop : Bgp.AsPath.containsAs a.2.asPath sess.localAs = false := by
        rw [hpath, containsAs_singles, Bool.eq_false_iff]
        intro hc
        rcases List.mem_cons.mp (List.contains_iff_mem.mp hc) with h | h
        · omega
        · have := (hasns _ h).2; omega
      have hb : a.2.bgp.isSome = true := by rw [ha2]; rfl
      have hg : a.2.generated = false := by rw [ha2]; rfl
      have hnr : a.2.nonRouting = false := by rw [ha2]; rfl
      have hnh : a.2.nextHop = .ip a.1 := by rw [ha2]; rfl
      obtain ⟨hu, _, _, _⟩ := static_at i
      obtain ⟨r2, a2, hm2, z, himr, hzn, hza, hznh, hznr, hzb, hzk⟩ :=
        import_step hd1 hd4 hp ht1 ht4 hu hnet hb hg hnr hnh hshape hK hipol houts hloop
      have hall := List.all_eq_true.mp hwan (r2, a2) hm2
      simp only [Bool.and_eq_true] at hall
      obtain ⟨hv, hfk⟩ := hall
      rw [hv] at himr
      simp only [ite_true] at himr
      have ht3 : decide (tierOf i < 3) = false := by
        simp only [rootB, beq_iff_eq] at hroot; simp [hroot]
      refine ⟨z, by rw [← cfgOf_fin i]; exact himr, hznh, hzn, hzb, hznr, ?_, [], asns, ?_, by simp, hasns,
        fun u hu1 hu4 => by have := hcl u hu1 hu4; simp only [InClass, hpath] at this; exact this⟩
      · rw [ht3]; exact fitsK_sound hfk hzk
      · rw [hza, hpath]; simp

end Trial
