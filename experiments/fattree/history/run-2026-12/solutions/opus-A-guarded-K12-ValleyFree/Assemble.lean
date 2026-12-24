import experiments.fattree.spec.Properties.ValleyFree
import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Dyn

/-! The property from the checks, for any network that passes them. -/

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

section
variable {N : Network} {U : Nat → Array Route}

theorem routerB_spec {j : Fin N.size} (h : routerB N U j = true) :
    N.routers[j].index = j.val ∧ N.blockRouterCheck blk U (fun _ _ => #[]) N.routers[j] = true ∧
    fwdRouterB N.routers[j] = true ∧
    (∀ r ∈ U j, r.network = FatTree.dst → vfB N j r = true) ∧
    (if j.val = root then rootB N U j = true else childB N U j = true) := by
  simp only [routerB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hi, hb⟩, hf⟩, hv⟩, hr⟩ := h
  refine ⟨hi, hb, hf, fun r hr hrn => ?_, ?_⟩
  · simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at hv
    exact (hv r hr).resolve_left (by simp [hrn])
  · split
    · rename_i h; simp only [h, ↓reduceIte, Bool.and_eq_true] at hr; exact hr.1
    · rename_i h; simpa [h] using hr

theorem childB_spec {j : Fin N.size} (h : childB N U j = true) :
    ∃ l ∈ N.routers[j].bgpLinks, ∃ k : Fin N.size, l.sender = k.val ∧ rank N k < rank N j ∧
      (∃ pk, N.routers[k].bgp = some pk) ∧
      (∃ pj, N.routers[j].bgp = some pj ∧ (Bgp.ribSettings pj).multipath = false) ∧
      l.session.reverse.additionalPaths = false ∧
      N.routers[j].base.all (outsideB blk ·.network) = true ∧
      (∀ r ∈ U k, r.network = FatTree.dst → (r.admin = 0 → r.nonRouting = true) →
        linkOkB N j N.routers[k] l r = true) ∧
      (∀ r ∈ U j, r.network = FatTree.dst → r.nonRouting = false ∧ r.admin = 20 ∧ r.metric = 0) := by
  unfold childB at h
  obtain ⟨i, hi, h⟩ := Array.any_eq_true.mp h
  split at h
  · rename_i hs
    refine ⟨_, Array.getElem_mem hi, ⟨_, hs⟩, rfl, ?_⟩
    simp only [childLinkB, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists,
      Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨hrank, hpk⟩, hpj⟩, hap⟩, hbase⟩, hlink⟩, hUj⟩ := h
    refine ⟨hrank, hpk, ?_, hap, hbase, ?_, ?_⟩
    · split at hpj
      · rename_i pj hpj'
        exact ⟨pj, hpj', by simpa using hpj⟩
      · cases hpj
    · intro r hr hrn h0
      simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true,
        beq_iff_eq, Bool.not_eq_true'] at hlink
      rcases hlink r hr with (h1 | ⟨h2, h3⟩) | h4
      · exact absurd hrn h1
      · rw [h0 h2] at h3; cases h3
      · exact h4
    · intro r hr hrn
      simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true,
        beq_iff_eq, Bool.not_eq_true'] at hUj
      rcases hUj r hr with h1 | ⟨⟨h2, h3⟩, h4⟩
      · exact absurd hrn h1
      · exact ⟨h2, h3, h4⟩
  · cases h

theorem rootB_spec {j : Fin N.size} (h : rootB N U j = true) :
    ∃ pj, N.routers[j].bgp = some pj ∧
    N.routers[j].config.exportBgpFromBgpRib = true ∧
    N.routers[j].config.keepsAdmin = true ∧ N.routers[j].announcements = #[] ∧
    pj.aggregates = #[] ∧
    (∀ e ∈ N.routers[j].externalPeers,
      1 ≤ Bgp.adminCost e.2.localEnd.process (learnedProto e.2)) ∧
    (∀ l ∈ N.routers[j].bgpLinks,
      1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) ∧
    (∃ y ∈ N.routers[j].base, y.network = FatTree.dst ∧ y.nonRouting = false) ∧
    (∀ x ∈ U j, x.network = FatTree.dst → x.nonRouting = false →
      ∃ name mech pol y, (name, mech) ∈ bgpOrigination N.routers[j].config pj ∧
        name.bind N.routers[j].config.routingPolicies.find? = some pol ∧
        Bgp.redistribute N.routers[j].config pj pol mech x = .ok (some y) ∧
        y.network = FatTree.dst) ∧
    (∀ r ∈ U j, r.network = FatTree.dst →
      (r.bgp.map (·.receivedFrom) == some .self) = true ∨ (r.admin = 0 ∧ r.nonRouting = false)) := by
  unfold rootB at h
  dsimp only at h
  split at h
  · rename_i pj hpj
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Array.all_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hexp, hka⟩, hann⟩, hagg⟩, hext⟩, hlinks⟩, hbase⟩, horig⟩, hsel⟩ := h
    refine ⟨pj, hpj, hexp, hka, hann, hagg, hext, hlinks, ?_, ?_, ?_⟩
    · obtain ⟨i, hi, h⟩ := Array.any_eq_true.mp hbase
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      exact ⟨_, Array.getElem_mem hi, h.1, h.2⟩
    · intro x hx hxn hxnr
      have := horig x hx
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hxn, not_true_eq_false, hxnr,
        Bool.false_eq_true, or_self, false_or] at this
      unfold origB at this
      obtain ⟨⟨name, mech⟩, hm, h⟩ := List.any_eq_true.mp this
      dsimp only at h
      simp only [Fin.getElem_fin] at h hm ⊢
      cases hpol : name.bind N.routers[j.val].config.routingPolicies.find? with
      | none => simp [hpol] at h
      | some pol =>
        simp only [hpol] at h
        cases hy : Bgp.redistribute N.routers[j.val].config pj pol mech x with
        | error e => simp [hy] at h
        | ok o =>
          cases o with
          | none => simp [hy] at h
          | some y => exact ⟨name, mech, pol, y, hm, hpol, hy, by simpa [hy] using h⟩
    · intro r hr hrn
      have := hsel r hr
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, hrn, not_true_eq_false, false_or,
        Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
      simpa using this
  · cases h

end

theorem valley_free_of (N : Network) (U : Nat → Array Route) (hall : allB N U = true) :
    N.system.EventuallyStable (FatTree.Quiet N) N.init (FatTree.ValleyFree.Requirement N) := by
  simp only [allB, Bool.and_eq_true, List.all_eq_true] at hall
  obtain ⟨hc, hall⟩ := hall
  have hR : ∀ j : Fin N.size, routerB N U j = true := fun j => hall j (List.mem_finRange j)
  intro ψ hfair env henv
  have henv' : ∀ t i, env t i = #[] := henv
  have hinv : ∀ t i, Inv N U i (N.system.run ψ env N.init t i) :=
    System.run_invariant_adm _ (FatTree.Quiet N) (fun i x => Inv N U i x) N.init
      (fun i => inv_init i)
      (fun i Y x hx hY => by
        have hx : x = #[] := hx
        subst hx
        obtain ⟨st, hst, hupd⟩ := update_ok N hc i Y #[] (by simp)
        rw [hupd]
        obtain ⟨hidx, hblk, hfwd, _⟩ := routerB_spec (hR i)
        exact inv_step hidx hblk hfwd hY hst)
      ψ env henv
  have hconn : ∀ j, ∃ T, ∀ t, T ≤ t → Conn N j (N.system.run ψ env N.init t j) := by
    intro j
    refine eventually_of_updates _ ψ env _ (T := 0) (hfair.1 j) fun s _ _ => ?_
    rw [henv' s j]
    obtain ⟨st, hst, hupd⟩ := update_ok N hc j _ #[] (by simp)
    rw [hupd]
    exact conn_step hst
  have hG : ∀ n, ∀ j : Fin N.size, rank N j = n →
      ∃ T, ∀ t, T ≤ t → G N j (N.system.run ψ env N.init t j) := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro j hjn
      obtain ⟨hidx, hblk, hfwd, _, hrc⟩ := routerB_spec (hR j)
      obtain ⟨Tc, hTc⟩ := eventually_reads _ ψ env _ (hfair.2 j j) (hconn j)
      split at hrc
      · obtain ⟨pj, hpj, hexp, hka, hann, hagg, hext, hlinks, hbase, horig, hsel⟩ := rootB_spec hrc
        refine eventually_of_updates _ ψ env _ (T := Tc) (hfair.1 j) fun s hs _ => ?_
        rw [henv' s j]
        exact root_step hc hidx hblk hfwd hpj hexp hka hann hagg hext hlinks hbase horig hsel
          (fun k => hinv _ k) (hTc s (by omega))
      · obtain ⟨l, hl, k, hlk, hrank, ⟨pk, hpk⟩, ⟨pj, hpj, hmp⟩, hap, hbase, hlink, hUj⟩ :=
          childB_spec hrc
        obtain ⟨Tk, hTk⟩ := eventually_reads _ ψ env _ (hfair.2 j k) (ih _ (hjn ▸ hrank) k rfl)
        refine eventually_of_updates _ ψ env _ (T := max Tc Tk) (hfair.1 j) fun s hs _ => ?_
        rw [henv' s j]
        exact child_step hc hidx hblk hfwd hl hlk hpk hpj hmp hap hbase hlink hUj
          (fun k => hinv _ k) (hTk s (by omega)) (hTc s (by omega))
  obtain ⟨T, hT⟩ := eventually_all (P := fun j t => G N j (N.system.run ψ env N.init t j))
    fun j => hG _ j rfl
  refine ⟨T, fun t ht i => ⟨?_, fun r hr => ?_⟩⟩
  · obtain ⟨r, hr, hrn, _⟩ := hT t ht i
    exact ⟨r, hr, hrn⟩
  · obtain ⟨_, _, _, hvf, _⟩ := routerB_spec (hR i)
    have hrU : r ∈ U i := (hinv t i).1.1 r (by simp [hr.1]) (by simp [InBlock, hr.2])
    exact valleyFree_of (hvf r hrU hr.2)

end FatTree.Guarded.K12.Proof
