import experiments.fattree.runs.trial.Has

/-!
# The CB-edges

`edge_update_of`: over a down link open to the tenants, once the sender selected an active
route for `p` and the receiver resolves its neighbors' addresses, the receiver selects an active
route for `p`. The sender exports its best path (`exports_mem`); the `deliver` table (solver,
hypothesis `hdel`, proved in `VcDeliver.lean`) says the receiver imports it with the sender's
address as next hop; that address resolves (*conn*), so it is a candidate (`bgpCandidates_mem`),
and `has_of_cand` concludes.
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Theory IndexedCBGraph

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

/-- Every down link of `incoming` is a link of the network, with its label. -/
theorem incoming_ok : ∀ v : Fin n, ∀ x ∈ incoming[v.val]!, ∃ l ∈ (R v).bgpLinks,
    l.sender = x.1 ∧ isDown x.1 v.val = true ∧ closedLbl v.val x.1 = x.2 ∧
    x.2.all (fun t => decide (1 ≤ t ∧ t ≤ 8)) = true := by native_decide

theorem noneOf_of {S : List Nat} {r : Route} (h : ForTenants S r) (hb : ∃ a, r.bgp = some a) :
    ∀ C : List Nat, C.all (fun t => decide (1 ≤ t ∧ t ≤ 8)) = true → openB (norm S) C = true →
      NoneOf C r
  | [], _, _ => trivial
  | t :: C, hr, ho => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp only [openB, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at ho
    refine ⟨?_, noneOf_of h hb C hr.2 ho.2⟩
    have hts : t ∉ S := by
      intro hts
      have : (norm S).contains t = true := by
        simp only [norm, List.contains_eq_mem, decide_eq_true_eq, List.mem_filter, List.mem_range]
        exact ⟨by omega, by simpa using hts⟩
      rw [this] at ho
      cases ho.1
    have := tenantIs_of h hb hr.1.1 hr.1.2
    simpa [hts] using this

theorem edge_update_of {p : Prefix} (hp : External p) {S : List Nat} {W : List (Fin n)}
    (hdel : ∀ l ∈ (table deliverLinks).links, (table deliverLinks).Vc l)
    (hstep : ∀ v Y x, Announced network p S W v x → (∀ w, Inv p S w (Y w)) →
      Inv p S v (network.system.update v Y x))
    (e : Edge n Nat) (he : e ∈ edgesN (norm S)) (Y : Fin n → RouterState) (x : Input)
    (hadm : Announced network p S W e.dst x) (hY : ∀ w, Inv p S w (Y w))
    (hsrc : Qc p e.src e.prem (Y e.src)) (hown : ∀ j ∈ e.own, Qc p e.dst j (Y e.dst)) :
    Qc p e.dst e.concl (network.system.update e.dst Y x) := by
  simp only [edgesN, List.mem_flatMap, List.mem_filterMap] at he
  obtain ⟨v, -, ⟨u, C⟩, hmem, hsome⟩ := he
  split at hsome
  · rename_i hu
    cases hsome
    simp only [downEdge] at hsrc hown ⊢
    have hconn := hown 0 (by simp)
    simp only [Qc, ↓reduceIte] at hconn
    simp only [Qc, Nat.one_ne_zero, ↓reduceIte] at hsrc
    obtain ⟨r, hr, hrp, hact⟩ := hsrc
    -- The new state.
    have hinv := hstep v Y x hadm hY
    have hnh : ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
      intro a ha
      obtain ⟨net, path, cs, med, origin, h⟩ := hadm.1 a ha
      simp [h, announcement, Route.nextHopIp?]
    obtain ⟨st, hst, hupd⟩ := update_ok network step_ok' v Y x hnh
    rw [hupd] at hinv ⊢
    simp only [Fin.getElem_fin] at hst
    obtain ⟨pp, hpp⟩ := Option.isSome_iff_exists.mp (bgp_ok v)
    obtain ⟨_, _, _, _, -, -, hbgp, -⟩ := step_parts hst
    obtain ⟨cands, hc, -⟩ := Router.bgpStep_cands hpp hbgp
    -- The link.
    obtain ⟨l, hl, hls, hdown, hlbl, hrange⟩ := incoming_ok v (u, C) hmem
    simp only at hls hdown hlbl hrange
    obtain ⟨hlt, hadd, -, -⟩ := links_ok v l hl
    have hk : network.routers[l.sender]? = some (R ⟨l.sender, hlt⟩) := by
      simp only [R]
      exact Array.getElem?_eq_getElem _
    obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
    have hXu : network.states Y l.sender = Y ⟨u, hu.1⟩ := by
      simp only [Network.states, hls]
      rw [dif_pos hu.1]
    have hXv : network.states Y (R v).index = Y v := by
      simp only [Network.states, idx_ok v]
      rw [dif_pos v.isLt]
    -- The sender's best path, in its interface.
    have hPr : P S u r := (Every.ofKeepsP (hY ⟨u, hu.1⟩).1).2.2.1 r hr (by simp [InBlock, block, hrp])
    have hbr : ∃ a, r.bgp = some a := by obtain ⟨-, -, a, ha, -⟩ := hPr.1; exact ⟨a, ha⟩
    -- The deliver table.
    have hin : (LinkSpec.mk u v.val l.session false (.deliver (tierN u) (closedLbl v.val u)
        (groupOf v.val l.session)) : LinkSpec Lbl) ∈ (table deliverLinks).links := by
      simp only [table, deliverLinks, downLinks, List.mem_map, List.mem_filter]
      refine ⟨(u, v.val, l.session), ⟨?_, hdown⟩, rfl⟩
      rw [← hls]
      exact mem_allLinks hl
    have hvc := hdel _ hin r (by simp [table])
      ⟨hPr.1, by rw [hlbl]; exact noneOf_of hPr.2 hbr C hrange hu.2⟩
    obtain ⟨ex, hex, z, hz, hznh⟩ := Smt.through_of_triple hvc
    -- It is exported, imported, and resolves.
    have hkcfg : (R ⟨l.sender, hlt⟩).config = cfgOf u := by rw [cfg_ok]; simp [hls]
    have hkbgp : ∃ kp, (R ⟨l.sender, hlt⟩).bgp = some kp :=
      Option.isSome_iff_exists.mp (bgp_ok _)
    obtain ⟨kp, hkp⟩ := hkbgp
    have hexm : ex ∈ xs := by
      refine exports_mem hxs hkp hadd (r := r) ?_ ?_ ?_
      · rw [hXu]; exact hr
      · rw [hXu]; exact hact
      · rw [hkcfg]; exact hex
    have hzv : Bgp.importRoute (R v).config l.session ex = .ok (some z) := by
      rw [cfg_ok v]; exact hz
    have hres : resolvedIn (Rib.ofRoutes (network.states Y (R v).index).main) z = true := by
      simp only [resolvedIn, hznh, hXv]
      simp [hconn.1 l hl]
    obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs ex hexm z hzv hres
    have hyp : y.network = p := by
      have h1 : y.network = z.network := congrArg Prod.fst hyk
      rw [h1, (Reasoning.importRoute_network hz).1, (Reasoning.exportRoute_network hex).1, hrp]
    exact has_of_cand hp hst hinv hpp hc hy hyp
  · cases hsome

end FatTree.Exits.K40.Trial
