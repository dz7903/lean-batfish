import experiments.fattree.runs.trial.Has

/-!
# The CB-roots

* *conn* at every router: after any update, the main RIB holds a route for each link's subnet
  (the base routes hold them; every route is usable for forwarding), so the neighbors'
  addresses resolve (`resolvable_mainRib`).
* *has* at a core outside `W`: the WAN announcement of `p` is imported (hypothesis `hacc`, NOT
  PROVED: see `NOTES.md`), resolves (*conn*), so it is a candidate, and `has_of_cand`.
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Theory IndexedCBGraph

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

/-- Each neighbor's address (and the WAN neighbor's) lies in the subnet of a base route. -/
theorem subnets_ok : ∀ i : Fin n,
    (∀ l ∈ (R i).bgpLinks, (R i).base.any fun y =>
      y.network == Prefix.make l.session.remoteIp y.network.len && !y.nonRouting) ∧
    (∀ e ∈ (R i).externalPeers, (R i).base.any fun y =>
      y.network == Prefix.make e.1 y.network.len && !y.nonRouting) := by
  native_decide

theorem resolvable_of_base {rs : Array Route} {base : Array Route} (hsub : ∀ y ∈ base, y ∈ rs)
    (hfwd : Every Fwd (mainRib rs)) {ip : Ip}
    (h : base.any (fun y => y.network == Prefix.make ip y.network.len && !y.nonRouting) = true) :
    Bgp.resolvable (Rib.ofRoutes (mainRib rs)) ip = true := by
  simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨y, hy, hnet, hnr⟩ := h
  obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty ⟨y, hsub y hy, rfl, hnr⟩
  refine resolvable_mainRib hy' (hfwd y' hy') (len := y.network.len.val) y.network.len.isLt ?_
  rw [hy'n]; exact hnet

theorem conn_update {p : Prefix} {S : List Nat} {v : Fin n} {Y : Fin n → RouterState} {x : Input}
    {st : RouterState} (hst : (R v).step network.routers (network.states Y) x = .ok st)
    (hinv : Inv p S v st) : Qc p v 0 st := by
  obtain ⟨_, _, stat, gens, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  have hfwd : Every Fwd st.main := hinv.2.tables.1
  rw [hmain] at hfwd
  simp only [Qc, ↓reduceIte]
  refine ⟨fun l hl => ?_, fun e he => ?_⟩
  · rw [hmain]; exact resolvable_of_base (fun y hy => by simp [hy]) hfwd ((subnets_ok v).1 l hl)
  · rw [hmain]; exact resolvable_of_base (fun y hy => by simp [hy]) hfwd ((subnets_ok v).2 e he)

theorem root_update_of {p : Prefix} (hp : External p) {S : List Nat} {W : List (Fin n)}
    (hstep : ∀ v Y x, Announced network p S W v x → (∀ w, Inv p S w (Y w)) →
      Inv p S v (network.system.update v Y x))
    (hacc : ∀ c : Fin n, ∀ ip s, (ip, s) ∈ (R c).externalPeers → ∀ a, Menu S ip a →
      a.network = p → ∃ z, Bgp.importRoute (R c).config s a = .ok (some z) ∧ z.nextHop = .ip ip)
    (r : Root n Nat) (hr : r ∈ roots W) (Y : Fin n → RouterState) (x : Input)
    (hadm : Announced network p S W r.router x) (hY : ∀ w, Inv p S w (Y w))
    (hown : ∀ j ∈ r.own, Qc p r.router j (Y r.router)) :
    Qc p r.router r.concl (network.system.update r.router Y x) := by
  have hinv := hstep r.router Y x hadm hY
  have hnh : ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
    intro a ha
    obtain ⟨net, path, cs, med, origin, h⟩ := hadm.1 a ha
    simp [h, announcement, Route.nextHopIp?]
  obtain ⟨st, hst, hupd⟩ := update_ok network step_ok' r.router Y x hnh
  rw [hupd] at hinv ⊢
  simp only [Fin.getElem_fin] at hst
  simp only [roots, connRoots, wanRoots, cores, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and] at hr
  rcases hr with ⟨v, rfl⟩ | ⟨c, ⟨hc, hcW⟩, rfl⟩
  · exact conn_update hst hinv
  · simp only at hown hadm ⊢
    have hconn := hown 0 (by simp)
    simp only [Qc, ↓reduceIte] at hconn
    have hcore : IsCore network c := by
      simp only [IsCore, hostOf, Fin.getElem_fin]
      have : tierN c.val = 2 := by simpa using hc
      unfold tierN at this
      rw [dif_pos (by with_reducible exact c.isLt)] at this
      revert this
      cases (FatTree.tier _) <;> simp
    obtain ⟨a, ha, hap, e, he, hea⟩ := hadm.2.2 hcore (by simpa using hcW)
    simp only [Fin.getElem_fin] at he
    obtain ⟨pp, hpp⟩ := Option.isSome_iff_exists.mp (bgp_ok c)
    obtain ⟨_, _, _, _, -, -, hbgp, -⟩ := step_parts hst
    obtain ⟨cands, hc', -⟩ := Router.bgpStep_cands hpp hbgp
    -- The WAN neighbor's session, as the update finds it.
    obtain ⟨e', he'⟩ : ∃ e', (R c).externalPeers.find? (·.1 == a.1) = some e' := by
      apply Option.isSome_iff_exists.mp
      rw [Array.find?_isSome]
      exact ⟨e, he, by simp [hea]⟩
    have he'm := Array.mem_of_find?_eq_some he'
    have he'1 : e'.1 = a.1 := by simpa using Array.find?_some he'
    obtain ⟨z, hz, hznh⟩ := hacc c e'.1 e'.2 he'm a.2
      ⟨by rw [he'1]; exact hadm.1 a ha, hadm.2.1 a ha hap⟩ hap
    have hXc : network.states Y (R c).index = Y c := by
      simp only [Network.states, idx_ok c]
      rw [dif_pos c.isLt]
    have hres : resolvedIn (Rib.ofRoutes (network.states Y (R c).index).main) z = true := by
      simp only [resolvedIn, hznh, hXc]
      simp [hconn.2 e' he'm]
    obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc').1 a ha e' he' z hz hres
    have hyp : y.network = p := by
      have h1 : y.network = z.network := congrArg Prod.fst hyk
      rw [h1, (Reasoning.importRoute_network hz).1, hap]
    exact has_of_cand hp hst hinv hpp hc' hy hyp

end FatTree.Exits.K40.Trial
