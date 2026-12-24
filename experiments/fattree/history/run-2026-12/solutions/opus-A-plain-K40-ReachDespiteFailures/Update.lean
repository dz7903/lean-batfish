import experiments.fattree.runs.trial.Inv

set_option linter.unusedSimpArgs false

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

variable {P : Params}

/-- A route received from a neighbor never reaches `edge0_0`'s candidates. -/
theorem recv_not_e00 (hH : Hyps P) {i : Fin P.N.size} {l : BgpLink}
    (hl : l ∈ P.N.routers[i.val].bgpLinks) (hi : i = P.e00) {L : List Nat} (hok : okN P.dist L)
    (hD : P.D l.sender ≤ L.length) (hnot : rAsN P.N i.val ∉ (rAsN P.N l.sender :: L)) : False := by
  have hL := (hH.routers i).links l hl
  have hne : (⟨l.sender, hL.lt⟩ : Fin P.N.size) ≠ P.e00 := by
    intro h; subst hi; exact hL.ne (congrArg Fin.val h)
  have hpos := (hH.routers ⟨l.sender, hL.lt⟩).distPos hne
  have hLne : L ≠ [] := by intro h; subst h; simp at hD hpos; omega
  have := okN_last hH.dist0 hok hLne
  subst hi
  exact hnot (List.mem_cons_of_mem _ this)

/-- The candidates for the destination: `edge0_0`'s own route, or routes received. -/
theorem cand_class (hH : Hyps P) (i : Fin P.N.size) (Y : Fin P.N.size → RouterState)
    (hY : ∀ j : Fin P.N.size, Inv P j.val (Y j)) {cands : Array Route}
    (hc : P.N.routers[i.val].bgpCandidates P.N.routers (procOf P.N.routers[i.val]) (P.N.states Y)
      (Y i) (Rib.ofRoutes (Y i).main) #[] = .ok cands) {y : Route} (hy : y ∈ cands)
    (hdst : y.network = P.dst) :
    (i = P.e00 ∧ y = P.y0) ∨
    (∃ l ∈ P.N.routers[i.val].bgpLinks, ∃ L, okN P.dist L ∧ P.D l.sender ≤ L.length ∧
      (∃ w ∈ (P.N.states Y l.sender).bgpBest, w.network = P.dst ∧ w.asPath = pathOf L) ∧
      RecvShape l y (rAsN P.N l.sender :: L) ∧ rAsN P.N i.val ∉ (rAsN P.N l.sender :: L)) := by
  have hR := hH.routers i
  rcases cands_from hc hy with
    ⟨name, mech, pol, hnm, hpol, x, hx, hr⟩ | ⟨a, ha, _⟩ | ⟨l, hl, k, hk, xs, hxs, x, hx, hyi⟩ |
      ⟨a, ha, _⟩ | ⟨ys, hys, hyy⟩
  · left
    have hxn : x.network = P.dst := by rw [← redistribute_network hr, hdst]
    rcases (hY i).1 x hx hxn with hb | hb
    · rw [redistribute_bgpRoute hb] at hr; cases hr
    rw [baseOf_fin] at hb
    obtain ⟨rfl, rfl⟩ := hR.baseDst x hb hxn
    simp only [origPolicies, hR.ribExport, ite_true, List.mem_cons, List.mem_nil_iff, or_false,
      Prod.mk.injEq] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hH.pol0] at hpol
      cases hpol
      rw [hH.redist] at hr
      exact ⟨rfl, (Option.some.inj (Except.ok.inj hr)).symm⟩
    · rw [hR.noNet] at hpol; cases hpol
  · have := hR.noAnn; simp only [Array.isEmpty_iff] at this; rw [this] at ha; simp at ha
  · right
    exact ⟨l, hl, recv_facts hH Y hY hl hk hxs hx hyi hdst⟩
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys y hyy
    have := hR.noAgg; simp only [Array.isEmpty_iff] at this; rw [this] at ha; simp at ha

/-- Updates succeed. -/
theorem update_eq (hH : Hyps P) (i : Fin P.N.size) (Y : Fin P.N.size → RouterState) :
    ∃ st, P.N.routers[i.val].step P.N.routers (P.N.states Y) #[] = .ok st ∧
      P.N.system.update i Y #[] = st := by
  obtain ⟨st, h1, h2⟩ := update_ok P.N hH.stepCheck i Y #[] (by simp)
  exact ⟨st, h1, h2⟩

/-- **The invariant is kept by every update.** -/
theorem inv_update (hH : Hyps P) (i : Fin P.N.size) (Y : Fin P.N.size → RouterState)
    (hY : ∀ j : Fin P.N.size, Inv P j.val (Y j)) : Inv P i.val (P.N.system.update i Y #[]) := by
  obtain ⟨st, hs, hst⟩ := update_eq hH i Y
  rw [hst]
  obtain ⟨cands, hc, hbest, hmain⟩ := step_struct (hH.routers i) Y hs
  have hB : ∀ y ∈ st.bgpBest, y.network = P.dst → GoodR P i.val y := by
    intro y hy hdst
    rw [hbest] at hy
    have hyc := mem_selectBgp (Or.inr hy)
    rcases cand_class hH i Y hY hc hyc hdst with ⟨rfl, rfl⟩ | ⟨l, hl, L, hok, hD, _, hsh, hnot⟩
    · refine ⟨hH.y0gen, ?_⟩
      have h1 := hH.y0bgp
      have h2 := hH.y0path
      cases hb : P.y0.bgp with
      | none => rw [hb] at h1; cases h1
      | some a =>
        rw [hb] at h1 h2
        refine ⟨a, [], rfl, Option.some.inj h1, Option.some.inj h2, trivial, ?_, fun _ => rfl⟩
        simp [hH.distE]
    · have hL := (hH.routers i).links l hl
      obtain ⟨b, hb, _, _, _, _, hcomm, hpath⟩ := hsh.bgp
      refine ⟨hsh.gen, b, _, hb, hcomm, hpath, ⟨hD, hok⟩, ?_, ?_⟩
      · have := hL.tri; simp; omega
      · intro hi
        exact (recv_not_e00 hH hl (Fin.ext hi) hok hD hnot).elim
  refine ⟨?_, hB⟩
  intro m hm hmd
  rw [hmain] at hm
  rcases Array.mem_append.mp (mem_mainRib hm) with hm | hm
  · right; rw [baseOf_fin]; exact hm
  · left
    have hm := (Array.mem_filter.mp hm).1
    obtain ⟨hg, a, _, hb, _⟩ := hB m hm hmd
    simp [Route.isBgpRoute, hb, hg]

/-- The main RIB after an update has, for each base route of distance 0, a base route of its
network. -/
def Init (P : Params) (i : Fin P.N.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ b ∈ P.N.routers[i.val].base, b.admin = 0 → b.nonRouting = false →
    ∃ m ∈ x.main, m ∈ P.N.routers[i.val].base ∧ m.network = b.network

theorem init_update (hH : Hyps P) (i : Fin P.N.size) (Y : Fin P.N.size → RouterState) :
    Init P i (P.N.system.update i Y #[]) := by
  obtain ⟨st, hs, hst⟩ := update_eq hH i Y
  rw [hst]
  obtain ⟨cands, hc, hbest, hmain⟩ := step_struct (hH.routers i) Y hs
  have hR := hH.routers i
  have hadm := bgpCandidates_admin hc hR.keepsAdmin
    (by have := hR.noAnn; simpa using this) (by have := hR.noAgg; simpa using this) (m := 1)
    (by have := hR.noExt; simp only [Array.isEmpty_iff] at this; rw [this]; simp)
    (fun l hl => (hR.links l hl).admin)
  refine ⟨_, hmain, ?_⟩
  intro b hb hb0 hbnr
  have hbr : b ∈ (P.N.routers[i.val].base ++ st.bgpBest.filter (!·.nonRouting)).filter
      (!·.nonRouting) := Array.mem_filter.mpr ⟨Array.mem_append_left _ hb, by simp [hbnr]⟩
  obtain ⟨m, hm, hmn, hmp⟩ := bestBy_least (key := Rib.mainPreference) hbr
  have hm' : m ∈ mainRib (P.N.routers[i.val].base ++ st.bgpBest.filter (!·.nonRouting)) := hm
  refine ⟨m, by rw [hmain]; exact hm', ?_, hmn⟩
  rcases Array.mem_append.mp (mem_mainRib hm') with hm2 | hm2
  · exact hm2
  · exfalso
    obtain ⟨hm3, hm4⟩ := Array.mem_filter.mp hm2
    rw [hbest] at hm3
    have := hadm m (mem_selectBgp (Or.inr hm3)) (by simpa using hm4)
    have h5 := le_of_morePreferred hmp
    simp [Rib.mainPreference, hb0] at h5
    omega

end FatTreeProof
