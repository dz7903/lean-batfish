import experiments.fattree.runs.trial.Inv

/-! # Routes for `p` spread down the fabric -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Reasoning FatTree

variable {p : Prefix} {t : Nat}

/-- The router has a best path for `p` that is active in its main RIB. -/
def HasActive (p : Prefix) (st : RouterState) : Prop :=
  ∃ r ∈ st.bgpBest, r.network = p ∧ (Rib.ofRoutes st.main).isActive r = true

theorem main_parts (hp : External p) (i : Fin network.size) (Y : network.system.States)
    {x : Input} {st : RouterState}
    (hst : network.routers[i].step network.routers (network.states Y) x = .ok st) :
    ∃ rs, st.main = mainRib rs ∧ (∀ y ∈ st.bgpBest, y.nonRouting = false → y ∈ rs) ∧
      ∀ y ∈ rs, y.network = p → y ∈ st.bgpBest := by
  have hf := routerFacts i
  obtain ⟨bp, hbp, _, hmp⟩ := hf.bgp
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, _, hstat, hgens, _, _, hmain⟩ :=
    step_parts hst
  have hstat' : stat = #[] := by
    unfold Router.activeStatics at hstat; rw [hf.stat] at hstat
    simp [Router.collect, pure, Except.pure] at hstat; exact hstat
  have hgens' : gens = #[] := by
    unfold Router.generated at hgens; rw [hf.gen] at hgens
    simp [pure, Except.pure] at hgens; exact hgens
  have hospf' : ospfRes = (#[], #[], #[], #[], #[]) := by
    unfold Router.ospfStep at hospf; rw [hf.ospf] at hospf
    simp [pure, Except.pure] at hospf; exact hospf.symm
  have hisis' : isisRes = (#[], #[], #[]) := by
    unfold Router.isisStep at hisis; rw [hf.isis] at hisis
    simp [pure, Except.pure] at hisis; exact hisis.symm
  rw [hstat', hgens', hospf', hisis', hbp] at hmain
  have hexp : exposed (Bgp.ribSettings bp) st.bgp st.bgpBest = st.bgpBest := by
    unfold exposed; simp [hmp]
  dsimp only at hmain
  rw [hexp] at hmain
  refine ⟨_, hmain, fun y hy hnr => ?_, fun y hy hyp => ?_⟩
  · exact Array.mem_append_right _ (Array.mem_filter.mpr ⟨hy, by simp [hnr]⟩)
  · simp only [Array.mem_append, Array.not_mem_empty, or_false] at hy
    rcases hy with hy | hy
    · obtain ⟨q, hq, hc⟩ := hf.base y hy
      exact absurd hyp (ne_of_fabric hp hq hc)
    · exact (Array.mem_filter.mp hy).1


theorem active_of_best (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    (Y : network.system.States) {x : Input} (hx : Announced network p t i x)
    (hY : ∀ k, InvS p t k (Y k)) (h : ∃ r ∈ (network.system.update i Y x).bgpBest, r.network = p) :
    HasActive p (network.system.update i Y x) := by
  have hinv := inv_update hp h1 h8 i Y hx hY
  obtain ⟨st, hst, heq⟩ := update_step i Y hx
  rw [heq] at hinv h ⊢
  obtain ⟨r, hr, hrp⟩ := h
  have hU := hinv.2 r (by simp [hr]) hrp
  obtain ⟨rs, hmain, hin, hback⟩ := main_parts hp i Y hst
  obtain ⟨y, hy, hyp⟩ := mainRib_nonempty (p := p) ⟨r, hin r hr hU.2.2.2.1, hrp, hU.2.2.2.1⟩
  refine ⟨y, hback y (mem_mainRib hy) hyp, hyp, ?_⟩
  rw [hmain]
  exact isActive_mainRib hy

theorem resolved_of_conn (i : Fin network.size) {st : RouterState} (hc : Conn i st)
    {b : Route} (hb : b ∈ network.routers[i].base) {ip : Ip} (hbn : b.network = Prefix.make ip 31)
    {z : Route} (hz : z.nextHop = .ip ip) : resolvedIn (Rib.ofRoutes st.main) z = true := by
  obtain ⟨rs, hmain, hcb⟩ := hc
  obtain ⟨y, hy, hyn, hyf⟩ := hcb b hb
  unfold resolvedIn
  rw [hz]
  simp only [Bool.or_eq_true]
  right
  rw [hmain]
  exact resolvable_mainRib hy hyf (len := 31) (by decide) (by rw [hyn, hbn]; rfl)

theorem best_of_cand {i : Fin network.size} {Y : network.system.States} {x : Input}
    (hx : Announced network p t i x)
    (h : ∀ bp, network.routers[i].bgp = some bp → ∀ old oldMain cands,
      old = network.states Y network.routers[i].index → oldMain = Rib.ofRoutes old.main →
      network.routers[i].bgpCandidates network.routers bp (network.states Y) old oldMain x
        = .ok cands → ∃ y ∈ cands, y.network = p) :
    ∃ r ∈ (network.system.update i Y x).bgpBest, r.network = p := by
  obtain ⟨st, hst, heq⟩ := update_step i Y hx
  rw [heq]
  obtain ⟨bp, hbp, _⟩ := (routerFacts i).bgp
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hbp hbgp
  obtain ⟨y, hy, hyp⟩ := h bp hbp _ _ cands rfl rfl hc
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings bp)
    (main := Rib.ofRoutes (network.states Y network.routers[i].index).main)
    (old := (network.states Y network.routers[i].index).bgp) hy
  refine ⟨b, ?_, hbn.trans hyp⟩
  rw [← congrArg Prod.snd hres] at *
  exact hb

theorem recv_link (i : Fin network.size) (Y : network.system.States) {x : Input}
    (hx : Announced network p t i x) (hY : ∀ k, InvS p t k (Y k)) (hconn : Conn i (Y i))
    {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) (hs : l.sender < network.size)
    (hact : HasActive p (Y ⟨l.sender, hs⟩)) (hpass : Passes p t i l) :
    ∃ r ∈ (network.system.update i Y x).bgpBest, r.network = p := by
  refine best_of_cand hx fun bp hbp old oldMain cands hold hmain hc => ?_
  have hk : network.routers[l.sender]? = some network.routers[l.sender] :=
    Array.getElem?_eq_getElem hs
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  obtain ⟨r, hr, hrp, hra⟩ := hact
  have hU := (hY ⟨l.sender, hs⟩).2 r (by simp [hr]) hrp
  obtain ⟨e, z, he, hz, hnh⟩ := hpass hs _ hk r hU hrp
  obtain ⟨kbp, hkbp, _⟩ := (routerFacts ⟨l.sender, hs⟩).bgp
  have hlf := (routerFacts i).links l hl
  rw [states_eq Y l.sender hs] at hxs
  have hex := exports_mem hxs hkbp hlf.2.1 hr hra he
  obtain ⟨b, hb, hbn⟩ := nh_link i hl
  have hold' : old = Y i := by rw [hold, index_eq, states_eq Y i.val i.isLt]
  have hres := resolved_of_conn i hconn hb hbn hnh
  rw [← hold'] at hres
  rw [← hmain] at hres
  obtain ⟨y, hy, hkey⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs (by rw [states_eq Y l.sender hs]; exact hxs)
    e hex z hz hres
  refine ⟨y, hy, ?_⟩
  have := congrArg Prod.fst hkey
  simp only [sourceKey] at this
  rw [this, (importRoute_network hz).1, (exportRoute_network he).1, hrp]

theorem recv_wan (hp : External p) (h1 : 1 ≤ t) (h8 : t ≤ 8) (i : Fin network.size)
    (Y : network.system.States) {x : Input}
    (hx : Announced network p t i x) (hconn : Conn i (Y i)) (hi : IsCore network i) :
    ∃ r ∈ (network.system.update i Y x).bgpBest, r.network = p := by
  refine best_of_cand hx fun bp hbp old oldMain cands hold hmain hc => ?_
  obtain ⟨a, ha, hap, e, he, hea⟩ := hx.2.2 hi
  obtain ⟨e', he'⟩ : ∃ e', network.routers[i].externalPeers.find? (·.1 == a.1) = some e' := by
    cases hf : network.routers[i].externalPeers.find? (·.1 == a.1) with
    | some e' => exact ⟨e', rfl⟩
    | none =>
      have := Array.find?_eq_none.mp hf e he
      simp [hea] at this
  have he'm := Array.mem_of_find?_eq_some he'
  have he'a : e'.1 = a.1 := by simpa using Array.find?_some he'
  obtain ⟨z, hz, hnh⟩ := wan_accept hp h1 h8 i he'm (hx.1 a ha) (hx.2.1 a ha hap) hap he'a
  obtain ⟨b, hb, hbn⟩ := nh_peer i he'm
  have hold' : old = Y i := by rw [hold, index_eq, states_eq Y i.val i.isLt]
  have hres := resolved_of_conn i hconn hb hbn (he'a ▸ hnh)
  rw [← hold', ← hmain] at hres
  obtain ⟨y, hy, hkey⟩ := (bgpCandidates_mem hc).1 a ha e' he' z hz hres
  refine ⟨y, hy, ?_⟩
  have := congrArg Prod.fst hkey
  simp only [sourceKey] at this
  rw [this, (importRoute_network hz).1, hap]

end FatTree.Paths.K4.Trial
