import experiments.fattree.runs.trial.Lemmas

/-!
# One update: what a router learns for the destination
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- The router's main RIB was built from offers that include all its base routes. -/
def Conn (i : Fin network.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ c ∈ network.routers[i].base, c ∈ rs

/-- The router selects a BGP route for the destination that it sends to its neighbors. -/
def Good (x : RouterState) : Prop :=
  ∃ b ∈ x.bgpBest, b.network = FatTree.dst ∧ b.isBgpRoute = true ∧
    ((Rib.ofRoutes x.main).isActive b = true ∨ (b.bgp.map (·.receivedFrom)) = some .self)

theorem conn_update (i : Fin network.size) (Y : Fin network.size → RouterState) :
    Conn i (network.system.update i Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok i Y #[] (by simp)
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  exact ⟨_, hmain, fun c hc => by simp only [Array.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))⟩

theorem resolved_of {i : Fin network.size} {x : RouterState} (hx : Conn i x) {z : Route}
    (hz : resolvesB network.routers[i] z = true) :
    resolvedIn (Rib.ofRoutes x.main) z = true := by
  obtain ⟨rs, hrs, hbase⟩ := hx
  unfold resolvedIn
  unfold resolvesB at hz
  split
  · rename_i nh hnh
    rw [hnh] at hz
    simp only [Bool.or_eq_true] at hz ⊢
    rcases hz with hz | hz
    · exact Or.inl hz
    · right
      simp only [Array.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        List.any_eq_true, List.mem_range] at hz
      obtain ⟨j, hj, ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, len, hlen, hnet⟩⟩ := hz
      have hlen' : len < 33 := hlen
      simp only [hlen', dite_true, decide_eq_true_eq] at hnet
      rw [hrs]
      exact resolvable_mainRib (mem_mainRib_min (hbase _ (Array.getElem_mem hj)) hnr ha hm)
        hnf hlen' hnet
  · rfl

theorem routerB_at (i : Fin network.size) : routerB i.val = true := by
  have h := routersB_ok
  simp only [routersB, List.all_eq_true, List.mem_range] at h
  exact h i.val i.isLt

theorem bgp_some (i : Fin network.size) :
    ∃ p, network.routers[i].bgp = some p ∧ (Bgp.ribSettings p).multipath = false := by
  have h := routerB_at i
  unfold routerB at h
  rw [Array.getElem?_eq_getElem i.isLt] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨_, h2⟩, _⟩ := h
  split at h2
  · exact ⟨_, ‹_›, by simpa using h2⟩
  · cases h2

theorem exportFromRib (i : Fin network.size) :
    network.routers[i].config.exportBgpFromBgpRib = true := by
  have h := routerB_at i
  unfold routerB at h
  rw [Array.getElem?_eq_getElem i.isLt] at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

theorem routes_of (i : Fin network.size) {m : Route} (hm : m ∈ U i.val) (hb : blk m.network = true) :
    (if i.val == 12 then m.nonRouting = false ∨
        (m.isBgpRoute = true ∧ (m.bgp.map (·.receivedFrom)) = some .self)
      else m.isBgpRoute = true ∧ m.nonRouting = false) := by
  have h := routerB_at i
  unfold routerB at h
  rw [Array.getElem?_eq_getElem i.isLt] at h
  simp only [Bool.and_eq_true, Array.all_eq_true'] at h
  have := h.2 m hm
  rw [hb] at this
  split <;> rename_i hi <;> simp only [hi] at this <;> simpa using this

theorem dst_blk {r : Route} (h : r.network = FatTree.dst) : blk r.network = true := by
  simp [blk, h]

theorem states_eq (Y : Fin network.size → RouterState) (k : Nat) (hk : k < network.size) :
    network.states Y k = Y ⟨k, hk⟩ := by
  simp [Network.states, hk]

/-- What `hopB` gives. -/
theorem hopB_spec {i : Fin network.size} {l : BgpLink} (hc : hopB i.val l = true) :
    ∃ hk : l.sender < network.size, i.val ≠ 12 ∧
      network.routers[i].base.all (outsideB blk ·.network) = true ∧
      l.session.reverse.additionalPaths = false ∧
      ∀ m ∈ U l.sender, blk m.network = true → m.isBgpRoute = true →
        ∃ e z, Bgp.exportRoute network.routers[l.sender].config l.session.reverse m = .ok (some e) ∧
          Bgp.importRoute network.routers[i].config l.session e = .ok (some z) ∧
          resolvesB network.routers[i] z = true := by
  unfold hopB at hc
  by_cases hk : l.sender < network.size
  · rw [Array.getElem?_eq_getElem i.isLt, Array.getElem?_eq_getElem hk] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
      Array.all_eq_true', Bool.or_eq_true] at hc
    obtain ⟨⟨⟨⟨_, hi⟩, hbase⟩, hadd⟩, hall⟩ := hc
    refine ⟨hk, hi, Array.all_eq_true'.mpr hbase, hadd, fun m hm hb hbgp => ?_⟩
    rcases hall m hm with (h | h) | this
    · rw [hb] at h; cases h
    · rw [hbgp] at h; cases h
    split at this
    · rename_i e he
      split at this
      · rename_i z hz
        exact ⟨e, z, he, hz, this⟩
      · cases this
    · cases this
  · rw [Array.getElem?_eq_getElem i.isLt, Array.getElem?_eq_none (Nat.le_of_not_lt hk)] at hc
    cases hc

theorem hop (i : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[i].bgpLinks)
    (hc : hopB i.val l = true) (hk : l.sender < network.size)
    (Y : Fin network.size → RouterState) (hY : ∀ j, Inv j (Y j))
    (hgood : Good (Y ⟨l.sender, hk⟩)) (hconn : Conn i (Y i)) :
    Good (network.system.update i Y #[]) := by
  obtain ⟨_, hi12, hbase, hadd, hall⟩ := hopB_spec hc
  have hinv := inv_update i Y #[] rfl hY
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok i Y #[] (by simp)
  rw [heq] at hinv ⊢
  have hidx := index_eq i
  obtain ⟨p, hp, hmp⟩ := bgp_some i
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  let k : Fin network.size := ⟨l.sender, hk⟩
  obtain ⟨pk, hpk, _⟩ := bgp_some k
  have hk' : network.routers[l.sender]? = some network.routers[l.sender] :=
    Array.getElem?_eq_getElem hk
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk'
  rw [states_eq Y l.sender hk] at hxs
  obtain ⟨b, hb, hbn, hbgpb, hkeep⟩ := hgood
  have hbU : b ∈ U l.sender := (hY k).1 b (Array.mem_append_right _ hb) (dst_blk hbn)
  obtain ⟨e, z, he, hz, hres⟩ := hall b hbU (dst_blk hbn) hbgpb
  have hkeep' : (Rib.ofRoutes (Y k).main).isActive b = true ∨
      (network.routers[l.sender].config.exportBgpFromBgpRib = true ∧
        (b.bgp.map (·.receivedFrom)) = some .self) := by
    rcases hkeep with h | h
    · exact Or.inl h
    · exact Or.inr ⟨exportFromRib k, h⟩
  have hexm := exports_mem' hxs hpk hadd hb hkeep' he
  have hres' : resolvedIn (Rib.ofRoutes (network.states Y network.routers[i].index).main) z = true := by
    rw [hidx, states_eq Y i.val i.isLt]
    exact resolved_of hconn hres
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk' xs
    (by rw [states_eq Y l.sender hk]; exact hxs) e hexm z hz hres'
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, (importRoute_network hz).1, (exportRoute_network he).1, hbn]
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[i].index).main)
    (old := (network.states Y network.routers[i].index).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p)
      (Rib.ofRoutes (network.states Y network.routers[i].index).main)
      (network.states Y network.routers[i].index).bgp cands).2 := by
    rw [← hsel]
  rw [← hbest] at hb'
  rw [hyn] at hb'n
  -- The best path is in the main RIB.
  have hold : KeepsBlock blk (U network.routers[i].index) (network.states Y network.routers[i].index) := by
    rw [hidx]; exact inv_states Y hY _
  obtain ⟨others, hothers, hmain⟩ := step_main_block (U := U) (menu := fun _ _ => #[]) hst
    (blockCheck_at i) hbase hold (fun l _ => inv_states Y hY _) (fun l _ => inv_states Y hY _)
  rw [hp] at hmain
  simp only [exposed, hmp, Bool.not_false, ite_true] at hmain
  have hb'U : b' ∈ U i.val := hinv.1 b' (Array.mem_append_right _ hb') (dst_blk hb'n)
  have hb'r := routes_of i hb'U (dst_blk hb'n)
  have hi12' : (i.val == 12) = false := by simpa using hi12
  simp only [hi12', Bool.false_eq_true, ite_false] at hb'r
  obtain ⟨m, hm, hmn⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b', Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb', by simp [hb'r.2]⟩), hb'n, hb'r.2⟩
  have hmb : m ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib hm) with h | h
    · exact absurd (dst_blk hmn) (hothers m h)
    · exact (Array.mem_filter.mp h).1
  have hmU : m ∈ U i.val := hinv.1 m (Array.mem_append_right _ hmb) (dst_blk hmn)
  have hmr := routes_of i hmU (dst_blk hmn)
  simp only [hi12', Bool.false_eq_true, ite_false] at hmr
  refine ⟨m, hmb, hmn, hmr.1, Or.inl ?_⟩
  rw [hmain]
  exact isActive_mainRib hm

end FatTree.Irregular.K4.Trial
