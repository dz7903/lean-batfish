import experiments.fattree.runs.trial.Inv
import experiments.fattree.runs.trial.Select

/-!
# The converges-before graph

Each router has two converged predicates: `false`, the addresses of its BGP neighbors resolve in
its main RIB (and `edge0_0`'s main RIB holds its connected route to the destination), and `true`, it selects a route for the destination that
it sends on (active in its main RIB, or originated by itself). The roots: every router reaches
`false` in any update; `edge0_0` reaches `true` from its own `false` (it originates the
destination). The edges: along the valley-free tree `deliverPairs`, a router reaches `true`
from its neighbor's `true` and its own `false`.
-/

namespace FatTree.Guarded.K4.VF
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory
open LeanBatfish.Theory.IndexedCBGraph Std.WP LeanBatfish.Reasoning

/-- The invariant. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP block (P v.val) x

/-- The converged predicates. -/
def Q (v : Fin network.size) : Bool → RouterState → Prop
  | false, x => (∀ l ∈ network.routers[v].bgpLinks,
        Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
      (v.val = 12 → ∃ c ∈ x.main, c.network = FatTree.dst ∧ c.bgp = none ∧ c.protocol = .connected)
  | true, x => ∃ r ∈ x.bgpBest, r.network = FatTree.dst ∧ r.bgp.isSome = true ∧
      ((Rib.ofRoutes x.main).isActive r = true ∨ r.bgp.map (·.receivedFrom) = some .self)

/-- Router `n`. -/
def fin (n : Nat) : Fin network.size := ⟨n % network.size, Nat.mod_lt _ (by rw [size_eq]; decide)⟩

def roots : List (Root network.size Bool) :=
  (List.finRange network.size).map (fun v => { router := v, concl := false }) ++
    [{ router := i12, own := [false], concl := true }]

def edges : List (Edge network.size Bool) :=
  deliverPairs.map fun (u, v) => { src := fin u, prem := true, dst := fin v, own := [false], concl := true }

theorem edges_ok : ∀ e ∈ edges, e.src ≠ e.dst ∧ e.dst.val ≠ 12 ∧
    (network.routers[e.dst].bgpLinks.any (·.sender == e.src.val)) = true ∧
    deliverPairs.contains (e.src.val, e.dst.val) = true := by native_decide

theorem connected_ok : ∀ v : Fin network.size, connected roots edges v true = true := by native_decide

theorem pol12 : ∃ pol, network.routers[i12].config.routingPolicies.find?
    "~BGP_REDISTRIBUTION_POLICY:default~" = some pol := by
  have : (network.routers[i12].config.routingPolicies.find?
    "~BGP_REDISTRIBUTION_POLICY:default~").isSome = true := by native_decide
  exact Option.isSome_iff_exists.mp this

/-! ## One update -/

theorem update_eq (v : Fin network.size) (Y : Fin network.size → RouterState) :
    ∃ st, network.routers[v].step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y #[] = st :=
  update_ok network stepCheck_ok v Y #[] (by simp)

/-- The candidates of a router's BGP RIB are in its interface, with BGP attributes. -/
theorem cands_fit (i : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) {p : BgpProcess} (hp : network.routers[i].bgp = some p)
    {cands : Array Route}
    (h : network.routers[i].bgpCandidates network.routers p (network.states Y)
      (network.states Y network.routers[i].index)
      (Rib.ofRoutes (network.states Y network.routers[i].index).main) #[] = .ok cands) :
    Every (FitsP block (Pc i.val)) cands := by
  have hpl := plain' i
  have hold := hY i
  have hc := blockRouter i
  rw [← index_eq i]
  refine bgpCandidates_fits (Pold := P network.routers[i].index) (Pk := P) (M := M network.routers[i].index)
    h hc.bgp.announcements (hc.bgp.aggregates p hp) (origination i p hp) ?_ hc.bgp.addPaths hc.bgp.generated
    (send i) ?_ (by simp) ?_ ?_
  · intro ip s hs; rw [hpl.externalPeers] at hs; simp at hs
  · rw [index_eq, states_eq]; exact (Every.ofKeepsP hold).1
  · intro l hl
    have hlt := (senders_lt i l hl).1
    have := states_eq Y ⟨l.sender, hlt⟩
    simp only at this
    rw [this]; exact (Every.ofKeepsP (hY _)).1
  · intro l hl
    have hlt := (senders_lt i l hl).1
    have := states_eq Y ⟨l.sender, hlt⟩
    simp only at this
    rw [this]; exact (Every.ofKeepsP (hY _)).2.2.1

/-- A router's best paths are among the candidates of its update. -/
theorem best_cands (i : Fin network.size) (Y : Fin network.size → RouterState) {st : RouterState}
    (h : network.routers[i].step network.routers (network.states Y) #[] = .ok st) :
    ∃ p cands, network.routers[i].bgp = some p ∧
      network.routers[i].bgpCandidates network.routers p (network.states Y)
        (network.states Y network.routers[i].index)
        (Rib.ofRoutes (network.states Y network.routers[i].index).main) #[] = .ok cands ∧
      (st.bgp, st.bgpBest) = selectBgp (Bgp.ribSettings p)
        (Rib.ofRoutes (network.states Y network.routers[i].index).main)
        (network.states Y network.routers[i].index).bgp cands := by
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts h
  obtain ⟨p, hp, _⟩ := (plain' i).bgp
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨p, cands, hp, hc, heq⟩

/-! ## The roots -/

theorem root_conn (v : Fin network.size) (Y : Fin network.size → RouterState) :
    Q v false (network.system.update v Y #[]) := by
  obtain ⟨st, h, heq⟩ := update_eq v Y
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  have hbase : ∀ c ∈ network.routers[v].base, c.admin = 0 → c.metric = 0 → c.nonRouting = false →
      c ∈ st.main := by
    intro c hc ha hm hnr
    rw [hmain]
    refine mem_mainRib_zero ?_ ha hm hnr
    simp only [Array.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))
  refine ⟨fun l hl => ?_, fun h12 => ?_⟩
  · have hconn := conn v
    simp only [connB, Array.all_eq_true', Array.any_eq_true', Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at hconn
    obtain ⟨c, hc, ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, hnet⟩⟩ := hconn l hl
    have hcm := hbase c hc ha hm hnr
    rw [hmain] at hcm ⊢
    exact resolvable_mainRib hcm hnf (by decide) hnet
  · have hv : v = i12 := Fin.ext h12
    subst hv
    obtain ⟨c₀, hc₀, hc₀n, hc₀b, hc₀p⟩ := base_dst
    obtain ⟨-, -, -, -, ha, hm, hnr⟩ := base_block i12 c₀ hc₀ (by simp [block, hc₀n])
    exact ⟨c₀, hbase c₀ hc₀ ha hm hnr, hc₀n, hc₀b, hc₀p⟩


theorem root_sel12 (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w))
    (hown : Q i12 false (Y i12)) : Q i12 true (network.system.update i12 Y #[]) := by
  obtain ⟨st, h, heq⟩ := update_eq i12 Y
  rw [heq]
  obtain ⟨p, cands, hp, hc, hsel⟩ := best_cands i12 Y h
  have hfit := cands_fit i12 Y hY hp hc
  obtain ⟨c₀, hc₀, hc₀n, hc₀b, hc₀p⟩ := hown.2 rfl
  have hold : c₀ ∈ (network.states Y network.routers[i12].index).main := by
    rw [index_eq, states_eq]; exact hc₀
  obtain ⟨p', hp', hid, hadm, hred, hind⟩ := bgp12
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
  obtain ⟨pol, hpol⟩ := pol12
  have hpol' := hpol
  rw [config_eq] at hpol'
  have ht := origin_deliver p hid hadm pol hpol' c₀ hc₀n hc₀b hc₀p
  obtain ⟨o, ho, hos⟩ := of_triple_ok ht
  obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.mp hos
  have hexp : network.routers[(i12 : Fin network.size).val].config.exportBgpFromBgpRib = true :=
    (plain' i12).exportBgpFromBgpRib
  have ho' : Bgp.redistribute (configAt snapshot (i12 : Fin network.size).val) p pol .redistribute c₀ =
      .ok (some y) := ho
  have hcand : ∃ y' ∈ cands, y'.network = FatTree.dst := by
    unfold Router.bgpCandidates at hc
    obtain ⟨originated, horig, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    obtain ⟨_, _, hc⟩ := bind_ok hc
    simp only [pure, Except.pure, Except.ok.injEq] at hc
    subst hc
    have hy : y ∈ originated := by
      have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
          (if network.routers[i12].config.exportBgpFromBgpRib = true then
            [(p.redistributionPolicy, OriginMechanism.redistribute),
              (p.independentNetworkPolicy, OriginMechanism.network)]
          else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
        simp [hexp]
      obtain ⟨zs, hzs⟩ := collect_each horig hmem
      refine collect_mem horig hmem hzs ?_
      simp only [hred, Option.bind_some, hpol] at hzs
      refine collect_mem hzs (x := c₀) (Array.mem_toList_iff.mpr hold) (zs := #[y]) ?_ (by simp)
      rw [config_eq]
      simp [ho', bind, Except.bind, pure, Except.pure]
    have hnet : y.network = FatTree.dst := (LeanBatfish.Reasoning.redistribute_network ho).trans hc₀n
    obtain ⟨y', hy', hy'n⟩ := localBest_nonempty (p := p) hy
    obtain ⟨y'', hy'', hk⟩ := evictSameSource_source
      (Array.mem_append_left _ (Array.mem_append_left _ hy'))
    refine ⟨y'', hy'', ?_⟩
    have := congrArg Prod.fst hk
    simp only [sourceKey] at this
    rw [this, hy'n, hnet]
  obtain ⟨y', hy', hy'n⟩ := hcand
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[i12].index).main)
    (old := (network.states Y network.routers[i12].index).bgp) hy'
  have hb' : b ∈ st.bgpBest := by
    rw [show st.bgpBest = (st.bgp, st.bgpBest).2 from rfl, hsel]; exact hb
  have hbc := hfit b (mem_selectBgp (Or.inr hb)) (by simp [InBlock, block, hbn, hy'n])
  refine ⟨b, hb', hbn.trans hy'n, hbc.2, Or.inr ?_⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hbc.2
  have hrf := hbc.1.2.2.2.2
  simp only [show (i12 : Fin network.size).val = 12 from rfl, ↓reduceIte] at hrf
  simp [ha, hrf a ha]


/-! ## The edges -/

theorem base_outside (v : Fin network.size) (hv : v.val ≠ 12) :
    network.routers[v].base.all (outsideB block ·.network) = true := by
  simp only [Array.all_eq_true', outsideB, Bool.not_eq_true']
  intro c hc
  cases hb : block c.network with
  | false => rfl
  | true => exact absurd (base_block v c hc hb).1 hv

theorem resolves (v : Fin network.size) (Y : Fin network.size → RouterState)
    (hown : Q v false (Y v)) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    Bgp.resolvable (Rib.ofRoutes (network.states Y network.routers[v].index).main)
      l.session.remoteIp = true := by
  rw [index_eq, states_eq]
  exact hown.1 l hl

theorem edge_sel (e : Edge network.size Bool) (he : e ∈ edges) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) (hsrc : Q e.src true (Y e.src)) (hown : Q e.dst false (Y e.dst)) :
    Q e.dst true (network.system.update e.dst Y #[]) := by
  obtain ⟨-, hv12, hlk, hd⟩ := edges_ok e he
  obtain ⟨l, hl, hls⟩ : ∃ l ∈ network.routers[e.dst].bgpLinks, l.sender = e.src.val := by
    simp only [Array.any_eq_true, beq_iff_eq] at hlk
    obtain ⟨i, hi, hsi⟩ := hlk
    exact ⟨_, Array.getElem_mem hi, hsi⟩
  -- What the source selects, and what it delivers.
  obtain ⟨b, hb, hbn, hbs, hka⟩ := hsrc
  have hPb : P l.sender b := by
    rw [hls]; exact (Every.ofKeepsP (hY e.src)).2.2.1 b hb (by simp [InBlock, block, hbn])
  have hd' : deliverPairs.contains (l.sender, e.dst.val) = true := by rw [hls]; exact hd
  obtain ⟨o, ho, hos, honh⟩ := of_triple_ok (deliver_triple e.dst hl hd' hPb hbs hbn)
  obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.mp hos
  simp only [Option.map_some, Option.some.injEq] at honh
  obtain ⟨e', hexp, himp⟩ := ok_of_transfer ho
  -- The update.
  obtain ⟨st, h, heq⟩ := update_eq e.dst Y
  rw [heq]
  obtain ⟨p, cands, hp, hc, hsel⟩ := best_cands e.dst Y h
  have hk : network.routers[l.sender]? = some network.routers[e.src] := by
    rw [hls]; exact Array.getElem?_eq_getElem e.src.isLt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hX : network.states Y l.sender = Y e.src := by rw [hls]; exact states_eq Y e.src
  rw [hX] at hxs
  obtain ⟨pu, hpu, _, _⟩ := (plain' e.src).bgp
  have hap := ((plain' e.dst).links l hl).1
  have hexpU := (plain' e.src).exportBgpFromBgpRib
  have he'' : Bgp.exportRoute network.routers[e.src].config l.session.reverse b = .ok (some e') := by
    rw [config_eq e.src, ← hls]; exact hexp
  have hmem := exports_mem' hxs hpu hap hb (hka.imp id fun h => ⟨hexpU, h⟩) he''
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[e.dst].index).main) z = true := by
    unfold resolvedIn
    rw [honh]
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact Or.inr (resolves e.dst Y hown hl)
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs (by rw [hX]; exact hxs) e' hmem z
    (by rw [config_eq e.dst]; exact himp) hres
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, (importRoute_network himp).1, (exportRoute_network hexp).1, hbn]
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[e.dst].index).main)
    (old := (network.states Y network.routers[e.dst].index).bgp) hy
  have hb'best : b' ∈ st.bgpBest := by
    rw [show st.bgpBest = (st.bgp, st.bgpBest).2 from rfl, hsel]; exact hb'
  -- The new state keeps the invariant.
  have hinv := inv_step e.dst Y hY h
  have hPb' : P e.dst.val b' := (Every.ofKeepsP hinv).2.2.1 b' hb'best
    (by simp [InBlock, block, hb'n, hyn])
  have hnr' : b'.nonRouting = false := by
    have := hPb'.2.2.2.2
    simpa [hv12] using this
  -- The main RIB.
  have hpl := plain' e.dst
  obtain ⟨pv, hpv, _, hmulti⟩ := hpl.bgp
  obtain rfl : p = pv := Option.some.inj (hp.symm.trans hpv)
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP (M := M) (P := P) h (blockRouter e.dst)
    (base_outside e.dst hv12) (by rw [index_eq, states_eq]; exact hY e.dst)
    (by rw [hpl.ospfLinks]; simp) (by rw [hpl.isisLinks]; simp)
  replace hmain : st.main = mainRib (others ++ st.bgpBest.filter (!·.nonRouting)) := by
    rw [hmain]
    split
    · rename_i p' hp'
      obtain rfl : p' = p := Option.some.inj (hp'.symm.trans hp)
      unfold exposed
      simp [hmulti]
    · rename_i hn
      exact absurd (hn.symm.trans hp) (by simp)
  obtain ⟨y2, hy2, hy2n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b', Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb'best, by simp [hnr']⟩),
      hb'n.trans hyn, hnr'⟩
  have hy2b : y2 ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_of_mainRib hy2) with h2 | h2
    · exact absurd (by simp [InBlock, block, hy2n]) (hoth y2 h2)
    · exact (Array.mem_filter.mp h2).1
  have hPy2 : P e.dst.val y2 := (Every.ofKeepsP hinv).2.2.1 y2 hy2b (by simp [InBlock, block, hy2n])
  refine ⟨y2, hy2b, hy2n, ?_, Or.inl ?_⟩
  · have := isBgp_of_P hv12 hPy2
    simp only [Route.isBgpRoute, Bool.and_eq_true] at this
    exact this.1
  · rw [hmain]; exact isActive_mainRib (hmain ▸ hy2)

end FatTree.Guarded.K4.VF
