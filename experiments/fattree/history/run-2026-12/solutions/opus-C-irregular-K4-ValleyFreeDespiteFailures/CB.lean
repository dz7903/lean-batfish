import experiments.fattree.runs.trial.Invariant
import experiments.fattree.runs.trial.VF
import experiments.fattree.runs.trial.Moves

/-!
# The converges-before graph

Converged predicates, for router `v`:

* `Q v 1`: the next hops of `v`'s BGP neighbors resolve in its main RIB (its connected routes);
  a CB-root of every router;
* `Q 12 2`: `edge0_0`'s main RIB has its connected route to the destination; a CB-root;
* `Q v 0`: `v` has a best path for the destination that it sends to its neighbors; a CB-root
  at `edge0_0` (from `Q 12 2`), and a CB-edge over every link up from `edge0_0` to the cores and
  down from there (with `Q v 1` of the receiver).
-/

namespace FatTree.Irregular.K4.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
  LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Reasoning Std.WP

/-- A best path for the destination that the router in state `X` sends: one with BGP
attributes, active in its main RIB or originated by the router. -/
def Sends (X : RouterState) (y : Route) : Prop :=
  y ∈ X.bgpBest ∧ y.network = FatTree.dst ∧ (∃ a, y.bgp = some a) ∧
    ((Rib.ofRoutes X.main).isActive y = true ∨ ∃ a, y.bgp = some a ∧ a.receivedFrom = .self)

/-- The converged predicates. -/
def Q (v : Fin network.size) : Nat → RouterState → Prop
  | 0, X => ∃ y, Sends X y
  | 1, X => ∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true
  | _, X => ∃ c ∈ X.main, c.network = FatTree.dst ∧ c.bgp = none ∧ c.protocol = .connected ∧
      c.generated = false

theorem states_eq (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

/-! ## The candidates of a router fit its interface, with BGP attributes at `edge0_0` -/

theorem cands_fit (v : Fin network.size) (Y : Fin network.size → RouterState)
    (hY : ∀ w, Inv w (Y w)) {p : BgpProcess} (hp : network.routers[v].bgp = some p)
    {cands : Array Route}
    (hc : network.routers[v].bgpCandidates network.routers p (network.states Y)
      (network.states Y network.routers[v].index)
      (Rib.ofRoutes (network.states Y network.routers[v].index).main) #[] = .ok cands) :
    Every (FitsP blk (fun z => P v.val z ∧ BS v.val z)) cands := by
  obtain ⟨_, _, hagg, -, -, -⟩ := bgp_some v
  have h := bgpCandidates_fits (Q := fun z => P network.routers[v].index z ∧
      BS network.routers[v].index z) (Pold := P network.routers[v].index) (Pk := P)
    (M := fun _ _ => False) hc (announcements_ok v)
    (by obtain ⟨p', hp', hagg', -⟩ := bgp_some v; rw [hp] at hp'; cases hp'; exact hagg')
    (origination_ok' v p hp) (by intro ip s hs; rw [externalPeers_nil v] at hs; simp at hs)
    (fun l hl _ _ => (link_facts hl).1) (fun l hl _ _ => (link_facts hl).2.2.1)
    (fun l hl k hk x hx hxin => by rw [index_eq]; exact send_ok' v hl hk x hx hxin)
    (Every.ofKeepsP (states_keeps hY _)).1 (by simp)
    (fun l _ => (Every.ofKeepsP (states_keeps hY _)).1)
    (fun l _ => (Every.ofKeepsP (states_keeps hY _)).2.2.1)
  rw [index_eq] at h
  exact h

/-! ## CB-roots -/

theorem conn_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : x = #[]) (hY : ∀ w, Inv w (Y w)) : Q v 1 (network.system.update v Y x) := by
  obtain ⟨st, hst, heq, -⟩ := step_inv v Y x hx hY
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro l hl
  have hb := base_ok v
  simp only [baseB, Bool.and_eq_true] at hb
  obtain ⟨c, hc, hcp⟩ := Array.any_eq_true'.mp (Array.all_eq_true'.mp hb.2 l hl)
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hcp
  obtain ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, hnet⟩ := hcp
  rw [hmain]
  simp only [Fin.getElem_fin] at hc
  exact resolvable_mainRib (mem_mainRib_zero (by simp [hc]) hnr ha hm) hnf (by decide) hnet

def v12 : Fin network.size := ⟨12, by rw [size_eq]; decide⟩

theorem base_update (Y : Fin network.size → RouterState) (x : Input)
    (hx : x = #[]) (hY : ∀ w, Inv w (Y w)) : Q v12 2 (network.system.update v12 Y x) := by
  obtain ⟨st, hst, heq, -⟩ := step_inv v12 Y x hx hY
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨h12, hb⟩ := base12
  obtain ⟨c, hc, hcp⟩ := Array.any_eq_true'.mp hb
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq,
    Option.isNone_iff_eq_none] at hcp
  obtain ⟨⟨⟨⟨⟨⟨ha, hm⟩, hnr⟩, hbn⟩, hprot⟩, hg⟩, hnet⟩ := hcp
  refine ⟨c, ?_, hnet, hbn, hprot, hg⟩
  rw [hmain]
  exact mem_mainRib_zero (by simp [v12, hc]) hnr ha hm

theorem redist_pol : ∃ pol,
    (configAt snapshot 12).routingPolicies.find? redistName = some pol := by
  cases h : (configAt snapshot 12).routingPolicies.find? redistName with
  | none =>
    have : ((configAt snapshot 12).routingPolicies.find? redistName).isSome = true := by
      native_decide
    rw [h] at this; cases this
  | some pol => exact ⟨pol, rfl⟩

theorem sel12_update (Y : Fin network.size → RouterState) (x : Input)
    (hx : x = #[]) (hY : ∀ w, Inv w (Y w)) (hown : Q v12 2 (Y v12)) :
    Q v12 0 (network.system.update v12 Y x) := by
  obtain ⟨st, hst, heq, hinv⟩ := step_inv v12 Y x hx hY
  rw [heq]
  subst hx
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨p, hp, _, _, hred, _⟩ := bgp_some v12
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgpStep
  obtain ⟨c, hcm, hcn, hcb, hcp, hcg⟩ := hown
  obtain ⟨pol, hpol⟩ := redist_pol
  obtain ⟨o, ho, z, rfl, hzn⟩ := of_triple_ok (origin_delivers p pol hpol c hcb hcn hcg hcp)
  have hidx : network.routers[v12].index = 12 := index_eq v12
  have hcfg : network.routers[v12].config = configAt snapshot 12 := cfg_eq v12
  have hcm' : c ∈ (network.states Y network.routers[v12].index).main := by
    rw [hidx]; exact (states_eq Y v12) ▸ hcm
  obtain ⟨y, hy, hyn⟩ := bgpCandidates_orig hc hred (by rw [hcfg]; exact hpol) hcm'
    (by rw [hcfg]; exact ho)
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hy
  have hb' : b ∈ st.bgpBest := by rw [← hres] at hb; exact hb
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hbdst : b.network = FatTree.dst := hbn.trans (hyn.trans hzn)
  have hfit := cands_fit v12 Y hY hp hc b hbc (by simp [InBlock, blk, hbdst])
  obtain ⟨hP, a, ha⟩ := hfit
  have hA := B_some hP.2 ha
  exact ⟨b, hb', hbdst, ⟨a, ha⟩, Or.inr ⟨a, ha, hA.2.2.2.2⟩⟩

/-! ## CB-edges -/

theorem wanted_ne12 (u : Nat) : wanted u 12 = false := by
  simp [wanted]

theorem edge_update (u v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hs : l.sender = u.val) (hw : wanted u.val v.val = true)
    (Y : Fin network.size → RouterState) (x : Input) (hx : x = #[]) (hY : ∀ w, Inv w (Y w))
    (hsrc : Q u 0 (Y u)) (hown : Q v 1 (Y v)) : Q v 0 (network.system.update v Y x) := by
  have hv : v.val ≠ 12 := by
    intro h; rw [h, wanted_ne12] at hw; cases hw
  obtain ⟨st, hst, heq, hinv⟩ := step_inv v Y x hx hY
  rw [heq]
  subst hx
  obtain ⟨y, hy, hyn, ⟨a, ha⟩, hkeep⟩ := hsrc
  -- The sender's route fits its interface, and the link delivers it.
  have hPy : P u.val y := (Every.ofKeepsP (hY u)).2.2.1 y hy (by simp [InBlock, blk, hyn])
  have ht := vc_of v hl false 2 (Or.inr (Or.inr ⟨rfl, rfl, hs ▸ hw⟩)) y hyn
    (by rw [hs]; exact ⟨hPy.1, a, ha, B_some hPy.2 ha⟩)
  obtain ⟨e, he, z, hz, hzP, hznh⟩ := through_of_triple (Q := fun z => P v.val z ∧
    z.nextHop = .ip l.session.remoteIp) ht
  -- The receiver's update.
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨p, hp, _, hmp, _, _⟩ := bgp_some v
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgpStep
  have hsz := (link_facts hl).2.2.2.1
  have hk : network.routers[l.sender]? = some network.routers[u] := by
    rw [Array.getElem?_eq_getElem hsz]; simp [hs]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  obtain ⟨pu, hpu, -⟩ := bgp_some u
  have hcu : network.routers[u].config = configAt snapshot l.sender := by rw [cfg_eq u, hs]
  have hyu : y ∈ (network.states Y l.sender).bgpBest := by
    rw [hs, states_eq]; exact hy
  have hex : e ∈ xs := exports_mem_keep hxs hpu (link_facts hl).1 hyu
    (by
      rw [hs, states_eq]
      rcases hkeep with h | h
      · exact Or.inl h
      · exact Or.inr ⟨exportBgpFromBgpRib_ok u, h⟩)
    (by rw [hcu]; exact he)
  have hres' : resolvedIn (Rib.ofRoutes (network.states Y network.routers[v].index).main) z = true := by
    unfold resolvedIn
    rw [hznh, index_eq, states_eq]
    simp [hown l hl]
  have hz' : Bgp.importRoute network.routers[v].config l.session e = .ok (some z) := by
    rw [cfg_eq v]; exact hz
  obtain ⟨y', hy', hsk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hex z hz' hres'
  have hzn : z.network = FatTree.dst := by
    rw [(importRoute_network hz).1, (exportRoute_network he).1, hyn]
  have hy'n : y'.network = FatTree.dst := by
    have := congrArg Prod.fst hsk
    simp only [sourceKey] at this
    rw [this, hzn]
  -- It selects a route for the destination, which its main RIB holds.
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty hy'
  have hb' : b ∈ st.bgpBest := by rw [← hres] at hb; exact hb
  have hbdst : b.network = FatTree.dst := hbn.trans hy'n
  have hPb : P v.val b := (Every.ofKeepsP hinv).2.2.1 b hb' (by simp [InBlock, blk, hbdst])
  have hbase : network.routers[v].base.all (outsideB blk ·.network) = true := by
    have hb := base_ok v
    simp only [baseB, Bool.and_eq_true] at hb
    refine Array.all_eq_true'.mpr fun y hy => ?_
    have := Array.all_eq_true'.mp hb.1 y hy
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · exact h
    · exact absurd h.1.1.1 hv
  obtain ⟨others, hothers, hmain⟩ := step_main_blockP hst (blockRouter v) hbase
    (states_keeps hY _) (fun l hl => by rw [ospfLinks_nil v] at hl; simp at hl)
    (fun l hl => by rw [isisLinks_nil v] at hl; simp at hl)
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmp]
  rw [hp] at hmain
  simp only [hexp] at hmain
  have hnrb := (B_ne12 hPb.2 hv).1
  obtain ⟨y'', hy''m, hy''n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, by simp [hb', hnrb], hbdst, hnrb⟩
  have hy''o := mem_mainRib hy''m
  have hy''b : y'' ∈ st.bgpBest := by
    rcases Array.mem_append.mp hy''o with h | h
    · exact absurd (by simp [InBlock, blk, hy''n]) (hothers y'' h)
    · exact (Array.mem_filter.mp h).1
  have hPy'' : P v.val y'' := (Every.ofKeepsP hinv).2.2.1 y'' hy''b (by simp [InBlock, blk, hy''n])
  refine ⟨y'', hy''b, hy''n, (B_ne12 hPy''.2 hv).2, Or.inl ?_⟩
  rw [hmain]
  exact isActive_mainRib hy''m

end FatTree.Irregular.K4.VF
