import experiments.fattree.runs.trial.Inv
import experiments.fattree.runs.trial.Deliv
import experiments.fattree.runs.trial.Origination
/-!
# Lemmas about one update, for the CB-graph
-/
namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

/-- A routing route of distance and metric 0 is never beaten in the main RIB. -/
theorem mem_mainRib_zero {rs : Array Route} {c : Route} (hc : c ∈ rs) (hnr : c.nonRouting = false)
    (ha : c.admin = 0) (hm : c.metric = 0) : c ∈ mainRib rs := by
  unfold mainRib LeanBatfish.bestBy
  refine mem_dedup_of_mem (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hc, by simp [hnr]⟩, ?_⟩)
  simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
  intro y _
  right
  simp [Rib.morePreferred, Rib.mainPreference, ha, hm]

/-- The converged predicates: `conn`, the main RIB holds the router's base routes, so the
addresses of its BGP neighbors resolve; `sel`, it selects a route for the destination that it
sends to its neighbors. -/
inductive Pd | conn | sel
  deriving DecidableEq, Hashable, Repr

def Q (v : Fin network.size) : Pd → RouterState → Prop
  | .conn, x => ∃ rs, x.main = mainRib rs ∧ ∀ c ∈ network.routers[v].base, c ∈ rs
  | .sel, x => ∃ r ∈ x.bgpBest, r.network = dst ∧ r.bgp.isSome = true ∧
      ((Rib.ofRoutes x.main).isActive r = true ∨ RfSelf r)

theorem resolvable_of_conn {v : Fin network.size} {x : RouterState} (h : Q v .conn x)
    {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true := by
  obtain ⟨rs, hm, hb⟩ := h
  obtain ⟨-, -, -, -, c, hc, hnr, ha, hme, hnf, hnet⟩ := (struct v).links l hl
  rw [hm]
  exact resolvable_mainRib (mem_mainRib_zero (hb c hc) hnr ha hme) hnf c.network.len.isLt hnet

/-- **The root `conn`**: every update rebuilds the main RIB from the base routes. -/
theorem conn_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Open network v x) : Q v .conn (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok network step_check v Y x (open_nextHop hx)
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  exact ⟨_, hmain, fun c hc => by simp only [Array.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))⟩

/-- A router sends, over a session without add-path, the export of each of its best paths that
is active in its main RIB, or that it originated itself. -/
theorem exports_mem' {k : Router} {ks : RouterState} {s : Bgp.Session} {xs : Array Route}
    (hx : k.exports ks s = .ok xs) {p : BgpProcess} (hp : k.bgp = some p)
    (hap : s.additionalPaths = false) {r : Route} (hr : r ∈ ks.bgpBest)
    (hkeep : (Rib.ofRoutes ks.main).isActive r = true ∨
      (k.config.exportBgpFromBgpRib = true ∧ RfSelf r)) {e : Route}
    (he : Bgp.exportRoute k.config s r = .ok (some e)) : e ∈ xs := by
  unfold Router.exports at hx
  simp only [hp] at hx
  obtain ⟨pairs, hpairs, hx⟩ := bind_ok hx
  obtain ⟨sent, hsent, hx⟩ := bind_ok hx
  obtain ⟨gens, _, hx⟩ := bind_ok hx
  simp only [pure, Except.pure, Except.ok.injEq] at hx
  subst hx
  apply mem_foldl_dedupPush
  have hpr : (r, e) ∈ pairs := by
    unfold Router.exportPairs at hpairs
    simp only [hp] at hpairs
    obtain ⟨fromRib, hfrom, hpairs⟩ := bind_ok hpairs
    have hsub : ∀ x ∈ fromRib, x ∈ pairs := by
      split at hpairs
      all_goals
        obtain ⟨fromMain, _, hpairs⟩ := bind_ok hpairs
        simp only [pure, Except.pure, Except.ok.injEq] at hpairs
        subst hpairs
        exact fun x hx => Array.mem_append_left _ hx
    refine hsub _ (collect_mem hfrom (x := r) (zs := #[(r, e)]) ?_ ?_ (by simp))
    · simp [hap, Array.mem_toList_iff, hr]
    · rcases hkeep with hact | ⟨hrib, hself⟩
      · simp [hact, he, bind, Except.bind, pure, Except.pure]
      · unfold RfSelf at hself
        simp [hrib, hself, he, bind, Except.bind, pure, Except.pure]
  refine collect_mem hsent (x := (r, e)) (zs := #[e]) (Array.mem_toList_iff.mpr hpr) ?_ (by simp)
  simp only [hap]
  rfl

end FatTree.Open.K4.Proof

namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

theorem cb_link {u v : Nat} (h : (u, v) ∈ cbLinks) : ∃ hv : v < network.size, v ≠ 12 ∧
    u < network.size ∧ u ≠ v ∧ ∃ l ∈ network.routers[v].bgpLinks, l.sender = u := by
  have := List.all_eq_true.mp cb_links _ h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Array.any_eq_true',
    beq_iff_eq] at this
  obtain ⟨⟨⟨⟨hv, h12⟩, hu⟩, huv⟩, l, hl, hs⟩ := this
  refine ⟨hv, h12, hu, huv, l, ?_, hs⟩
  simpa [getElem!_pos network.routers v hv] using hl

theorem best_fits {v : Fin network.size} {x : RouterState} (h : Inv v x) {r : Route}
    (hr : r ∈ x.bgpBest) (hn : r.network = dst) : P v.val r :=
  (Every.ofKeepsP h).2.2.1 r hr (inBlock_of_net hn)

theorem exposed_best {p : BgpProcess} (h : (Bgp.ribSettings p).multipath = false)
    (kept best : Array Route) : exposed (Bgp.ribSettings p) kept best = best := by
  simp [exposed, h]

/-- **A CB-edge**: once the sender selects a route for the destination, and the receiver's main
RIB resolves its neighbors, the receiver's update selects one too (`deliv_vc`). -/
theorem edge_update {u v : Fin network.size} (huv : (u.val, v.val) ∈ cbLinks)
    (Y : Fin network.size → RouterState) (x : Input) (hx : Open network v x)
    (hY : ∀ w, Inv w (Y w)) (hsrc : Q u .sel (Y u)) (hown : Q v .conn (Y v)) :
    Q v .sel (network.system.update v Y x) := by
  obtain ⟨_, h12, -, -, l, hl, hlu⟩ := cb_link huv
  replace hl : l ∈ network.routers[v].bgpLinks := hl
  obtain ⟨st, hst, heq⟩ := update_ok network step_check v Y x (open_nextHop hx)
  rw [heq]
  have hinv : Inv v st := heq ▸ inv_update v Y x hx hY
  have hidx := index_eq v
  have hs := struct v
  obtain ⟨p, hp, -, hmp⟩ := hs.bgp
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  rw [hidx, states_fin] at hc
  -- The sender's route and its delivery.
  obtain ⟨rr, hrr, hnet, hsome, hkeep⟩ := hsrc
  have hPu := best_fits (hY u) hrr hnet
  have hk : network.routers[l.sender]? = some network.routers[u] := by
    rw [hlu]; simp
  have hmem : baseSpec l v.val ∈ delivTable.links :=
    List.mem_filter.mpr ⟨mem_links hl, by simp [baseSpec, hlu, huv]⟩
  have ht : Triple (transfer (Staged.configAt snapshot l.sender) (Staged.configAt snapshot v.val)
      l.session rr) True
      (fun o => ∃ z, o = some z ∧ (z.network = dst ∧ z.nextHop = .ip l.session.remoteIp))
      (fun _ => False) := by
    exact deliv_vc _ hmem rr (fun q hq => by cases hq; exact hnet)
      ⟨hsome, by show P l.sender rr; rw [hlu]; exact hPu⟩
  rw [hlu, ← config_eq u, ← config_eq v] at ht
  obtain ⟨e, he, z, hz, hzn, hzh⟩ := through_of_triple ht
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hsu := struct u
  obtain ⟨pu, hpu, -, -⟩ := hsu.bgp
  rw [hlu, states_fin] at hxs
  have hex : e ∈ xs := exports_mem' hxs hpu (hs.links l hl).1 hrr
    (hkeep.imp id fun h => ⟨hsu.fromRib, h⟩) he
  have hres' : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    simp [resolvedIn, hzh, resolvable_of_conn hown hl]
  have hxs' : network.routers[u].exports (network.states Y l.sender) l.session.reverse = .ok xs := by
    rw [hlu, states_fin]; exact hxs
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs' e hex z hz hres'
  have hyn : y.network = dst := by
    have := congrArg Prod.fst hyk; simp only [sourceKey] at this; rw [this, hzn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
      cands).2 := by
    rw [hidx, states_fin] at hres; rw [← hres]
  rw [← hbest] at hb
  rw [hyn] at hbn
  have hbnr := P_nonRouting (best_fits hinv hb hbn) h12
  -- The main RIB: the routes in the block it is offered are the best paths.
  have hbase : network.routers[v].base.all (outsideB block ·.network) = true := by
    refine Array.all_eq_true'.mpr fun c hc => ?_
    have := Array.all_eq_true'.mp hs.base c hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with h | ⟨⟨h, _⟩, _⟩
    · exact h
    · exact absurd h h12
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP hst (brp v) hbase
    (by rw [hidx, states_fin]; exact hY v)
    (by intro l hl; rw [hs.ospfLinks] at hl; simp at hl)
    (by intro l hl; rw [hs.isisLinks] at hl; simp at hl)
  simp only [hp, exposed_best hmp] at hmain
  obtain ⟨y', hy', hy'n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbn, hbnr⟩
  have hy'b : y' ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib hy') with h | h
    · exact absurd (inBlock_of_net hy'n) (hoth y' h)
    · exact (Array.mem_filter.mp h).1
  refine ⟨y', hy'b, hy'n, ?_, Or.inl ?_⟩
  · rcases P_bgp (best_fits hinv hy'b hy'n) with ⟨-, -, h⟩ | ⟨h, -⟩
    · exact absurd h h12
    · exact h
  · rw [hmain]; exact isActive_mainRib hy'

end FatTree.Open.K4.Proof

namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

/-- **The root `sel` at `edge0_0`**: once its main RIB holds its connected route to the
destination, every update originates and selects its own route (`orig12_deliver`), and every
candidate is one of its own routes (`Pb12`). -/
theorem root12_update (i : Fin network.size) (hi : i.val = 12)
    (Y : Fin network.size → RouterState) (x : Input) (hx : Open network i x)
    (hY : ∀ w, Inv w (Y w)) (hown : Q i .conn (Y i)) :
    Q i .sel (network.system.update i Y x) := by
  obtain ⟨h12lt, hf, hext, hconn⟩ := facts12
  have hi' : i = ⟨12, h12lt⟩ := Fin.ext hi
  subst hi'
  obtain ⟨st, hst, heq⟩ := update_ok network step_check _ Y x (open_nextHop hx)
  rw [heq]
  have hidx := index_eq ⟨12, h12lt⟩
  have hs := struct ⟨12, h12lt⟩
  have hcfg := config_eq ⟨12, h12lt⟩
  obtain ⟨p, hp, hagg, -⟩ := hs.bgp
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  rw [hidx, states_fin] at hc hres
  simp only [Fin.getElem_fin] at hp hc hres hidx hs hcfg hext hconn hf hown ⊢
  rw [hp] at hf
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hf
  obtain ⟨⟨⟨hr, ha⟩, hred⟩, hind⟩ := hf
  -- The connected route to the destination is in the main RIB, and is originated.
  obtain ⟨c, hcb, hcp⟩ := Array.any_eq_true'.mp hconn
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at hcp
  obtain ⟨⟨⟨⟨⟨⟨hcn, hcbgp⟩, hcg⟩, hcpr⟩, hcnr⟩, hca⟩, hcm⟩ := hcp
  obtain ⟨rs, hmr, hbr⟩ := hown
  have hcmain : c ∈ (Y ⟨12, h12lt⟩).main := by
    rw [hmr]; exact mem_mainRib_zero (hbr c hcb) hcnr hca hcm
  have ht := orig12_deliver p hr ha c hcn hcbgp hcg hcpr
  obtain ⟨o, ho, z, rfl, hzn⟩ := of_triple_ok ht
  have hnm : (some "~BGP_REDISTRIBUTION_POLICY:default~", OriginMechanism.redistribute) ∈
      bgpOrigination network.routers[12].config p := by
    simp [bgpOrigination, hs.fromRib, hred]
  have hpol : (some "~BGP_REDISTRIBUTION_POLICY:default~").bind
      network.routers[12].config.routingPolicies.find? = some pol12 := by
    rw [hcfg, ← cfg12_eq]; exact pol12_eq
  rw [cfg12_eq, ← hcfg] at ho
  obtain ⟨y, hy, hyn⟩ := cands_originated hc hnm hpol hcmain ho
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y ⟨12, h12lt⟩).main) (old := (Y ⟨12, h12lt⟩).bgp) hy
  rw [hyn, hzn] at hbn
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  rw [← hres] at hb
  -- Every candidate is one of `edge0_0`'s own routes.
  have hfits := bgpCandidates_fits (Q := Pb12) (Pold := P 12) (Pk := P) (M := M 12) hc
    hs.announcements hagg
    (fun name mech hnm pol hpol x hx hin =>
      fitsOpt_mono (origination ⟨12, h12lt⟩ p hp name mech hnm pol hpol x hx hin) fun z hz => hz.2)
    (fun ip s hs' => by simp [Array.isEmpty_iff] at hext; rw [hext] at hs'; simp at hs')
    (fun l hl _ _ => (hs.links l hl).1) (fun l hl _ _ => (hs.links l hl).2.1)
    (fun l hl k hk x hx hin => (send_fits ⟨12, h12lt⟩ hl hk hx hin).mono fun z hz => by
      simpa [Pk] using hz)
    (Every.ofKeepsP (hY ⟨12, h12lt⟩)).1 (fun _ _ _ => trivial)
    (fun l hl => by
      rw [states_lt Y (hs.links l hl).2.2.1]; exact (Every.ofKeepsP (hY _)).1)
    (fun l hl => by
      rw [states_lt Y (hs.links l hl).2.2.1]; exact (Every.ofKeepsP (hY _)).2.2.1)
  have hPb := hfits b hbc (inBlock_of_net hbn)
  exact ⟨b, hb, hbn, (Pb12_bgp hPb).1, Or.inr hPb.2.2.2.2⟩

end FatTree.Open.K4.Proof
