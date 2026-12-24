import experiments.fattree.spec.open.k20.Model
import experiments.fattree.spec.Properties.ReachOriginDespiteFailures
import LeanBatfishLib
import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Lemmas

/-!
# RF for the fat tree with 20 pods under `open`, by a converges-before graph

The CB-graph (`SystemCBGraph` of `network.system`):

* **Invariant**: every route a router holds for the destination is one of `U v`, the routes
  computed in `Data` (`KeepsBlock`). Updates keep it (`step_block`): what a peer outside the
  network announces for the destination is rejected by the cores' import policy, so the input
  can be dropped (`step_filter`).
* **Predicates**: `conn` (the router's connected routes are in its main RIB) and `has` (the
  router selects a route for the destination).
* **Roots**: `conn` at every router; `has` at `edge0_0`, from its connected route.
* **Edges**: `has` over each BGP link whose export and import of every route of `U` for the
  destination succeed (`edgeOkB`), given `conn` of the receiver.

Every edge router ends 10 link-disjoint chains (`chainsOk`), so the conclusion comes from
`SystemCBGraph.eventuallyStable_chains` with 9 failed links. Every route of `U` for the
destination was originated by `edge0_0`.
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph

/-! ## The checks, one by one -/

theorem allOk_parts : ok1 = true ∧ ok2 = true ∧ ok3 = true ∧ ok4 = true ∧ ok5 = true ∧
    ok6 = true ∧ ok7 = true := by
  have h := allOk_true
  unfold allOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem rt_mem (i : Fin network.size) : rt network i ∈ network.routers :=
  Array.getElem_mem _

theorem ok2' : (List.finRange network.size).all (fun i => sessOkB i.val (rt network i)) = true := by
  have := allOk_parts.2.1; unfold ok2 at this; exact this

theorem ok7' : targets.all (fun f => chainsOk cbRoots cbEdges 9 f.1 f.2 (cert f)) = true := by
  have := allOk_parts.2.2.2.2.2.2; unfold ok7 at this; exact this

theorem sess (i : Fin network.size) : sessOkB i.val (rt network i) = true := by
  have h := List.all_eq_true.mp ok2' i
  exact h (List.mem_finRange i)

theorem index_eq (i : Fin network.size) : (rt network i).index = i.val := by
  have h := sess i
  simp only [sessOkB, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1

theorem ann_empty (i : Fin network.size) : (rt network i).announcements = #[] := by
  have h := sess i
  simp only [sessOkB, Bool.and_eq_true] at h
  exact Array.isEmpty_iff.mp h.1.1.2

theorem bgp_some (i : Fin network.size) :
    ∃ p, (rt network i).bgp = some p ∧ p.aggregates = #[] := by
  have h := sess i
  simp only [sessOkB, Bool.and_eq_true] at h
  have h := h.1.2
  split at h
  · rename_i p hp
    exact ⟨p, hp, Array.isEmpty_iff.mp h⟩
  · cases h

theorem links_ok (i : Fin network.size) {l : BgpLink} (hl : l ∈ (rt network i).bgpLinks) :
    l.sender ≠ i.val ∧ l.sender < network.size ∧ l.session.reverse.additionalPaths = false ∧
      l.session.reverse.advertiseInactive = true := by
  have h := sess i
  simp only [sessOkB, Bool.and_eq_true, Array.all_eq_true'] at h
  have := h.2 l hl
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Bool.not_eq_true'] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem conn_ok (i : Fin network.size) : connOkB (rt network i) = true := by
  have := Array.all_eq_true'.mp (by have := allOk_parts.2.2.1; unfold ok3 at this; exact this) _ (rt_mem i)
  simp only [Bool.and_eq_true] at this
  exact this.1

theorem wan_ok (i : Fin network.size) : wanOkB (rt network i) = true := by
  have := Array.all_eq_true'.mp (by have := allOk_parts.2.2.1; unfold ok3 at this; exact this) _ (rt_mem i)
  simp only [Bool.and_eq_true] at this
  exact this.2

theorem block_ok (i : Fin network.size) :
    network.blockRouterCheck blk U (fun _ _ => #[]) (rt network i) = true :=
  Array.all_eq_true'.mp (by have := allOk_parts.2.2.2.2.1; unfold ok5 at this; exact this) _ (rt_mem i)

theorem fromOrigin_of_B {r : Route} (h : fromOriginB r = true) : FromOrigin r := by
  unfold fromOriginB at h
  unfold FromOrigin
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    split at h
    · rename_i re hre
      exact ⟨re, hre, h⟩
    · cases h

theorem fromOrigin_U {i : Nat} {x : Route} (hx : x ∈ U i) (hn : x.network = dst) :
    FromOrigin x := by
  apply fromOrigin_of_B
  have h := allOk_parts.2.2.2.2.2.1
  unfold ok6 at h
  unfold U at hx
  unfold Array.getD at hx
  split at hx
  · rename_i hi
    have := Array.all_eq_true'.mp (Array.all_eq_true'.mp h _ (Array.getElem_mem hi)) x hx
    simpa [blk, hn] using this
  · simp at hx

/-! ## Reading states -/

theorem states_fin {N : Network} (Y : Fin N.size → RouterState) (i : Fin N.size) :
    N.states Y i.val = Y i := by
  unfold Network.states
  simp

theorem states_keeps {N : Network} {Y : Fin N.size → RouterState}
    (hY : ∀ w : Fin N.size, KeepsBlock blk (U w) (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlock_empty

/-! ## What comes from outside -/

theorem nextHop_of_open {N : Network} {v : Fin N.size} {x : Input} (hx : Open N v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨n, p, c, m, o, h⟩ := hx a ha
  rw [h]
  rfl

/-- A router that passes `wanOkB` rejects every announcement for the destination from outside. -/
theorem wan_rejects {r : Router} (hw : wanOkB r = true) {a : Ip × Route}
    (ha : ∃ n asPath comms med origin, a.2 = announcement a.1 n asPath comms med origin)
    (hn : a.2.network = dst) {e : Ip × Bgp.Session} (he : e ∈ r.externalPeers) :
    Bgp.importRoute r.config e.2 a.2 = .ok none := by
  obtain ⟨n, asPath, comms, med, origin, h2⟩ := ha
  have hw' := Array.all_eq_true'.mp hw e he
  split at hw'
  · rename_i P hP
    simp only [Bool.and_eq_true] at hw'
    obtain ⟨hrej, hL⟩ := hw'
    split at hL
    · rename_i L hLf
      obtain ⟨ip, rt⟩ := a
      simp only at h2 hn
      subst h2
      have hn' : n = dst := hn
      unfold Bgp.importRoute
      simp only [announcement]
      by_cases hc : Bgp.AsPath.containsAs asPath e.2.localAs = true
      · simp [hc, pure, Except.pure]
      · simp only [hc, Bool.false_eq_true, ite_false, Route.nextHopIp?]
        simp only [bind, Except.bind, pure, Except.pure]
        rw [hP]
        have key := process_rejectFirst
          (ctx := Bgp.policyContext r.config e.2 .in
            (announcement ip n asPath comms med origin)) hrej hLf
          (by show L.permits n = true; rw [hn']; exact hL)
        simp only [announcement] at key
        simp only [key]
        rfl
    · cases hL
  · cases hw'

/-! ## The CB-graph's invariant -/

def Inv (v : Fin network.size) (X : RouterState) : Prop := KeepsBlock blk (U v) X

def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn, X => (∀ l ∈ (rt network v).bgpLinks,
      Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
      (∀ b ∈ (rt network v).base, b.network = dst → b ∈ X.main)
  | .has, X => ∃ r ∈ X.bgpBest, r.network = dst ∧ r.protocol ≠ .connected

theorem update_eq (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : Open network v x) : ∃ st, (rt network v).step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network (by have := allOk_parts.1; unfold ok1 at this; exact this) v Y x (nextHop_of_open hx)

theorem inv_update (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : Open network v x) (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_eq v Y x hx
  rw [hupd]
  let p : Ip × Route → Bool := fun a => !blk a.2.network
  have hst' : (rt network v).step network.routers (network.states Y) (x.filter p) = .ok st := by
    rw [step_filter p]
    · exact hst
    · intro a ha hpa e he _
      exact wan_rejects (wan_ok v) (hx a ha) (by simpa [p, blk] using hpa) he
  have hk := step_block hst' (block_ok v) (states_keeps hY _)
    (by
      intro a ha hin
      have := (Array.mem_filter.mp ha).2
      simp only [p, Bool.not_eq_true'] at this
      exact absurd hin (by simp [InBlock, this]))
    (fun _ _ => states_keeps hY _) (fun _ _ => states_keeps hY _) (fun _ _ => states_keeps hY _)
  unfold Inv
  rw [index_eq v] at hk
  exact hk

/-! ## The roots -/

theorem conn_update (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : Open network v x) : Q v .conn (network.system.update v Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_eq v Y x hx
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hc := conn_ok v
  simp only [connOkB, Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true'] at hc
  refine ⟨fun l hl => ?_, fun b hb hbn => ?_⟩
  · obtain ⟨b, hb, hbc⟩ := hc.1 l hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hbc
    obtain ⟨⟨⟨⟨hnr, hnf⟩, ha⟩, hm⟩, hnet⟩ := hbc
    rw [hmain]
    exact resolvable_mainRib (mainRib_of_zero (by simp [hb]) hnr ha hm) hnf
      b.network.len.isLt hnet
  · have := hc.2 b hb
    simp only [bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      beq_iff_eq, Bool.not_eq_true'] at this
    rcases this with h | ⟨⟨ha, hm⟩, hnr⟩
    · exact absurd hbn h
    · rw [hmain]
      exact mainRib_of_zero (by simp [hb]) hnr ha hm

/-- What a router's BGP RIB selects from: the candidates. -/
theorem best_of_cand {r : Router} {p : BgpProcess} (hp : r.bgp = some p)
    {X : Nat → RouterState} {input : Input} {st : RouterState}
    (hst : r.step network.routers X input = .ok st) :
    ∃ cands, r.bgpCandidates network.routers p X (X r.index) (Rib.ofRoutes (X r.index).main)
      input = .ok cands ∧ ∀ c ∈ cands, ∃ b ∈ st.bgpBest, b ∈ cands ∧ b.network = c.network := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨cands, hc, fun c hc => ?_⟩
  have : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main)
      (X r.index).bgp cands).2 := by rw [← hsel]
  rw [this]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (X r.index).main) (old := (X r.index).bgp) hc
  exact ⟨b, hb, mem_selectBgp (Or.inr hb), hbn⟩

theorem orig_cand {r : Router} {p : BgpProcess} {X : Nat → RouterState} {old : RouterState}
    {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates network.routers p X old oldMain input = .ok cands)
    {b : Route} (hb : b ∈ old.main) {name : Option String} {mech : OriginMechanism}
    (hnm : (name, mech) ∈ bgpOrigination r.config p) {pol : RoutingPolicy}
    (hpol : name.bind r.config.routingPolicies.find? = some pol) {z : Route}
    (hz : Bgp.redistribute r.config p pol mech b = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hzo : z ∈ originated := by
    obtain ⟨zs, hzs⟩ := collect_each horig hnm
    refine collect_mem horig hnm hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := b) (zs := #[z]) (Array.mem_toList_iff.mpr hb)
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y, hy, hyn⟩ := localBest_network (p := p) hzo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source
    (rs := localBest p originated ++ _ ++ aggs) (Array.mem_append_left _ (Array.mem_append_left _ hy))
  refine ⟨y', hy', ?_⟩
  have : y'.network = y.network := congrArg Prod.fst hk
  rw [this, hyn]

theorem orig_ok : ∃ h : e00 < network.size, origOkB (rt network ⟨e00, h⟩) = true := by
  have h := allOk_parts.2.2.2.1
  unfold ok4 at h
  split at h
  · rename_i r hr
    obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hr
    refine ⟨hlt, ?_⟩
    unfold rt
    simp only [Fin.getElem_fin, hget]
    exact h
  · cases h

theorem has_root (h : e00 < network.size) (Y : network.system.States) (x : Input)
    (hx : Open network ⟨e00, h⟩ x) (hconn : Q ⟨e00, h⟩ .conn (Y ⟨e00, h⟩)) :
    Q ⟨e00, h⟩ .has (network.system.update ⟨e00, h⟩ Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_eq ⟨e00, h⟩ Y x hx
  rw [hupd]
  obtain ⟨h', ho⟩ := orig_ok
  unfold origOkB at ho
  split at ho
  · rename_i p hp
    obtain ⟨b, hb, hbo⟩ := Array.any_eq_true'.mp ho
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at hbo
    obtain ⟨hbn, ⟨name, mech⟩, hnm, hrd⟩ := hbo
    split at hrd
    · rename_i pol hpol
      split at hrd
      · rename_i z hz
        simp only [beq_iff_eq] at hrd
        obtain ⟨cands, hc, hbest⟩ := best_of_cand hp hst
        have hold : network.states Y (rt network ⟨e00, h⟩).index = Y ⟨e00, h⟩ := by
          rw [index_eq]; exact states_fin Y ⟨e00, h⟩
        rw [hold] at hc
        obtain ⟨y, hy, hyn⟩ := orig_cand hc (hconn.2 b hb hbn) hnm hpol hz
        obtain ⟨b', hb', hbc, hbn'⟩ := hbest y hy
        obtain ⟨_, hp2, hagg⟩ := bgp_some ⟨e00, h⟩
        rw [hp] at hp2; cases hp2
        exact ⟨b', hb', by rw [hbn', hyn, hrd], cand_protocol hc (ann_empty _) hagg hbc⟩
      · cases hrd
    · cases hrd
  · cases ho

/-! ## The edges -/

theorem mem_cbEdges {e : Edge network.size Idx} (he : e ∈ cbEdges) :
    ∃ l ∈ (rt network e.dst).bgpLinks, l.sender = e.src.val ∧ edgeOkB (rt network e.dst) l = true ∧
      e.prem = .has ∧ e.own = [.conn] ∧ e.concl = .has := by
  unfold cbEdges at he
  obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp he
  unfold edgesOf at he
  obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp he
  split at hle
  · rename_i hlt
    split at hle
    · rename_i hok
      simp only [Option.some.injEq] at hle
      subst hle
      obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
      have hjv' : rt network ⟨j, by simpa using hj⟩ = v := by
        unfold rt; simpa using hjv
      have hidx := index_eq ⟨j, by simpa using hj⟩
      rw [hjv'] at hidx
      have hdst : (⟨v.index, hlt.2⟩ : Fin network.size) = ⟨j, by simpa using hj⟩ := by
        ext; exact hidx
      refine ⟨l, ?_, rfl, ?_, rfl, rfl, rfl⟩
      · simp only [hdst, hjv']; exact Array.mem_toList_iff.mp hl
      · simp only [hdst, hjv']; exact hok
    · cases hle
  · cases hle

theorem edge_ne' {e : Edge network.size Idx} (he : e ∈ cbEdges) : e.src ≠ e.dst := by
  obtain ⟨l, hl, hls, _⟩ := mem_cbEdges he
  intro heq
  apply (links_ok e.dst hl).1
  rw [hls, heq]

theorem has_edge {e : Edge network.size Idx} (he : e ∈ cbEdges) (Y : network.system.States)
    (x : Input) (hx : Open network e.dst x) (hY : ∀ w, Inv w (Y w))
    (hsrc : Q e.src .has (Y e.src)) (hconn : Q e.dst .conn (Y e.dst)) :
    Q e.dst .has (network.system.update e.dst Y x) := by
  obtain ⟨l, hl, hls, hok, _⟩ := mem_cbEdges he
  obtain ⟨st, hst, hupd⟩ := update_eq e.dst Y x hx
  rw [hupd]
  obtain ⟨p, hp, hagg⟩ := bgp_some e.dst
  obtain ⟨cands, hc, hbest⟩ := best_of_cand hp hst
  have hold : network.states Y (rt network e.dst).index = Y e.dst := by
    rw [index_eq]; exact states_fin Y e.dst
  rw [hold] at hc
  -- The route the source selects, one of `U`.
  obtain ⟨r, hr, hrn, hrp⟩ := hsrc
  have hrU : r ∈ U e.src := (hY e.src).1 r (by simp [hr]) (by simp [InBlock, blk, hrn])
  -- Its export and import.
  unfold edgeOkB at hok
  split at hok
  · cases hok
  · rename_i k hk
    have hrx := Array.all_eq_true'.mp hok r (by rw [hls]; exact hrU)
    have hrp' : (r.protocol == .connected) = false := by simpa using hrp
    simp only [blk, hrn, beq_self_eq_true, Bool.not_true, Bool.false_or, hrp'] at hrx
    split at hrx
    · rename_i ex hex
      split at hrx
      · rename_i z hz
        simp only [Bool.and_eq_true, beq_iff_eq] at hrx
        obtain ⟨hnh, hzn⟩ := hrx
        obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
        have hlo := links_ok e.dst hl
        have hsY : network.states Y l.sender = Y e.src := by
          rw [hls]; exact states_fin Y e.src
        rw [hsY] at hxs
        obtain ⟨pk, hpk, _⟩ := bgp_some e.src
        have hkk : k = rt network e.src := by
          unfold rt
          have := Array.getElem?_eq_some_iff.mp hk
          rw [← this.2]
          simp [hls]
        rw [hkk] at hxs hex
        have hexm := exports_mem_adv hxs hpk hlo.2.2.1 hlo.2.2.2 hr hex
        have hres : resolvedIn (Rib.ofRoutes (Y e.dst).main) z = true := by
          unfold resolvedIn
          rw [hnh]
          simp [hconn.1 l hl]
        rw [← hkk] at hxs
        have hxs' : k.exports (network.states Y l.sender) l.session.reverse = .ok xs := by
          rw [hsY]; exact hxs
        obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs' ex hexm z hz hres
        obtain ⟨b, hb, hbc, hbn⟩ := hbest y hy
        have hyz : y.network = z.network := congrArg Prod.fst hyk
        exact ⟨b, hb, by rw [hbn, hyz]; exact hzn, cand_protocol hc (ann_empty _) hagg hbc⟩
      · cases hrx
    · cases hrx

/-! ## The CB-graph -/

instance : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)

def graph : SystemCBGraph network.system (Open network) Idx {} where
  Inv := Inv
  Q := Q
  roots := cbRoots
  edges := cbEdges
  edge_ne e he := edge_ne' he
  inv_empty _ := keepsBlock_empty
  inv_update v Y x hx hY := inv_update v Y x hx hY
  root_update r hr Y x hx _ hown := by
    unfold cbRoots at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hr
      exact conn_update v Y x hx
    · split at hr
      · rename_i h
        simp only [List.mem_singleton] at hr
        subst hr
        exact has_root h Y x hx (hown .conn (by simp))
      · cases hr
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨_, _, _, _, hprem, hownl, hconcl⟩ := mem_cbEdges he
    rw [hconcl]
    rw [hprem] at hsrc
    exact has_edge he Y x hx hY hsrc (hown .conn (by simp [hownl]))

/-! ## The requirement -/

theorem requirement (Y : network.system.States) (hY : ∀ v, graph.Inv v (Y v))
    (hQ : ∀ f ∈ targets, graph.Q f.1 f.2 (Y f.1)) :
    ReachOriginDespiteFailures.Requirement network Y := by
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · have hmem : (i, Idx.has) ∈ targets := by
      unfold targets
      refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩, rfl⟩
      unfold isEdgeB
      simpa [IsEdge] using hi
    obtain ⟨r, hr, hrn, _⟩ := hQ _ hmem
    exact ⟨r, hr, hrn⟩
  · obtain ⟨hr, hrn⟩ := hr
    have hrU : r ∈ U i := (hY i).1 r (by simp [hr]) (by simp [InBlock, blk, hrn])
    exact fromOrigin_U hrU hrn

theorem sameLink_self {n : Nat} (x : Fin n × Fin n) : sameLink x x = true := by
  simp [sameLink]

theorem sameLink_swap {n : Nat} (x : Fin n × Fin n) : sameLink (x.2, x.1) x = true := by
  simp [sameLink]

end FatTree.Open.K20.Sol

namespace FatTree.Open.K20

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph FatTree.Open.K20.Sol

theorem reach_despite_failures (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, Link network l.1 l.2) (hk : F.length ≤ 9) :
    network.system.EventuallyStableExcept (bothWays network F) (Open network) network.init
      (ReachOriginDespiteFailures.Requirement network) := by
  have hroots : graph.roots = cbRoots := by unfold graph; dsimp only
  have hedges : graph.edges = cbEdges := by unfold graph; dsimp only
  have hc : ∀ f ∈ targets, chainsOk graph.roots graph.edges 9 f.1 f.2 (cert f) = true := by
    rw [hroots, hedges]
    exact fun f hf => List.all_eq_true.mp ok7' f hf
  refine graph.eventuallyStable_chains (fun _ => keepsBlock_empty) targets 9 cert hc
    _ requirement (bothWays network F) F hk ?_
  intro x hx
  unfold bothWays at hx
  obtain ⟨⟨i, j⟩, hij, hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨l, hl, hls⟩ := hF _ hij
  have hne : j ≠ i := by
    intro h
    apply (links_ok i hl).1
    rw [hls, h]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨fun h => hne h.symm, (i, j), hij, sameLink_self _⟩
  · exact ⟨hne, (i, j), hij, sameLink_swap (i, j)⟩

end FatTree.Open.K20
