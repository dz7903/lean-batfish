import experiments.fattree.runs.trial.Proof
import experiments.fattree.runs.trial.Valley

/-!
# The CB-graph

Three converged predicates per router (`Pred`), stated on its tables:

* `conn`: its main RIB resolves the addresses of its BGP neighbors (CB-root at every router);
* `orig`: `edge0_0`'s main RIB holds its connected subnet of the destination (CB-root);
* `has`: the router selects a BGP route for the destination that it advertises (it is active,
  or it originated it). A CB-root at `edge0_0` (given `orig`), and a CB-edge over each link
  that delivers the destination up from `edge0_0` and down to the edge routers (given the
  receiver's `conn`).
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory
  LeanBatfish.Theory.IndexedCBGraph LeanBatfish.Reasoning Std.WP

attribute [local irreducible] network

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 100000

inductive Pred
  | conn | orig | has
  deriving DecidableEq, Repr, Hashable

/-- The converged predicates. -/
def Q (v : Fin network.size) : Pred → RouterState → Prop
  | .conn, s => ∀ l ∈ (rt v).bgpLinks,
      Bgp.resolvable (Rib.ofRoutes s.main) l.session.remoteIp = true
  | .orig, s => ∃ x ∈ s.main, x.network = FatTree.dst ∧ x.bgp = none ∧ x.protocol = .connected
  | .has, s => ∃ r ∈ s.bgpBest, r.network = FatTree.dst ∧ (∃ a, r.bgp = some a) ∧
      ((Rib.ofRoutes s.main).isActive r = true ∨ (r.bgp.map (·.receivedFrom)) = some .self)

theorem h108 : 108 < network.size := by rw [size_eq]; decide

/-- `edge0_0`. -/
def e00 : Fin network.size := ⟨108, h108⟩

theorem role_e00' : roleOf e00.val = .e00 := (role_e00_iff 108 h108).mpr rfl

def roots : List (Root network.size Pred) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
  [{ router := e00, concl := .orig }, { router := e00, own := [.orig], concl := .has }]

/-- The CB-edges into router `v`: over its links that deliver the destination. -/
def edgesOf (v : Fin network.size) : List (Edge network.size Pred) :=
  (rt v).bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size then
      if isCB (lblOf l.sender (roleOf l.sender) (roleOf v)) then
        some { src := ⟨l.sender, h⟩, prem := .has, dst := v, own := [.conn], concl := .has }
      else none
    else none

def edges : List (Edge network.size Pred) := (List.finRange network.size).flatMap edgesOf

theorem mem_edges {e : Edge network.size Pred} (he : e ∈ edges) :
    ∃ l ∈ (rt e.dst).bgpLinks, l.sender = e.src.val ∧ e.prem = .has ∧ e.own = [.conn] ∧
      e.concl = .has ∧ isCB (lblOf l.sender (roleOf l.sender) (roleOf e.dst)) = true := by
  obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp hv
  split at hle
  · split at hle
    · cases hle
      exact ⟨l, Array.mem_toList_iff.mp hl, rfl, rfl, rfl, rfl, by assumption⟩
    · cases hle
  · cases hle

theorem states_get (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

/-! ## The CB-roots -/

theorem conn_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Open network v x) : Q v .conn (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y x hx
  rw [heq]
  intro l hl
  have h := Array.all_eq_true_iff_forall_mem.mp (rfact f_conn v) l hl
  simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨b, hb, ⟨⟨⟨⟨hnr, hnf⟩, h0⟩, h1⟩, hnet⟩⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hbm := base_main hst hb hnr h0 h1
  rw [hmain] at hbm ⊢
  exact resolvable_mainRib hbm hnf b.network.len.isLt hnet

theorem orig_update (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Open network e00 x) : Q e00 .orig (network.system.update e00 Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq e00 Y x hx
  rw [heq]
  have hok := e00_ok
  rw [Array.getElem?_eq_getElem h108] at hok
  simp only [Option.map_some, Option.some.injEq, e00Ok, Bool.and_eq_true] at hok
  have h := hok.2
  simp only [Array.any_eq_true', Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    Option.isNone_iff_eq_none] at h
  obtain ⟨b, hb, ⟨⟨⟨⟨⟨⟨hbl, hpr⟩, hbg⟩, hg⟩, hnr⟩, h0⟩, h1⟩⟩ := h
  exact ⟨b, base_main hst hb hnr h0 h1, by simpa [block] using hbl, hbg, hpr⟩

theorem rt_e00 : rt e00 = network.routers[108]'h108 := rfl

theorem e00_orig : ∃ p, (rt e00).bgp = some p ∧ bgpOrigination (rt e00).config p =
    [(some "~BGP_REDISTRIBUTION_POLICY:default~", .redistribute), (none, .network)] := by
  have hok := e00_ok
  rw [Array.getElem?_eq_getElem h108] at hok
  simp only [Option.map_some, Option.some.injEq, e00Ok, Bool.and_eq_true] at hok
  have h := hok.1
  rw [rt_e00]
  revert h
  cases (network.routers[108]'h108).bgp with
  | none => simp
  | some p => intro h; exact ⟨p, rfl, by simpa using h⟩

/-- The candidates of `edge0_0`'s BGP RIB for the destination are its own routes. -/
theorem e00_cands {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w))
    {p : BgpProcess} (hp : (rt e00).bgp = some p) {x : Input} {cands : Array Route}
    (h : (rt e00).bgpCandidates network.routers p (network.states Y) (network.states Y 108)
      (Rib.ofRoutes (network.states Y 108).main) x = .ok cands) :
    Every (FitsP block fun r => Iface .e00 r ∧ ∃ a, r.bgp = some a) cands := by
  have he := role_e00'
  obtain ⟨-, -, -, -, -, hann⟩ := others_fact e00
  obtain ⟨p', hp', -, hagg⟩ := bgp_fact e00
  rw [hp] at hp'
  cases hp'
  refine bgpCandidates_fits (Pold := P 108) (Pk := P) (M := fun _ _ => True) h hann hagg
    ?horig ?hext (fun l hl k hk => (link_fact e00 hl hk).1)
    (fun l hl k hk => (link_fact e00 hl hk).2) ?hsend ?hold (fun _ _ _ => trivial) ?hmain ?hbest
  case horig => exact origin_fits e00 _ (fun _ z hz => hz) p hp
  case hext => exact ext_fits e00 _
  case hsend =>
    refine send_fits e00 _ ?_ ?_
    · intro l _ ip o hpost z hz
      rw [he] at hpost
      have hd : lblOf l.sender (roleOf l.sender) .e00 = .dead := by
        cases roleOf l.sender <;> rfl
      rw [hd] at hpost
      subst hz
      cases hpost
    · intro ha; rw [he] at ha; cases ha
  case hold => exact (Every.ofKeepsP (states_inv hY 108)).1
  case hmain => exact fun l _ => (Every.ofKeepsP (states_inv hY l.sender)).1
  case hbest => exact fun l _ => (Every.ofKeepsP (states_inv hY l.sender)).2.2.1

/-- The CB-root of `has` at `edge0_0`: from its connected subnet, it originates a route for
the destination and selects one of its own. -/
theorem has_root (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Open network e00 x) (hY : ∀ w, Inv w (Y w)) (hown : Q e00 .orig (Y e00)) :
    Q e00 .has (network.system.update e00 Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq e00 Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, -⟩ := step_parts hst
  obtain ⟨p, hp, horg⟩ := e00_orig
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
  have hidx : (rt e00).index = 108 := rt_index e00
  rw [hidx] at hcands hres
  have hold : network.states Y 108 = Y e00 := states_get Y e00
  -- `edge0_0` redistributes its connected subnet.
  obtain ⟨x0, hx0, hx0n, hx0b, hx0p⟩ := hown
  obtain ⟨_, hro, y, rfl⟩ := of_triple_ok (e00_redist_some (rt e00).config p x0 hx0b hx0n hx0p)
  have hyn : y.network = FatTree.dst := (redistribute_network hro).trans hx0n
  have hfind : (rt e00).config.routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" =
      some e00Redist := e00_find h108
  -- So a candidate for the destination.
  have hc : ∃ c ∈ cands, c.network = FatTree.dst := by
    have hc' := hcands
    unfold Router.bgpCandidates at hc'
    obtain ⟨originated, horig, h⟩ := bind_ok hc'
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hmem : (some "~BGP_REDISTRIBUTION_POLICY:default~", OriginMechanism.redistribute) ∈
        (if (rt e00).config.exportBgpFromBgpRib then
          [(p.redistributionPolicy, OriginMechanism.redistribute),
            (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
      have := horg
      unfold bgpOrigination at this
      rw [this]; simp
    obtain ⟨zs, hzs⟩ := collect_each horig hmem
    have hy : y ∈ originated := by
      refine collect_mem horig hmem hzs ?_
      simp only [Option.bind_some, hfind] at hzs
      refine collect_mem hzs (x := x0) (Array.mem_toList_iff.mpr (by rw [hold]; exact hx0))
        (zs := #[y]) ?_ (by simp)
      simp [hro, bind, Except.bind, pure, Except.pure]
    obtain ⟨z, hz, hzn⟩ := localBest_network (p := p) hy
    obtain ⟨c, hc, hck⟩ := evictSameSource_source
      (Array.mem_append_left _ (Array.mem_append_left _ hz))
    exact ⟨c, hc, (congrArg Prod.fst hck).trans (hzn.trans hyn)⟩
  obtain ⟨c, hc, hcn⟩ := hc
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y 108).main) (old := (network.states Y 108).bgp) hc
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (network.states Y 108).main)
      (network.states Y 108).bgp cands).2 := congrArg Prod.snd hres
  rw [← hbest] at hb
  have hfit := e00_cands hY hp hcands b (mem_selectBgp (Or.inr (hbest ▸ hb)))
    (inBlock_iff.mpr (hbn.trans hcn))
  obtain ⟨hi, a, ha⟩ := hfit
  refine ⟨b, hb, hbn.trans hcn, ⟨a, ha⟩, Or.inr ?_⟩
  simp [ha, (hi.2.2 a ha).1]

/-! ## The CB-edges -/

theorem cb_post (u : Nat) (Ru Rv : Role) (h : isCB (lblOf u Ru Rv) = true) :
    Rv ≠ .e00 ∧ (∀ ip o, Post (lblOf u Ru Rv) ip o → Gets Rv ip o) ∧
      ∀ m, Err (lblOf u Ru Rv) m → False := by
  cases Ru <;> cases Rv
  all_goals simp only [lblOf] at h ⊢
  all_goals (try (rename_i g1 g2; by_cases hg : g1 = g2 <;> simp only [hg, ↓reduceIte] at h ⊢))
  all_goals first
    | (simp [isCB] at h; done)
    | (subst_vars; exact ⟨by simp, fun ip o hp => hp, fun m hm => hm⟩)
    | exact ⟨by simp, fun ip o hp => hp, fun m hm => hm⟩

theorem err_false {α : Type} {x : EvalM α} {Q : α → Prop} {E : String → Prop}
    (h : Triple x True Q E) (hE : ∀ m, E m → False) : Triple x True Q (fun _ => False) := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => Triple.iff.mp h trivial
  | error m => exact absurd (Triple.iff.mp h trivial) (hE m)

/-- **A CB-edge**: once the sender selects and advertises a route for the destination, and
the receiver's main RIB resolves its neighbors, the receiver selects and advertises one. -/
theorem has_edge (e : Edge network.size Pred) (he : e ∈ edges) (Y : Fin network.size → RouterState)
    (x : Input) (hx : FatTree.Open network e.dst x) (hY : ∀ w, Inv w (Y w))
    (hsrc : Q e.src e.prem (Y e.src)) (hown : ∀ j ∈ e.own, Q e.dst j (Y e.dst)) :
    Q e.dst e.concl (network.system.update e.dst Y x) := by
  obtain ⟨l, hl, hls, hprem, hownl, hconcl, hcb⟩ := mem_edges he
  rw [hprem] at hsrc
  rw [hconcl]
  have hconn : Q e.dst .conn (Y e.dst) := hown .conn (by rw [hownl]; simp)
  obtain ⟨hne, hpostG, herr⟩ := cb_post _ _ _ hcb
  obtain ⟨r, hr, hrn, ⟨a, ha⟩, hkeep⟩ := hsrc
  have hri : Iface (roleOf e.src.val) r := best_iface (hY e.src) hr hrn
  have hk : network.routers[l.sender]? = some (rt e.src) := by rw [hls]; exact rt_get e.src
  have ht := link_vc e.dst hl hk hrn (pre_of _ _ _ (by rw [hls]; exact hri) ⟨a, ha⟩)
  obtain ⟨ex, hex, z, hz, hzi, hznh⟩ :=
    through_of_triple (err_false (triple_mono ht fun o h => hpostG _ _ h) herr)
  -- The receiver's update.
  obtain ⟨st, hst, heq⟩ := update_eq e.dst Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, -⟩ := step_parts hst
  obtain ⟨p, hp, -, -⟩ := bgp_fact e.dst
  obtain ⟨cands, hcands, hres⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hsY : network.states Y l.sender = Y e.src := by rw [hls]; exact states_get Y e.src
  obtain ⟨pu, hpu, -, -⟩ := bgp_fact e.src
  have hexm : ex ∈ xs := by
    rw [hsY] at hxs
    refine exports_mem_keep hxs hpu (link_fact e.dst hl hk).1 hr ?_ hex
    rcases hkeep with h | h
    · exact Or.inl h
    · exact Or.inr ⟨rfact f_export e.src, h⟩
  have hdY : network.states Y (rt e.dst).index = Y e.dst := by rw [rt_index]; exact states_get Y e.dst
  have hres' : resolvedIn (Rib.ofRoutes (network.states Y (rt e.dst).index).main) z = true := by
    rw [hdY]
    unfold resolvedIn
    rw [hznh]
    simp [hconn l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl (rt e.src) hk xs hxs ex hexm z hz hres'
  have hyn : y.network = FatTree.dst :=
    (congrArg Prod.fst hyk).trans ((importRoute_network hz).1.trans ((exportRoute_network hex).1.trans hrn))
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y (rt e.dst).index).main)
    (old := (network.states Y (rt e.dst).index).bgp) hy
  have hbest := congrArg Prod.snd hres
  simp only at hbest
  rw [← hbest] at hb
  have hbn' : b.network = FatTree.dst := hbn.trans hyn
  exact ⟨b, hb, hbn', (iface_bgp hne (best_iface (inv_step hst hY) hb hbn')).1,
    Or.inl (best_active hst hY hne hb hbn')⟩

/-! ## The CB-graph and its conclusion -/

theorem edge_ne : ∀ e ∈ edges, e.src ≠ e.dst := by
  intro e he heq
  obtain ⟨l, hl, hls, -⟩ := mem_edges he
  have h := Array.all_eq_true_iff_forall_mem.mp (rfact f_self e.dst) l hl
  rw [rt_index, hls, heq] at h
  simp at h

/-- **The CB-graph of the network**, with the invariant `Inv` and the predicates `Q`. -/
def G : SystemCBGraph network.system (FatTree.Open network) Pred ({} : RouterState) where
  Inv := Inv
  Q := Q
  roots := roots
  edges := edges
  edge_ne := edge_ne
  inv_empty := fun _ => keepsBlockP_empty
  inv_update := fun v Y x hx hY => inv_update v Y x hx hY
  root_update := by
    intro r hr Y x hx hY hown
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
      exact conn_update v Y x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact orig_update Y x hx
      · exact has_root Y x hx hY (hown .orig (by simp))
  edge_update := fun e he Y x hx hY hsrc hown => has_edge e he Y x hx hY hsrc hown

/-- The targets: `has` at every edge router. -/
def targets : List (Fin network.size × Pred) :=
  ((List.finRange network.size).filter fun v => FatTree.tier (FatTree.hostOf network v) == some 0).map
    (·, Pred.has)

/-- The certificate: 6 link-disjoint chains to each target, found by search. -/
def cert (f : Fin network.size × Pred) : List Chain := findChains roots edges 6 f.1 f.2

/-- The check of the certificate: more than 5 link-disjoint chains to each target. -/
theorem cert_ok : targets.all (fun f => chainsOk roots edges 5 f.1 f.2 (cert f)) = true := by
  native_decide

theorem main_thm (F : List (Fin network.size × Fin network.size))
    (hF : ∀ l ∈ F, FatTree.Link network l.1 l.2) (hk : F.length ≤ 5) :
    network.system.EventuallyStableExcept (FatTree.bothWays network F) (FatTree.Open network)
      network.init (FatTree.ValleyFreeDespiteFailures.Requirement network) := by
  refine G.eventuallyStable_chains (X := network.init) (fun _ => keepsBlockP_empty) targets 5 cert
    (fun f hf => List.all_eq_true.mp cert_ok f hf) _ ?_ (FatTree.bothWays network F) F hk ?_
  · intro Y hY hQ
    refine ⟨fun i hi => ?_, fun i r hr => valley i (best_iface (hY i) hr.1 hr.2)⟩
    have hmem : (i, Pred.has) ∈ targets :=
      List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by
        unfold FatTree.IsEdge at hi; simp [hi]⟩, rfl⟩
    obtain ⟨r, hr, hrn, -⟩ := hQ _ hmem
    exact ⟨r, hr, hrn⟩
  · intro x hx
    simp only [FatTree.bothWays, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    obtain ⟨⟨i, j⟩, hij, hx⟩ := hx
    have hne : i ≠ j := by
      intro h
      subst h
      obtain ⟨bl, hbl, hs⟩ := hF _ hij
      have h := Array.all_eq_true_iff_forall_mem.mp (rfact f_self i) bl hbl
      rw [rt_index, hs] at h
      simp at h
    rcases hx with rfl | rfl
    · exact ⟨hne, (i, j), hij, by simp [sameLink]⟩
    · exact ⟨Ne.symm hne, (i, j), hij, by simp [sameLink]⟩

end FatTree.Open.K12.Trial
