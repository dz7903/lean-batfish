import experiments.fattree.runs.trial.Steps

/-!
# The converges-before graph

Predicates of a router's state (`Q`):

* `conn`: the address of every BGP neighbor resolves in the main RIB (its connected subnet);
* `own`: the main RIB holds a connected route for the destination (at `edge0_0`);
* `sel`: the BGP RIB selects a route for the destination.

CB-roots: `conn` at every router, `own` at `edge0_0`, and `sel` at `edge0_0` from its own `own`.
CB-edges: `sel` goes over every link that leads from `edge0_0` up to the cores and down to the
edge routers (`downB`), given the receiver's `conn`.
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory
open IndexedCBGraph Std.WP

inductive Pred where
  | conn | own | sel
  deriving DecidableEq, Repr, Hashable

def Q (v : Fin network.size) : Pred → RouterState → Prop
  | .conn, x => ∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true
  | .own, x => ∃ y ∈ x.main, y.network = dstP ∧ y.protocol = .connected ∧ y.bgp = none
  | .sel, x => ∃ b ∈ x.bgpBest, b.network = dstP ∧ b.bgp.isSome = true

def roots : List (Root network.size Pred) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
    [{ router := i12, concl := .own }, { router := i12, own := [.own], concl := .sel }]

def edges : List (Edge network.size Pred) :=
  (List.finRange network.size).flatMap fun v =>
    network.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < network.size then
        if downB l.sender v.val then
          some { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
        else none
      else none

theorem mem_edges {e : Edge network.size Pred} (he : e ∈ edges) :
    ∃ l ∈ network.routers[e.dst].bgpLinks, l.sender = e.src.val ∧
      downB e.src.val e.dst.val = true ∧ e.prem = .sel ∧ e.own = [.conn] ∧ e.concl = .sel := by
  unfold edges at he
  obtain ⟨v, -, he⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, he⟩ := List.mem_filterMap.mp he
  split at he
  · rename_i h
    split at he
    · rename_i hd
      simp only [Option.some.injEq] at he
      subst he
      exact ⟨l, Array.mem_toList_iff.mp hl, rfl, hd, rfl, rfl, rfl⟩
    · cases he
  · cases he

/-! ## Facts that mention no route -/

theorem conn_base_ok : ∀ v : Fin network.size, (network.routers[v].bgpLinks.all fun l =>
    network.routers[v].base.any fun c =>
      c.network == Prefix.make l.session.remoteIp 31 && !c.nonRouting) = true := by
  native_decide

theorem conn_base (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    ∃ c ∈ network.routers[v].base, c.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ ∧
      c.nonRouting = false := by
  have h := conn_base_ok v
  simp only [Array.all_eq_true'] at h
  obtain ⟨c, hc, h⟩ := Array.any_eq_true'.mp (h l hl)
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  exact ⟨c, hc, h.1, h.2⟩

theorem base12' : ∃ y ∈ network.routers[i12].base, y.network = dstP ∧
    y.protocol = .connected ∧ y.bgp = none ∧ y.nonRouting = false ∧ y.admin = 0 ∧ y.metric = 0 := by
  have h : (network.routers[i12].base.any fun y => y.network == dstP &&
      y.protocol == .connected && y.bgp.isNone && !y.nonRouting && y.admin == 0 &&
      y.metric == 0) = true := by native_decide
  obtain ⟨y, hy, h⟩ := Array.any_eq_true'.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  exact ⟨y, hy, h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem i12_val : i12.val = 12 := rfl

theorem states_val (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

theorem states_index (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y network.routers[v].index = Y v := by
  rw [index_eq]; exact states_val Y v


/-! ## The CB-roots -/

theorem conn_update (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : _root_.FatTree.Open network v x) (hY : ∀ w, Inv w (Y w)) :
    Q v .conn (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step v Y hx
  rw [heq]
  have hinv := inv_step v Y hx hY hst
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  intro l hl
  obtain ⟨c, hc, hcn, hcr⟩ := conn_base v hl
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty
    ⟨c, Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hc)))),
      hcn, hcr⟩
  have hf : y.nonForwarding = false := (AllFwd.tables hinv.2).1 y (hmain ▸ hy)
  rw [hmain]
  exact resolvable_mainRib (len := 31) hy hf (by decide) hyn

theorem own_update (Y : network.system.States) (x : Input)
    (hx : _root_.FatTree.Open network i12 x) :
    Q i12 .own (network.system.update i12 Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step i12 Y hx
  rw [heq]
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, hmain⟩ := step_parts hst
  obtain ⟨c, hc, hcn, hcp, hcb, hcr, hca, hcm⟩ := base12'
  refine ⟨c, ?_, hcn, hcp, hcb⟩
  rw [hmain]
  exact mem_mainRib_of_zero
    (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hc)))))
    hcr hca hcm


theorem bgpCandidates_orig {net : Array Router} {r : Router} {p : BgpProcess}
    {X : Nat → RouterState} {old : RouterState} {oldMain : Rib} {input : Input}
    {cands : Array Route} (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} (hm : (name, mech) ∈ bgpOrigination r.config p)
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x z : Route} (hx : x ∈ old.main) (hz : Bgp.redistribute r.config p pol mech x = .ok (some z)) :
    ∃ y ∈ cands, y.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hm' : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute),
        (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hm
  obtain ⟨zs, hzs⟩ := collect_each horig hm'
  simp only [hpol] at hzs
  have hz' : z ∈ zs := collect_mem hzs (x := x) (zs := #[z]) (Array.mem_toList_iff.mpr hx)
    (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  have hzo : z ∈ originated := collect_mem horig hm' (by simp only [hpol]; exact hzs) hz'
  obtain ⟨y, hy, hyn⟩ := localBest_net p hzo
  obtain ⟨y', hy', hk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ _)
    (Array.mem_append_left _ (Array.mem_append_left _ hy))
  refine ⟨y', hy', ?_⟩
  have := congrArg Prod.fst hk
  simp only [sourceKey] at this
  exact this.trans hyn

/-- What `edge0_0` redistributes of its interface is in its interface, with BGP attributes. -/
theorem orig_fits12 {p : BgpProcess} (hp : network.routers[i12].bgp = some p) :
    ∀ name mech, (name, mech) ∈ bgpOrigination network.routers[i12].config p →
    ∀ pol, name.bind network.routers[i12].config.routingPolicies.find? = some pol →
    ∀ x, P 12 x → InBlock block x →
      FitsOptP block (fun z => P 12 z ∧ z.bgp.isSome = true)
        (Bgp.redistribute network.routers[i12].config p pol mech x) := by
  intro name mech hmem pol hpol x hx hin
  have F := rfacts i12
  obtain ⟨p0, hp0, _, hred, hind⟩ := F.bgp
  rw [hp0] at hp; cases hp
  by_cases hbx : x.isBgpRoute = true
  · intro y hy
    rw [redistribute_bgp hbx] at hy
    cases hy
  · have hb : x.bgp = none := by
      cases hb : x.bgp with
      | none => rfl
      | some _ => simp [Route.isBgpRoute, hb, P_gen hx] at hbx
    simp only [bgpOrigination, F.exportRib, ↓reduceIte, hred, hind, List.mem_cons,
      Prod.mk.injEq, List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hc : network.routers[i12].config = configAt snapshot 12 := cfg_eq i12
      rw [hc] at hpol ⊢
      have ht := orig12_keep p x (inBlock_iff.mp hin) hb
      simp only [orig12] at ht
      simp only [Option.bind_some] at hpol
      rw [hpol] at ht
      exact fitsOptP_of_triple ht
    · simp at hpol

theorem sel_root (Y : network.system.States) (x : Input)
    (hx : _root_.FatTree.Open network i12 x) (hY : ∀ w, Inv w (Y w))
    (hown : Q i12 .own (Y i12)) : Q i12 .sel (network.system.update i12 Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step i12 Y hx
  rw [heq]
  have F := rfacts i12
  have hidx : network.routers[i12].index = 12 := index_eq i12
  obtain ⟨p0, hp0, hagg, hred, hind⟩ := F.bgp
  obtain ⟨_, _, _, _, -, -, hbgp, -⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp0 hbgp
  rw [states_index Y i12] at hc hsel
  have hall := states_inv hY
  obtain ⟨y, hy, hyn, hyc, hyb⟩ := hown
  have hcfg : network.routers[i12].config = configAt snapshot 12 := cfg_eq i12
  have ht := orig12_deliver p0 y hyn hyb hyc
  obtain ⟨o, ho, z, rfl, -, -, hzn⟩ := of_triple_ok ht
  unfold orig12 at ho
  cases hf : (configAt snapshot 12).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" with
  | none =>
    rw [hf] at ho
    cases ho
  | some pol =>
    rw [hf] at ho
    obtain ⟨c, hcm, hcn⟩ := bgpCandidates_orig hc (name := some "~BGP_REDISTRIBUTION_POLICY:default~")
      (mech := .redistribute) (by unfold bgpOrigination; rw [F.exportRib, hred]; simp)
      (by simp only [Option.bind_some]; rw [hcfg]; exact hf) hy (by rw [hcfg]; exact ho)
    obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p0)
      (main := Rib.ofRoutes (Y i12).main) (old := (Y i12).bgp) hcm
    have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p0) (Rib.ofRoutes (Y i12).main)
        (Y i12).bgp cands).2 := by rw [← hsel]
    refine ⟨b, hbest ▸ hb, hbn.trans (hcn.trans hzn), ?_⟩
    have hfit := bgpCandidates_fits (block := block) (Q := fun c => P 12 c ∧ c.bgp.isSome = true)
      (Pold := P 12) (Pk := P) (M := fun _ _ => True) hc
      (by rw [F.announcements]; simp) (by rw [hagg]; simp) (orig_fits12 hp0)
      (fun ip s hs => absurd (F.ext _ hs).1 (by rw [hidx]; decide))
      (fun l hl _ _ => (F.links l hl).2.2.1)
      (fun l hl _ _ => by simp [(F.links l hl).2.2.2.2])
      (fun l hl k hk x hx hin => by
        have := send_fits i12 hl hk hx hin
        rw [hidx] at this
        exact this)
      (Every.ofKeepsP (hY i12).1).1 (fun _ _ _ => trivial)
      (fun l _ => (Every.ofKeepsP (hall l.sender).1).1)
      (fun l _ => (Every.ofKeepsP (hall l.sender).1).2.2.1)
    exact (hfit b (mem_selectBgp (Or.inr hb)) (inBlock_iff.mpr (hbn.trans (hcn.trans hzn)))).2


/-! ## The CB-edges -/

theorem downB_ne12 {u v : Nat} (h : downB u v = true) : v ≠ 12 := by
  rintro rfl
  simp [downB] at h

theorem sel_edge (u v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hlu : l.sender = u.val) (hd : downB u.val v.val = true)
    (Y : network.system.States) (x : Input)
    (hx : _root_.FatTree.Open network v x) (hY : ∀ w, Inv w (Y w))
    (hprem : Q u .sel (Y u)) (hconn : Q v .conn (Y v)) :
    Q v .sel (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_step v Y hx
  rw [heq]
  have F := rfacts v
  have hidx := index_eq v
  obtain ⟨p0, hp0, -, -, -⟩ := F.bgp
  obtain ⟨_, _, _, _, -, -, hbgp, -⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp0 hbgp
  rw [states_index Y v] at hc hsel
  -- The route `u` selects, and what it becomes over the link.
  obtain ⟨b, hb, hbn, hbs⟩ := hprem
  have hPb : P u.val b := (Every.ofKeepsP (hY u).1).2.2.1 b hb (inBlock_iff.mpr hbn)
  have hmem : spec false v l ∈ deliverTable.links :=
    List.mem_filter.mpr ⟨mem_allLinks v hl, by simp only [spec]; rw [hidx, hlu]; exact hd⟩
  have ht := deliverVc _ hmem b (fun p hp => by cases hp; exact hbn) ⟨hbs, by
    simp only [spec]; rw [hlu]; exact hPb⟩
  simp only [spec, xfer, deliverPost] at ht
  obtain ⟨e, he, z, hz, hznh, hzn⟩ := through_of_triple ht
  -- `u` sends it.
  have hu : l.sender < network.routers.size := by rw [hlu]; exact u.isLt
  have hk : network.routers[l.sender]? = some network.routers[u] := by
    rw [Array.getElem?_eq_getElem hu]; simp [hlu]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have Fu := rfacts u
  obtain ⟨pu, hpu, -, -, -⟩ := Fu.bgp
  have h1 : network.states Y u.val = Y u := states_val Y u
  have hb' : b ∈ (network.states Y l.sender).bgpBest := by rw [hlu, h1]; exact hb
  have hcu : network.routers[u].config = configAt snapshot l.sender := by rw [cfg_eq u, hlu]
  have hex := exports_mem' hxs hpu (F.links l hl).2.2.1 (F.links l hl).2.2.2.1 hb'
    (by rw [hcu]; exact he)
  -- `v` imports it, and its next hop resolves.
  have hcv : network.routers[v].config = configAt snapshot network.routers[v].index := by
    rw [cfg_eq v, hidx]
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    simp only [resolvedIn, hznh, Bool.or_eq_true]
    exact Or.inr (hconn l hl)
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hex z (by rw [hcv]; exact hz)
    hres
  have hyn : y.network = dstP := (congrArg Prod.fst hyk).trans hzn
  obtain ⟨b', hb', hbn'⟩ := selectBgp_nonempty (st := Bgp.ribSettings p0)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p0) (Rib.ofRoutes (Y v).main)
      (Y v).bgp cands).2 := by rw [← hsel]
  rw [← hbest] at hb'
  refine ⟨b', hb', hbn'.trans hyn, ?_⟩
  have hinv := inv_step v Y hx hY hst
  exact P_bgp (downB_ne12 hd) ((Every.ofKeepsP hinv.1).2.2.1 b' hb' (inBlock_iff.mpr (hbn'.trans hyn)))

end FatTree.Open.K4.Sol
