import experiments.fattree.runs.trial.Proof
import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph of the fat tree with 12 pods, policy `guarded`

Converged predicates, indexed by `Bool`:
* `Q v false` (*conn*): router `v`'s main RIB holds its connected routes, so the addresses of
  its BGP neighbors resolve;
* `Q v true` (*sel*): `v` selects a BGP route for the destination that it advertises (active in
  its main RIB, or originated by it).

CB-roots: `(v, conn)` for every router; `(edge0_0, sel)`, own `[conn]`. CB-edges: over every
link the table asks to deliver (`delivers`), from the sender's *sel* to the receiver's *sel*,
own `[conn]`.
-/

namespace FatTree.Guarded.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory Std.WP
open IndexedCBGraph Reasoning

attribute [local irreducible] FatTree.Guarded.K12.network FatTree.Guarded.K12.snapshot

/-- The converged predicates. -/
def Q (v : Fin network.size) : Bool → RouterState → Prop
  | false, x =>
    (∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
    ∀ c ∈ network.routers[v].base, c.admin = 0 → c.metric = 0 → c.nonRouting = false →
      c ∈ x.main
  | true, x => ∃ y ∈ x.bgpBest, y.network = FatTree.dst ∧ y.isBgpRoute = true ∧
      ((Rib.ofRoutes x.main).isActive y = true ∨ y.bgp.map (·.receivedFrom) = some .self)

def e00F : Fin network.size := ⟨e00, e00_lt⟩

theorem states_val (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states, v.isLt]

theorem states_idx (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y network.routers[v].index = Y v := by
  rw [idx v, states_val]

theorem getElem?_fin (v : Fin network.size) : network.routers[v.val]? = some network.routers[v] :=
  Array.getElem?_eq_getElem v.isLt

/-! ## CB-root: the connected routes -/

theorem conn_root (v : Fin network.size) (Y : Fin network.size → RouterState) :
    Q v false (network.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y
  rw [heq]
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨fun l hl => ?_, fun c hc ha hm hnr => ?_⟩
  · have hc := (link_facts v hl).2.2.2.2
    simp only [connOk, Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
    obtain ⟨c, hcb, ⟨⟨⟨⟨ha, hm⟩, hnr⟩, hnf⟩, hnet⟩⟩ := hc
    rw [hmain]
    refine resolvable_mainRib (mem_mainRib_min ?_ hnr ha hm) hnf c.network.len.isLt hnet
    exact Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hcb))))
  · rw [hmain]
    refine mem_mainRib_min ?_ hnr ha hm
    exact Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
      (Array.mem_append_left _ (Array.mem_append_left _ hc))))

/-! ## CB-root: `edge0_0` originates the destination -/

theorem pol00_isSome : ((configAt snapshot e00).routingPolicies.find? redistName).isSome = true := by
  native_decide

theorem pol00_eq : (configAt snapshot e00).routingPolicies.find? redistName = some pol00 := by
  have h := pol00_isSome
  unfold pol00
  revert h
  cases (configAt snapshot e00).routingPolicies.find? redistName with
  | none => intro h; cases h
  | some q => intro _; rfl

theorem sel_root (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w))
    (hown : Q e00F false (Y e00F)) : Q e00F true (network.system.update e00F Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq e00F Y
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨p, hp, hagg, -⟩ := bgp_of e00F
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  obtain ⟨-, hdc, p', hp', hred, hind⟩ := e00_facts e00F rfl
  rw [hp] at hp'; cases hp'
  have hexp : network.routers[e00F].config.exportBgpFromBgpRib = true :=
    (rok e00F).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hro : roleOf e00F = .e00 := roleOf_e00
  -- `edge0_0`'s connected route for the destination is in its main RIB.
  simp only [dstConnOk, Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at hdc
  obtain ⟨c, hcb, ⟨⟨⟨⟨⟨hcn, hcbgp⟩, hcp⟩, ha⟩, hm⟩, hnr⟩⟩ := hdc
  have hcm : c ∈ (network.states Y network.routers[e00F].index).main := by
    rw [states_idx]; exact hown.2 c hcb ha hm hnr
  -- Its redistribution is a candidate.
  have hmem : (some redistName, OriginMechanism.redistribute) ∈
      bgpOrigination network.routers[e00F].config p := by
    have h1 : (network.routers[e00F.val]).config.exportBgpFromBgpRib = true := hexp
    simp [bgpOrigination, h1, hred]
  have hpol : (some redistName).bind network.routers[e00F].config.routingPolicies.find? =
      some pol00 := by
    rw [cfg]; exact pol00_eq
  obtain ⟨o, ho, z, rfl⟩ := of_triple_ok (e00_origin p c hcn hcbgp hcp)
  obtain ⟨y1, hy1, hy1n⟩ := cands_originated hc hmem hpol hcm (by rw [cfg]; exact ho)
  rw [redistribute_network ho, hcn] at hy1n
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[e00F].index).main)
    (old := (network.states Y network.routers[e00F].index).bgp) hy1
  have hbst : b ∈ st.bgpBest := by
    have := congrArg Prod.snd hsel; simp only at this; rw [this]; exact hb
  rw [hy1n] at hbn
  -- Every candidate is a BGP route of `edge0_0`'s interface.
  have hfits := bgpCandidates_fits (Q := fun z => iface .e00 z ∧ z.isBgpRoute = true)
    (Pold := P e00) (Pk := P) (M := fun _ _ => False) hc
    (rok e00F).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hagg
    (by
      intro name mech hmem' pol hpol' x hx hin
      simp only [bgpOrigination, hexp, ↓reduceIte, List.mem_cons, Prod.mk.injEq,
        List.not_mem_nil, or_false] at hmem'
      rcases hmem' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hred, cfg] at hpol'
        simp only [Option.bind_some] at hpol'
        have : pol = pol00 := by
          have h2 := pol00_eq
          change (configAt snapshot e00).routingPolicies.find? redistName = some pol at hpol'
          rw [hpol'] at h2; cases h2; rfl
        subst this
        rw [cfg]
        exact fitsOptP_of_triple (e00_keep p x (net_of_inBlock hin) (iface_e00_of hx roleOf_e00))
      · rw [hind] at hpol'; cases hpol')
    (by
      intro ip s hs
      rw [(rok e00F).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hs; simp at hs)
    (fun l hl _ _ => (link_facts e00F hl).2.2.1)
    (fun l hl _ _ => (link_facts e00F hl).2.2.2.1)
    (fun l hl k hk x hx hin => (sendFits' e00F hl hk hx hin).mono fun z hz => by
      rw [idx e00F] at hz
      exact ⟨iface_e00_of hz.1 roleOf_e00, hz.2⟩)
    (by rw [idx e00F]; exact (Every.ofKeepsP (states_keeps hY e00)).1)
    (by simp)
    (fun l _ => (Every.ofKeepsP (states_keeps hY l.sender)).1)
    (fun l _ => (Every.ofKeepsP (states_keeps hY l.sender)).2.2.1)
  obtain ⟨hbi, hbb⟩ := hfits b (mem_selectBgp (Or.inr hb)) (inBlock_of_net hbn)
  refine ⟨b, hbst, hbn, hbb, Or.inr ?_⟩
  cases hbg : b.bgp with
  | none => simp [Route.isBgpRoute, hbg] at hbb
  | some a => simp [hbi.2.2.2.2 a hbg]

/-! ## CB-edges: a link delivers a selected route -/

theorem delivers_ne {s d : Role} (h : delivers s d = true) : d ≠ .e00 := by
  cases s <;> cases d <;> simp_all [delivers]

theorem sel_edge (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hlt : l.sender < network.size) (hd : delivers (roleOf l.sender) (roleOf v) = true)
    {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w))
    (hsrc : Q ⟨l.sender, hlt⟩ true (Y ⟨l.sender, hlt⟩)) (hown : Q v false (Y v)) :
    Q v true (network.system.update v Y #[]) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y
  rw [heq]
  obtain ⟨y, hyb, hyn, hybgp, hyk⟩ := hsrc
  have hyP : P l.sender y :=
    (Every.ofKeepsP (hY ⟨l.sender, hlt⟩)).2.2.1 y hyb (inBlock_of_net hyn)
  -- The link delivers a route.
  have ht := vc_of (deliver_mem v hl hd) hyn ⟨hyP, hybgp⟩
  obtain ⟨e, he, z, hz, hzn⟩ := through_of_triple ht
  -- The receiver's update.
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨p, hp, _, hmp⟩ := bgp_of v
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  have hk := getElem?_fin ⟨l.sender, hlt⟩
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  obtain ⟨pu, hpu, -, -⟩ := bgp_of ⟨l.sender, hlt⟩
  have hXu : network.states Y l.sender = Y ⟨l.sender, hlt⟩ := states_val Y ⟨l.sender, hlt⟩
  have hemem : e ∈ xs := by
    refine exports_mem' hxs hpu (link_facts v hl).2.2.1 (by rw [hXu]; exact hyb) ?_
      (by rw [cfg]; exact he)
    rcases hyk with h | h
    · left; rw [hXu]; exact h
    · right; exact ⟨(rok ⟨l.sender, hlt⟩).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h⟩
  obtain ⟨y', hy', hy'k⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hemem z
    (by rw [cfg]; exact hz) (by
      unfold resolvedIn
      rw [hzn]
      simp only [Bool.or_eq_true]
      right
      rw [states_idx]
      exact hown.1 l hl)
  have hy'n : y'.network = FatTree.dst := by
    have h1 := congrArg Prod.fst hy'k
    simp only [sourceKey] at h1
    rw [h1, (importRoute_network hz).1, (exportRoute_network he).1, hyn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[v].index).main)
    (old := (network.states Y network.routers[v].index).bgp) hy'
  have hbst : b ∈ st.bgpBest := by
    have := congrArg Prod.snd hsel; simp only at this; rw [this]; exact hb
  rw [hy'n] at hbn
  -- The receiver is not `edge0_0`: its selected routes are routing BGP routes.
  have hv : v.val ≠ e00 := fun h => delivers_ne hd (by rw [h]; exact roleOf_e00)
  have hinv := step_keeps v hY hst
  have hbP : P v b := (Every.ofKeepsP hinv).2.2.1 b hbst (inBlock_of_net hbn)
  have hbnr := (iface_bgp (roleOf_ne hv) hbP).2
  -- Its main RIB has a route for the destination, one of its best paths.
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP hst (blockRouter v)
    (by
      simp only [Array.all_eq_true']
      exact base_outside v hv)
    (by rw [idx v]; exact states_keeps hY v)
    (fun l hl => by rw [(rok v).2.2.2.2.2.2.1] at hl; simp at hl)
    (fun l hl => by rw [(rok v).2.2.2.2.2.2.2.1] at hl; simp at hl)
  rw [hp] at hmain
  dsimp only at hmain
  rw [exposed_single hmp] at hmain
  obtain ⟨y2, hy2, hy2n⟩ := mainRib_nonempty
    (rs := others ++ Array.filter (fun x => !x.nonRouting) st.bgpBest)
    ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hbst, by simp [hbnr]⟩), hbn, hbnr⟩
  have hy2best : y2 ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib hy2) with h | h
    · exact absurd (inBlock_of_net hy2n) (hoth y2 h)
    · exact (Array.mem_filter.mp h).1
  have hy2P : P v y2 := (Every.ofKeepsP hinv).2.2.1 y2 hy2best (inBlock_of_net hy2n)
  refine ⟨y2, hy2best, hy2n, (iface_bgp (roleOf_ne hv) hy2P).1, Or.inl ?_⟩
  rw [hmain]
  exact isActive_mainRib hy2

end FatTree.Guarded.K12.Proof
