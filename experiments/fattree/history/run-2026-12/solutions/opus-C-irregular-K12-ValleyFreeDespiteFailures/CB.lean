import experiments.fattree.runs.trial.Live
import experiments.fattree.runs.trial.VFRoutes

/-!
# The converges-before graph of the network

`G`: the invariant (`Inv`), the converged predicates (`Q`), the roots and edges of
`Graph.lean`, and their verification conditions, each about one update of one router:
`conn_update` (the `conn` roots), `sel_root` (the `sel` root at `edge0_0`) and `edge_vc` (the
edges).
-/

namespace FatTree.Irregular.K12.VF

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP
open LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph LeanBatfish.Reasoning

attribute [local irreducible] FatTree.Irregular.K12.network LeanBatfish.Model.Network.ofSnapshot
  FatTree.Irregular.K12.snapshot LeanBatfish.Staged.configAt role

/-- A route of the base routes is offered to the main RIB. -/
theorem base_mem_offered {r : Router} {c : Route} (hc : c ∈ r.base) (a b d e f : Array Route) :
    c ∈ r.base ++ a ++ b ++ d ++ e ++ f :=
  Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ hc))))

/-! ## The `conn` roots -/

theorem conn_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Quiet network v x) : Q v .conn (network.system.update v Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_step v Y x hx
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  obtain ⟨hlinks, h108, _⟩ := liveCheck_spec v
  refine ⟨fun l hl => ?_, fun he => ?_⟩
  · obtain ⟨_, _, c, hc, hnet, hnr, hnf, hz⟩ := hlinks l hl
    rw [hmain]
    exact resolvable_mainRib (mem_mainRib_zero (base_mem_offered hc _ _ _ _ _) hnr hz) hnf
      (by decide) hnet
  · obtain ⟨c, hc, hn, hb, hg, hp, hnr, hz⟩ := h108 he
    refine ⟨c, ?_, hn, hb, hg, hp⟩
    rw [hmain]
    exact mem_mainRib_zero (base_mem_offered hc _ _ _ _ _) hnr hz

/-! ## The `sel` root at `edge0_0` -/

open Std.WP in
theorem orig_e0_some (p : BgpProcess) (x : Route) (hx : x.bgp = none) (hg : x.generated = false)
    (hn : x.network = FatTree.dst) (hp : x.protocol = .connected) :
    Triple (Bgp.redistribute (configAt snapshot 108) p
      (((configAt snapshot 108).routingPolicies.find? redistName).get!) .redistribute x)
      True (fun o => ∃ z, o = some z ∧ BIface .e0 z) (fun _ => False) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hx hg hn hp
  subst hx hg hn hp
  route_vc_prepare [Bgp.redistribute, BIface, AttrOk, down, Bgp.fromMainRib, redistName]
  all_goals simp at *

theorem sel_root (Y : Fin network.size → RouterState) (hY : ∀ w : Fin network.size, Inv w (Y w))
    (x : Input) (hx : FatTree.Quiet network e0 x) (hown : Q e0 .conn (Y e0)) :
    Q e0 .sel (network.system.update e0 Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_step e0 Y x hx
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨p0, hp0, _, hred, _⟩, _⟩ :=
    routerCheck_spec (routerCheck_of e0)
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp0 hbgp
  obtain ⟨y, hy, hyn, hyb, hyg, hyp⟩ := hown.2 rfl
  obtain ⟨pol, hfind⟩ := Option.isSome_iff_exists.mp ((liveCheck_spec e0).2.2 rfl)
  have hcfg : network.routers[e0].config = configAt snapshot 108 := config_eq e0
  have ht := orig_e0_some p0 y hyb hyg hyn hyp
  rw [hfind] at ht
  obtain ⟨o, ho, z, rfl, hz⟩ := of_triple_ok ht
  have hfind' : network.routers[e0].config.routingPolicies.find? redistName = some pol := by
    rw [hcfg]; exact hfind
  have hy' : y ∈ (network.states Y network.routers[e0].index).main := by
    rw [states_self]; exact hy
  have ho' : Bgp.redistribute network.routers[e0].config p0 pol .redistribute y = .ok (some z) := by
    rw [hcfg]; exact ho
  obtain ⟨y', hy'c, hy'n⟩ := bgpCandidates_redistributed hc hred hfind' hy' ho'
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p0)
    (main := Rib.ofRoutes (network.states Y network.routers[e0].index).main)
    (old := (network.states Y network.routers[e0].index).bgp) hy'c
  have hb' : b ∈ st.bgpBest := by
    have h2 := congrArg Prod.snd heq
    simp only at h2
    rw [h2]; exact hb
  have hbd : b.network = FatTree.dst := by
    rw [hbn, hy'n, redistribute_network ho', hyn]
  exact ⟨b, hb', hbd, selected_fits e0 Y hY x hx hst hb' hbd⟩

/-! ## The edges -/

theorem mem_edges {e : Edge network.size Pred} (he : e ∈ edges) :
    ∃ v : Fin network.size, ∃ l ∈ network.routers[v].bgpLinks, ∃ h : l.sender < network.size,
      deliverKind (role l.sender) (role v) = true ∧
      e = { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel } := by
  simp only [edges, List.mem_flatMap, List.mem_filterMap] at he
  obtain ⟨v, _, l, hl, he⟩ := he
  unfold edgeOf at he
  split at he
  · rename_i h
    cases he
    exact ⟨v, l, Array.mem_toList_iff.mp hl, h.1, h.2, rfl⟩
  · cases he

theorem edge_vc (v : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[v].bgpLinks)
    (hlt : l.sender < network.size) (hk : deliverKind (role l.sender) (role v) = true)
    (Y : Fin network.size → RouterState) (hY : ∀ w : Fin network.size, Inv w (Y w))
    (x : Input) (hx : FatTree.Quiet network v x) (hsrc : Q ⟨l.sender, hlt⟩ .sel (Y ⟨l.sender, hlt⟩))
    (hown : Q v .conn (Y v)) : Q v .sel (network.system.update v Y x) := by
  obtain ⟨r0, hr0, hr0n, hr0i⟩ := hsrc
  obtain ⟨st, hst, hupd⟩ := update_step v Y x hx
  rw [hupd]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨p0, hp0, _⟩, _, hlinks, _⟩ :=
    routerCheck_spec (routerCheck_of v)
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp0 hbgp
  -- What the sender sends over the link, by the solver.
  have ht := deliver_triple hl hk hr0i hr0n
  obtain ⟨e', hexp, z, himp, hzi, hznh⟩ := through_of_triple ht
  have hku : network.routers[l.sender]? = some network.routers[l.sender] :=
    Array.getElem?_eq_getElem hlt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hku
  have hstate : network.states Y l.sender = Y ⟨l.sender, hlt⟩ := by
    unfold Network.states; simp [hlt]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨pk, hpk, _⟩, _⟩ :=
    routerCheck_spec (routerCheck_of ⟨l.sender, hlt⟩)
  have hcu : network.routers[l.sender].config = configAt snapshot l.sender :=
    config_eq ⟨l.sender, hlt⟩
  have hcv : network.routers[v].config = configAt snapshot v := config_eq v
  obtain ⟨_, hai, _⟩ := (liveCheck_spec v).1 l hl
  have he'mem : e' ∈ xs := by
    refine exports_mem_inactive (r := r0) hxs hpk (hlinks l hl).2.1 hai ?_ ?_
    · rw [hstate]; exact hr0
    · rw [hcu]; exact hexp
  have himp' : Bgp.importRoute network.routers[v].config l.session e' = .ok (some z) := by
    rw [hcv]; exact himp
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[v].index).main) z = true := by
    unfold resolvedIn
    rw [hznh, states_self]
    simp only [Bool.or_eq_true]
    exact Or.inr (hown.1 l hl)
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hku xs hxs e' he'mem z himp' hres
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p0)
    (main := Rib.ofRoutes (network.states Y network.routers[v].index).main)
    (old := (network.states Y network.routers[v].index).bgp) hy
  have hb' : b ∈ st.bgpBest := by
    have h2 := congrArg Prod.snd heq
    simp only at h2
    rw [h2]; exact hb
  have hbd : b.network = FatTree.dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [hbn, this, (importRoute_network himp).1, (exportRoute_network hexp).1, hr0n]
  exact ⟨b, hb', hbd, selected_fits v Y hY x hx hst hb' hbd⟩

/-! ## The CB-graph -/

/-- **The converges-before graph** of the network for the destination. -/
def G : SystemCBGraph network.system (FatTree.Quiet network) Pred ({} : RouterState) where
  Inv v s := Inv v s
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨v, l, hl, h, _, rfl⟩ := mem_edges he
    intro heq
    have := (liveCheck_spec v).1 l hl
    exact this.1 (congrArg Fin.val heq)
  inv_empty v := keepsBlockP_empty
  inv_update v Y x hx hY := inv_update v Y x hx hY
  root_update r hr Y x hx hY hown := by
    simp only [roots, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨v, _, rfl⟩
    · exact sel_root Y hY x hx (hown .conn (by simp))
    · exact conn_update v Y x hx
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨v, l, hl, h, hk, rfl⟩ := mem_edges he
    exact edge_vc v l hl h hk Y hY x hx hsrc (hown .conn (by simp))

end FatTree.Irregular.K12.VF
