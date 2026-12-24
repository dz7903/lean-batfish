import experiments.fattree.runs.trial.Inv

/-!
# The CB-graph of the network and its verification conditions

Converged predicates (`Q`), stated on the routers' tables and routes' attributes:

* `nh`: the router's main RIB resolves the addresses of its BGP neighbors (and, at `edge0_0`,
  holds its connected route for the destination);
* `sel`: the router selects a BGP route for the destination.
-/

namespace FatTree.Irregular.K12.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory
  IndexedCBGraph Std.WP Reasoning

set_option maxRecDepth 100000

attribute [local irreducible] network

def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .nh, x => (∀ l ∈ (network.routers[v]).bgpLinks,
        Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
      (role v.1 = .E00 → ∃ c ∈ x.main, c.network = FatTree.dst ∧ c.protocol = .connected ∧
        c.bgp = none ∧ c.generated = false)
  | .sel, x => ∃ b ∈ x.bgpBest, b.network = FatTree.dst ∧ b.bgp.isSome = true

theorem states_fin (Y : Fin network.size → RouterState) (i : Fin network.size) :
    network.states Y i.1 = Y i := by
  simp [Network.states, i.isLt]

theorem update_step (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Quiet network v x) :
    ∃ st, (network.routers[v]).step network.routers (network.states Y) #[] = .ok st ∧
      network.system.update v Y x = st := by
  have hx' : x = #[] := hx
  subst hx'
  exact update_ok network stepCheck_eq v Y #[] (by simp)

theorem iface_isSome {ρ : Role} {x : Route} (h : Iface ρ x) (hρ : ρ ≠ .E00) :
    x.bgp.isSome = true := by
  cases ρ <;> simp_all [Iface]

/-! ## Roots -/

theorem nh_step (v : Fin network.size) (Y : Fin network.size → RouterState) {st : RouterState}
    (h : (network.routers[v]).step network.routers (network.states Y) #[] = .ok st) :
    Q v .nh st := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  have hbase : ∀ c ∈ (network.routers[v]).base, c.nonRouting = false → c.admin = 0 →
      c.metric = 0 → c ∈ st.main := by
    intro c hc hnr ha hm
    rw [hmain]
    exact mem_mainRib_of_zero
      (by repeat (first | exact hc | apply Array.mem_append_left)) hnr ha hm
  refine ⟨fun l hl => ?_, fun hr => ?_⟩
  · obtain ⟨-, -, -, -, -, c, hc, hcn, ha, hm, hnr, hnf⟩ := (facts v).links l hl
    have hcm := hbase c hc hnr ha hm
    rw [hmain] at hcm ⊢
    exact resolvable_mainRib hcm hnf c.network.len.isLt hcn
  · have E := e00Facts
    have hv := E.unique v hr
    subst hv
    obtain ⟨c, hc, hn, hp, hb, hg, ha, hm, hnr⟩ := E.base
    exact ⟨c, hbase c hc hnr ha hm, hn, hp, hb, hg⟩

theorem e00_sel_step (Y : Fin network.size → RouterState)
    (hY : ∀ w, KeepsBlockP block (P w.1) (Y w)) (hown : Q e00 .nh (Y e00)) {st : RouterState}
    (h : (network.routers[e00]).step network.routers (network.states Y) #[] = .ok st) :
    Q e00 .sel st := by
  have E := e00Facts
  have F := facts e00
  obtain ⟨c, hc, hcn, hcp, hcb, hcg⟩ := hown.2 E.isE00
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨p, hp, hred, _⟩ := E.bgp
  obtain ⟨cands, hcands, heq⟩ := Router.bgpStep_cands hp hbgp
  rw [F.index, states_fin] at hcands
  obtain ⟨pol, hpol⟩ := E.pol
  obtain ⟨o, ho, z, rfl, hzn⟩ := of_triple_ok (origin_delivers p pol hpol c hcn hcp hcb hcg)
  have hnm : (some redistName, OriginMechanism.redistribute) ∈
      bgpOrigination (network.routers[e00]).config p := by
    unfold bgpOrigination; split <;> simp [hred]
  have hpol' : (some redistName).bind (network.routers[e00]).config.routingPolicies.find? =
      some pol := by
    rw [F.config]; exact hpol
  have ho' : Bgp.redistribute (configAt snapshot e00.1) p pol .redistribute c = .ok (some z) := ho
  rw [← F.config] at ho'
  obtain ⟨y, hy, hyn⟩ := bgpCandidates_originated hcands hnm hpol' hc ho'
  rw [F.index, states_fin] at heq
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y e00).main) (old := (Y e00).bgp) hy
  have hbest : st.bgpBest = _ := congrArg Prod.snd heq
  rw [← hbest] at hb
  refine ⟨b, hb, hbn.trans (hyn.trans hzn), ?_⟩
  -- Every candidate for the destination at `edge0_0` is a BGP route.
  have hall := bgpCandidates_fits (block := block) (Q := fun z => Iface .E00 z ∧ z.bgp.isSome = true)
    (Pold := P e00.1) (Pk := P) (M := fun _ _ => False) hcands
    (by rw [F.announcements]; simp)
    ((facts e00).bgp.elim fun p' ⟨hp', hagg⟩ => by rw [hp] at hp'; cases hp'; exact hagg)
    (origin_fits e00 _ (fun z h => ⟨by have := h.1; unfold P at this; rwa [E.isE00] at this, h.2⟩)
      p hp)
    (fun ip s hmem => by rw [F.externalPeers] at hmem; simp at hmem)
    (fun l hl k _ => (F.links l hl).1) (fun l hl k _ => (F.links l hl).2.2.1)
    (send_fits e00 _ fun z h => ⟨by have := h.1; unfold P at this; rwa [E.isE00] at this, h.2⟩)
    (Every.ofKeepsP (hY e00)).1 (by simp)
    (fun l _ => (Every.ofKeepsP (keeps_states Y hY l.sender)).1)
    (fun l _ => (Every.ofKeepsP (keeps_states Y hY l.sender)).2.2.1)
  have hbc : b ∈ cands := by
    rw [hbest] at hb; exact mem_selectBgp (Or.inr hb)
  exact (hall b hbc (inBlock_dst (hbn.trans (hyn.trans hzn)))).2

/-! ## Edges -/

theorem edge_sel_step (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ (network.routers[v]).bgpLinks) (hlt : l.sender < network.size)
    (hd : delivers (role l.sender) (role v.1) = true) (Y : Fin network.size → RouterState)
    (hY : ∀ w, KeepsBlockP block (P w.1) (Y w)) (hsrc : Q ⟨l.sender, hlt⟩ .sel (Y ⟨l.sender, hlt⟩))
    (hown : Q v .nh (Y v)) {st : RouterState}
    (h : (network.routers[v]).step network.routers (network.states Y) #[] = .ok st) :
    Q v .sel st := by
  have F := facts v
  let u : Fin network.size := ⟨l.sender, hlt⟩
  have Fu := facts u
  obtain ⟨b, hb, hbn, hbs⟩ := hsrc
  have hPb : P l.sender b := (Every.ofKeepsP (hY u)).2.2.1 b hb (inBlock_dst hbn)
  obtain ⟨e, he, z, hz, hzn, hznh, hPz, hzs⟩ := link_deliver v hl hd b hPb hbn hbs
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨p, hp, _⟩ := F.bgp
  obtain ⟨cands, hcands, heq⟩ := Router.bgpStep_cands hp hbgp
  rw [F.index, states_fin] at hcands heq
  have hk : network.routers[l.sender]? = some (network.routers[u]) :=
    Array.getElem?_eq_getElem hlt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  obtain ⟨pu, hpu, _⟩ := Fu.bgp
  obtain ⟨hap, hai, -⟩ := F.links l hl
  have hb' : b ∈ (network.states Y l.sender).bgpBest := by
    rw [show l.sender = u.1 from rfl, states_fin]; exact hb
  have he' : Bgp.exportRoute (network.routers[u]).config l.session.reverse b = .ok (some e) := by
    rw [Fu.config]; exact he
  have hex := exports_mem_inactive hxs hpu hap hai hb' he'
  have hz' : Bgp.importRoute (network.routers[v]).config l.session e = .ok (some z) := by
    rw [F.config]; exact hz
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    simp [resolvedIn, hznh, hown.1 l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hex z hz' hres
  have hyn : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyk
    simp only [sourceKey] at this
    rw [this, hzn]
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hbest : st.bgpBest = _ := congrArg Prod.snd heq
  rw [← hbest] at hb'
  refine ⟨b', hb', hb'n.trans hyn, ?_⟩
  have hinv := inv_step v Y hY h
  have hPb' : P v.1 b' := (Every.ofKeepsP hinv).2.2.1 b' hb' (inBlock_dst (hb'n.trans hyn))
  refine iface_isSome hPb' fun hr => ?_
  rw [hr] at hd
  cases h' : role l.sender <;> simp [h', delivers] at hd

/-! ## The CB-graph -/

theorem mem_roots {r : Root network.size Idx} (hr : r ∈ roots) :
    (∃ v, r = { router := v, concl := .nh }) ∨ r = { router := e00, own := [.nh], concl := .sel } := by
  simp only [roots, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_singleton] at hr
  rcases hr with ⟨v, rfl⟩ | rfl
  · exact Or.inl ⟨v, rfl⟩
  · exact Or.inr rfl

theorem mem_edges {e : Edge network.size Idx} (he : e ∈ edges) :
    ∃ v : Fin network.size, ∃ l ∈ (network.routers[v]).bgpLinks, ∃ hlt : l.sender < network.size,
      delivers (role l.sender) (role v.1) = true ∧
      e = { src := ⟨l.sender, hlt⟩, prem := .sel, dst := v, own := [.nh], concl := .sel } := by
  simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, edgesOf,
    List.mem_filterMap] at he
  obtain ⟨v, l, hl, he⟩ := he
  split at he
  · rename_i hlt
    split at he
    · rename_i hd
      cases he
      exact ⟨v, l, Array.mem_toList_iff.mp hl, hlt, hd, rfl⟩
    · cases he
  · cases he

def graph : SystemCBGraph network.system (Quiet network) Idx ({} : RouterState) where
  Inv v x := KeepsBlockP block (P v.1) x
  Q := Q
  roots := roots
  edges := edges
  edge_ne e he := by
    obtain ⟨v, l, hl, hlt, _, rfl⟩ := mem_edges he
    intro h
    exact ((facts v).links l hl).2.2.2.2.1 (congrArg Fin.val h)
  inv_empty _ := keepsBlockP_empty
  inv_update v Y x hx hY := by
    obtain ⟨st, h, he⟩ := update_step v Y x hx
    rw [he]
    exact inv_step v Y hY h
  root_update r hr Y x hx hY hown := by
    rcases mem_roots hr with ⟨v, rfl⟩ | rfl
    · obtain ⟨st, h, he⟩ := update_step v Y x hx
      rw [he]
      exact nh_step v Y h
    · obtain ⟨st, h, he⟩ := update_step e00 Y x hx
      rw [he]
      exact e00_sel_step Y hY (hown .nh (by simp)) h
  edge_update e he Y x hx hY hsrc hown := by
    obtain ⟨v, l, hl, hlt, hd, rfl⟩ := mem_edges he
    obtain ⟨st, h, hu⟩ := update_step v Y x hx
    rw [hu]
    exact edge_sel_step v hl hlt hd Y hY hsrc (hown .nh (by simp)) h

end FatTree.Irregular.K12.Proof
