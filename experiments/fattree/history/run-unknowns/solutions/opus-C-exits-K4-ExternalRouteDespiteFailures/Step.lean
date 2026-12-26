import experiments.fattree.runs.trial.Menu

/-!
# One update: it never fails, and it keeps the invariant
-/

namespace FatTree.Exits.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

theorem shape_of (i : Fin network.size) :
    network.routers[i].conditionalStatics = #[] ∧ network.routers[i].vrf.generatedRoutes = #[] ∧
    network.routers[i].ospfLocal = #[] ∧ network.routers[i].isisLocal1 = #[] ∧
    network.routers[i].isisLocal2 = #[] ∧ network.routers[i].ospf = none ∧
    network.routers[i].isis = none ∧ network.routers[i].ospfExport = none ∧
    network.routers[i].isisExport = none ∧ network.routers[i].ospfLinks = #[] ∧
    network.routers[i].isisLinks = #[] ∧ network.routers[i].announcements = #[] ∧
    network.routers[i].addPathSessions = #[] ∧
    (∀ p, network.routers[i].bgp = some p → p.aggregates = #[] ∧ (Bgp.ribSettings p).multipath = false) ∧
    (∀ l ∈ network.routers[i].bgpLinks, l.sender < 20 ∧ l.sender ≠ network.routers[i].index ∧
      l.session.reverse.additionalPaths = false ∧ l.session.reverse.localEnd.peer.generatedRoutes = #[]) ∧
    (∀ y ∈ network.routers[i].base, fabricBlocks.any (·.containsPrefix y.network) = true) := by
  have h := shape i
  simp only [routerShape, Bool.and_eq_true, Array.all_eq_true', Array.isEmpty_iff,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ?_, ?_, h16⟩
  · intro p hp
    rw [hp] at h14
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at h14
    exact h14
  · intro l hl
    have := h15 l hl
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
      Array.isEmpty_iff] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem routerOk (i : Fin network.size) : RouterOk' network.routers network.routers[i] := by
  obtain ⟨h1, h2, _, _, _, h6, h7, _, _, _, _, h12, h13, h14, h15, _⟩ := shape_of i
  refine ⟨semOk i, h6, h7, h1, h2, h12, fun p hp => (h14 p hp).1, ?_, h13⟩
  intro l hl
  have hlt := sender_lt hl
  refine ⟨network.routers[l.sender], Array.getElem?_eq_getElem hlt, ?_⟩
  have hs := links_shape i
  simp only [linkShape, Array.all_eq_true'] at hs
  have := hs l hl
  rw [Array.getElem?_eq_getElem hlt] at this
  simp only [Bool.and_eq_true] at this
  obtain ⟨⟨hdef, hrib⟩, _⟩ := this
  exact ⟨semOk ⟨l.sender, hlt⟩, hdef, (h15 l hl).2.2.1, hrib, (h15 l hl).2.2.2⟩

/-- Every announcement has a next-hop address. -/
theorem nextHop_of_announced {p : Prefix} {S : List Nat} {W : List (Fin network.size)}
    {i : Fin network.size} {x : Input} (hadm : Announced network p S W i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hadm.1 a ha
  rw [h]; rfl

/-- **Updates never fail.** -/
theorem update_eq {p : Prefix} {S : List Nat} {W : List (Fin network.size)}
    (i : Fin network.size) (Y : Fin network.size → RouterState) {x : Input}
    (hadm : Announced network p S W i x) :
    ∃ st, network.routers[i].step network.routers (network.states Y) x = .ok st ∧
      network.system.update i Y x = st := by
  obtain ⟨st, hst⟩ := step_ok' (routerOk i) (network.states Y) (nextHop_of_announced hadm)
  refine ⟨st, hst, ?_⟩
  show network.routers[i].update network.routers (network.states Y) x = st
  unfold Router.update
  rw [hst]

theorem getElem_lit (i : Fin network.size) {c : Nat} (h : i.val = c) :
    network.routers[i] = network.routers[c]! := by
  subst h; simp [getElem!_pos]

theorem wanSession_of {r : Router} {asn : Nat} {lip rip : Ip} (h : wanShape r asn lip rip = true)
    {ip : Ip} {s : Bgp.Session} (hm : (ip, s) ∈ r.externalPeers) : ip = rip ∧ WanSession s asn lip rip := by
  simp only [wanShape, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true'] at h
  have := h.2 _ hm
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := this
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  simp only [Bgp.Session.forPolicy, h2, h7, h8, h9, h3]

theorem ten_of_same {S : List Nat} {x z : Route} (hx : Ten S x) (h : SameTenants x z) : Ten S z :=
  fun t ht => (h t ht).trans (hx t ht)

/-- The WAN import of a core keeps its interface. -/
theorem external_fits {p : Prefix} {S : List Nat} (i : Fin network.size) :
    ∀ ip s, (ip, s) ∈ network.routers[i].externalPeers → ∀ x, Mn S network.routers[i].index ip x →
      InBlock (block p) x → FitsOptP (block p) (PS S network.routers[i].index)
        (Bgp.importRoute network.routers[i].config s x) := by
  intro ip s hm x hx _ y hy _
  rw [index_eq] at hx ⊢
  rw [config_eq, configAt_eq] at hy
  by_cases h8 : i.val = 8
  · rw [getElem_lit i h8] at hm; rw [h8] at hx hy ⊢
    obtain ⟨rfl, hs⟩ := wanSession_of wan8 hm
    obtain ⟨hc, ht⟩ := of_triple (wan_keeps8 hs x hx.1) hy y rfl
    exact ⟨hc, ten_of_same hx.2 ht⟩
  by_cases h9 : i.val = 9
  · rw [getElem_lit i h9] at hm; rw [h9] at hx hy ⊢
    obtain ⟨rfl, hs⟩ := wanSession_of wan9 hm
    obtain ⟨hc, ht⟩ := of_triple (wan_keeps9 hs x hx.1) hy y rfl
    exact ⟨hc, ten_of_same hx.2 ht⟩
  by_cases h10 : i.val = 10
  · rw [getElem_lit i h10] at hm; rw [h10] at hx hy ⊢
    obtain ⟨rfl, hs⟩ := wanSession_of wan10 hm
    obtain ⟨hc, ht⟩ := of_triple (wan_keeps10 hs x hx.1) hy y rfl
    exact ⟨hc, ten_of_same hx.2 ht⟩
  by_cases h11 : i.val = 11
  · rw [getElem_lit i h11] at hm; rw [h11] at hx hy ⊢
    obtain ⟨rfl, hs⟩ := wanSession_of wan11 hm
    obtain ⟨hc, ht⟩ := of_triple (wan_keeps11 hs x hx.1) hy y rfl
    exact ⟨hc, ten_of_same hx.2 ht⟩
  have := no_wan i h8 h9 h10 h11
  simp only [Array.isEmpty_iff] at this
  rw [this] at hm; simp at hm

theorem isBgp_of_C {k : Nat} {x : Route} (h : C k x) : x.isBgpRoute = true := by
  obtain ⟨⟨hg, _, hext, _⟩, _⟩ := h
  simp only [Route.isBgpRoute, hg, Bool.not_false, Bool.and_true]
  cases hb : x.bgp with
  | none => simp [communitiesOf, hb, LeanBatfish.CommunitySet.contains_empty] at hext
  | some _ => rfl

/-- **The conditions of `step_blockP`** for every router. -/
theorem blockRouter {p : Prefix} (hp : External p) (S : List Nat) (i : Fin network.size) :
    BlockRouterP network (block p) (PS S) (Mn S) network.routers[i] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, h12, _, h14, h15, h16⟩ := shape_of i
  refine ⟨?_, by rw [h1]; simp, by rw [h2]; simp, by rw [h3]; simp, by rw [h4]; simp, by rw [h5]; simp,
    by unfold OspfOwnP; rw [h6]; trivial, by unfold IsisOwnP; rw [h7]; trivial, ?_⟩
  · intro y hy hin
    exfalso
    have hf := h16 y hy
    simp only [List.any_eq_true] at hf
    obtain ⟨q, hq, hc⟩ := hf
    have hyp : y.network = p := by simpa [InBlock, block] using hin
    rw [hyp, hp q hq] at hc
    cases hc
  refine ⟨by rw [h12]; simp, fun q hq => by rw [(h14 q hq).1]; simp, ?_, external_fits i, ?_, ?_, ?_⟩
  · intro q _ name mech _ pol _ x hx _ y hy
    rw [redistribute_bgp (isBgp_of_C hx.1)] at hy
    cases hy
  · intro l hl k hk
    have hlt := sender_lt hl
    rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hk
    exact (h15 l hl).2.2.1
  · intro l hl k hk
    rw [(h15 l hl).2.2.2]; simp
  · intro l hl k hk x hx _
    refine ⟨fun y hy z hz _ => ?_, fun hb => by rw [isBgp_of_C hx.1] at hb; cases hb⟩
    rw [sender_config hl hk] at hy
    rw [config_eq] at hz; rw [index_eq]
    exact link_keeps hl hx (transfer_of_ok hy hz)

/-- **Updates keep the invariant.** -/
theorem inv_update {p : Prefix} (hp : External p) (S : List Nat) (W : List (Fin network.size))
    (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hadm : Announced network p S W v x) (hY : ∀ w, Inv p S w (Y w)) :
    Inv p S v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_eq v Y hadm
  rw [heq]
  obtain ⟨_, _, _, _, _, _, _, _, _, h10, h11, _⟩ := shape_of v
  have hk := step_blockP hst (blockRouter hp S v)
    (by rw [states_self]; exact (hY v).1 |> fun h => by rw [index_eq]; exact h)
    (fun a ha hin => by rw [index_eq]; exact menu_of_announced hp hadm ⟨v.val, by
      have := size_eq; have := v.isLt; omega⟩ a ha hin)
    (by rw [h10]; intro l hl; simp at hl)
    (by rw [h11]; intro l hl; simp at hl)
    (fun l _ => (inv_states hY l.sender).1)
  refine ⟨by rw [index_eq] at hk; exact hk, ?_⟩
  exact step_fwd hst (fwd v) (fun k => (inv_states hY k).2) (fun a ha => by
    obtain ⟨_, _, _, _, _, h⟩ := hadm.1 a ha
    rw [h]; rfl)

end FatTree.Exits.K4.Sol
