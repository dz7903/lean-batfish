import experiments.fattree.runs.trial.Step
import experiments.fattree.runs.trial.Deliv
import experiments.fattree.runs.trial.Sent
import experiments.fattree.runs.trial.Dom

/-!
# The converges-before graph
-/

namespace FatTree.Plain.K12.Sol

set_option maxRecDepth 100000
attribute [local irreducible] FatTree.Plain.K12.network

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Theory Std.WP
open IndexedCBGraph

/-- Two predicates per router: its main RIB holds its connected routes (`base`), and what it
selects for the destination (`conv`). -/
inductive Idx
  | base | conv
  deriving DecidableEq, Repr, Hashable

/-- The main RIB offers, with distance and metric 0, a forwarding route to the subnet of each of
the router's BGP links, and at `edge0_0` a connected route to the destination. -/
def Qbase (v : Fin network.size) (X : RouterState) : Prop :=
  ∃ rs, X.main = mainRib rs ∧
    (∀ l ∈ network.routers[v].bgpLinks, ∃ b ∈ rs, b.admin = 0 ∧ b.metric = 0 ∧
      b.nonRouting = false ∧ b.nonForwarding = false ∧
      b.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩) ∧
    (kind v = .e0 → ∃ b ∈ rs, b.network = FatTree.dst ∧ b.protocol = .connected ∧ b.admin = 0 ∧
      b.metric = 0 ∧ b.nonRouting = false ∧ b.generated = false ∧ b.bgp = none)

/-- The router selects a shortest route to the destination, and only such routes. -/
def Qconv (v : Fin network.size) (X : RouterState) : Prop :=
  if kind v = .e0 then ∃ y ∈ X.bgpBest, y.network = FatTree.dst ∧ OrigPost y
  else (∃ rs, X.main = mainRib rs) ∧ (∃ y ∈ X.bgpBest, y ∈ X.main ∧ y.network = FatTree.dst) ∧
    (∀ y ∈ X.bgpBest, y.network = FatTree.dst → DPre (kind v) y) ∧
    (∀ y ∈ X.main, y.network = FatTree.dst → DPre (kind v) y)

def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .base => Qbase v
  | .conv => Qconv v

def e0 : Fin network.size := ⟨108, by rw [size_eq]; decide⟩

def roots : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := .base }) ++
    [{ router := e0, own := [.base], concl := .conv }]

def edges : List (Edge network.size Idx) :=
  (List.finRange network.size).flatMap fun v =>
    network.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < network.size then
        if isStep (kind l.sender, kind v) then
          some { src := ⟨l.sender, h⟩, prem := .conv, dst := v, own := [.base], concl := .conv }
        else none
      else none

/-! ## Structural facts (no routes) -/

def linkBaseOk (r : Router) : Bool :=
  r.bgpLinks.all fun l => r.base.any fun b => b.admin == 0 && b.metric == 0 && !b.nonRouting &&
    !b.nonForwarding && b.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩

def ipsOk (r : Router) : Bool :=
  r.bgpLinks.all fun l1 => r.bgpLinks.all fun l2 =>
    l1.session.remoteIp != l2.session.remoteIp || l1.sender == l2.sender

theorem more_all : network.routers.all (fun r => linkBaseOk r && ipsOk r) = true := by native_decide

theorem link_base (v : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[v].bgpLinks) :
    ∃ b ∈ network.routers[v].base, b.admin = 0 ∧ b.metric = 0 ∧ b.nonRouting = false ∧
      b.nonForwarding = false ∧ b.network = Prefix.make l.session.remoteIp ⟨31, by decide⟩ := by
  have h := Array.all_eq_true'.mp more_all network.routers[v] (by exact Array.getElem_mem _)
  simp only [Bool.and_eq_true, linkBaseOk, ipsOk] at h
  have h1 := Array.all_eq_true'.mp h.1 l hl
  simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
  obtain ⟨b, hb, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩ := h1
  exact ⟨b, hb, h1, h2, h3, h4, h5⟩

theorem ips_distinct (v : Fin network.size) (l1 l2 : BgpLink) (h1 : l1 ∈ network.routers[v].bgpLinks)
    (h2 : l2 ∈ network.routers[v].bgpLinks) (he : l1.session.remoteIp = l2.session.remoteIp) :
    l1.sender = l2.sender := by
  have h := Array.all_eq_true'.mp more_all network.routers[v] (by exact Array.getElem_mem _)
  simp only [Bool.and_eq_true, linkBaseOk, ipsOk] at h
  have h' := Array.all_eq_true'.mp (Array.all_eq_true'.mp h.2 l1 h1) l2 h2
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h'
  exact h'.resolve_left (fun h => h he)

/-- A base route of distance and metric 0 is in the main RIB of `Qbase`, so the addresses of the
router's links resolve there. -/
theorem resolves_of_base {v : Fin network.size} {X : RouterState} (h : Qbase v X) (l : BgpLink)
    (hl : l ∈ network.routers[v].bgpLinks) :
    Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true := by
  obtain ⟨rs, hm, hrs, -⟩ := h
  obtain ⟨b, hb, h1, h2, h3, h4, h5⟩ := hrs l hl
  rw [hm]
  exact resolvable_mainRib (mem_mainRib_of_min hb h3 h1 h2) h4 (by decide) h5

/-! ## Candidates of an update -/

theorem triple_err {α : Type} {x : EvalM α} {Q : α → Prop} (h : Triple x True Q (fun _ => False)) :
    Triple x True Q (fun _ => True) := by
  obtain ⟨a, rfl, hq⟩ := of_triple_ok h
  exact Triple.iff.mpr fun _ => hq

theorem step_kinds {a b : Kind} (h : isStep (a, b) = true) :
    (a = .e0 ∧ b = .a0) ∨ (a = .a0 ∧ b = .e0x) ∨ (a = .a0 ∧ b = .c) ∨ (a = .c ∧ b = .ap) ∨
      (a = .ap ∧ b = .ep) := by
  cases a <;> cases b <;> simp [isStep] at h ⊢

theorem pin_bgp {d : Nat} {re : Regex} {x : Route} (h : PIn d re x) :
    ∃ a, x.bgp = some a ∧ x.generated = false ∧ x.isBgpRoute = true := by
  obtain ⟨a, hb, -, hg, -⟩ := h
  exact ⟨a, hb, hg, by simp [Route.isBgpRoute, hb, hg]⟩

theorem pk_bgp {k : Kind} (hk : k ≠ .e0) (hk1 : k ≠ .other) (hk2 : k ≠ .e0m) {x : Route}
    (h : Pk k x) : ∃ a, x.bgp = some a ∧ x.generated = false ∧ x.isBgpRoute = true := by
  cases k <;> first | exact absurd rfl hk | exact absurd rfl hk1 | exact absurd rfl hk2 |
    exact pin_bgp h

theorem dpre_pk {k : Kind} (hk : k ≠ .e0) {x : Route} (h : DPre k x) : SK k x := by
  cases k <;> first | exact absurd rfl hk | exact h | exact h.1

theorem deliv_mem {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hs : isStep (kind l.sender, kind v) = true) :
    ({ sender := l.sender, receiver := v.val, session := l.session,
       label := (kind l.sender, kind v.val) } : LinkSpec (Kind × Kind)) ∈ delivTable.links := by
  have hv : network.routers[v] ∈ network.routers.toList :=
    Array.mem_toList_iff.mpr (by exact Array.getElem_mem _)
  simp only [delivTable, delivLinks, List.mem_flatMap, List.mem_filterMap]
  refine ⟨network.routers[v], hv, l, Array.mem_toList_iff.mpr hl, ?_⟩
  rw [index_eq]; simp [hs]

/-- The delivery conditions together: the transfer delivers a shortest route, heard from the
sender's address. -/
theorem delivers {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hs : isStep (kind l.sender, kind v) = true) (x : Route) (hin : x.network = FatTree.dst)
    (hx : DPre (kind l.sender) x) :
    ∃ z, transfer (configAt snapshot l.sender) (configAt snapshot v) l.session x = .ok (some z) ∧
      DPost (kind v) l.session.remoteIp (some z) := by
  have hnet : ∀ p, delivTable.net = some p → x.network = p := by
    intro p hp; simp only [delivTable, Option.some.injEq] at hp; subst hp; exact hin
  have h1 := deliv_vc _ (deliv_mem hl hs) x hnet hx
  have hnet' : ∀ p, sentTable.net = some p → x.network = p := by
    intro p hp; simp only [sentTable, Option.some.injEq] at hp; subst hp; exact hin
  have hmem := deliv_mem hl hs
  have h2 := sent_vc _ hmem x hnet' hx
  simp only [delivTable, sentTable, xfer] at h1 h2
  obtain ⟨o, ho, hpost⟩ := of_triple_ok h1
  obtain ⟨o', ho', z, rfl⟩ := of_triple_ok h2
  rw [ho] at ho'; cases ho'
  rcases hpost with h | h
  · cases h
  · exact ⟨z, ho, h⟩

theorem net_of_in {y : Route} (h : InBlock block y) : y.network = FatTree.dst := by
  simp only [InBlock, block, beq_iff_eq] at h; exact h

/-- What a candidate of a router that hears `u` must be. -/
def CandQ (v : Fin network.size) (ip : Ip) (y : Route) : Prop :=
  P v y ∧ (y.bgp.map (·.receivedFrom) = some (.ip ip) → ∃ a, y.bgp = some a ∧ a.asPath.length = (kind v).d)

theorem cands_fit (v u : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[v].bgpLinks)
    (hlu : l.sender = u.val) (hstep : isStep (kind u, kind v) = true)
    (Y : Fin network.size → RouterState) (hY : ∀ w : Fin network.size, KeepsBlockP block (P w) (Y w))
    (hsrc : Qconv u (Y u)) (p : BgpProcess) (hp : network.routers[v].bgp = some p) (x : Input)
    (hx : x = #[]) (cands : Array Route)
    (hc : network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) x = .ok cands) :
    Every (FitsP block (CandQ v l.session.remoteIp)) cands := by
  have hs := struct_facts v
  have hidx := index_eq v
  have hkv : kind v ≠ .e0 := by
    rcases step_kinds hstep with h | h | h | h | h <;> rw [h.2] <;> decide
  let Pk' : Nat → Route → Prop := fun w =>
    if w = u.val ∧ kind u ≠ .e0 then DPre (kind u) else P w
  refine bgpCandidates_fits (Pold := P v) (Pk := Pk') (M := fun _ _ => False) hc ?ann ?agg ?orig
    ?ext ?addp ?gens ?send ?old ?inp ?main ?best
  · rw [hs.2.2.2.1]; simp
  · obtain ⟨p', hp', hagg, -⟩ := bgp_facts v
    rw [hp] at hp'; cases hp'; rw [hagg]; simp
  · intro name mech _ pol _ y hy hin
    obtain ⟨a, hb, hg, hbgp⟩ := pk_bgp hkv (checks v).2.2.2.2.1 (checks v).2.2.2.2.2.1 hy
    rw [redistribute_bgp hbgp]
    intro z hz; cases hz
  · intro ip s hmem; rw [hs.2.2.1] at hmem; simp at hmem
  · intro l' hl' k hk; exact (link_facts v l' hl').1
  · intro l' hl' k hk; rw [(link_facts v l' hl').2.2.1]; simp
  · intro l' hl' k hk y hy hin
    rw [cfg_eq v]
    by_cases hcase : l'.sender = u.val ∧ kind u ≠ .e0
    · simp only [Pk'] at hy
      rw [if_pos hcase] at hy
      have hyk : DPre (kind l'.sender) y := by rw [hcase.1]; exact hy
      have hst' : isStep (kind l'.sender, kind v) = true := by rw [hcase.1]; exact hstep
      have hyn : y.network = FatTree.dst := net_of_in hin
      obtain ⟨a, hb, hg, hbgp⟩ := pk_bgp hcase.2 (checks u).2.2.2.2.1 (checks u).2.2.2.2.2.1
        (dpre_pk hcase.2 hy).1
      obtain ⟨z, hz, hdp⟩ := delivers hl' hst' y hyn hyk
      refine sendFitsP_of_main (sender_cfg hl' hk) ?_ (fun h => by rw [hbgp] at h; cases h)
      apply Triple.iff.mpr
      rw [hz]
      intro _ z' hz'
      cases hz'
      obtain ⟨z'', hz'', hsk, -, -⟩ := hdp
      cases hz''
      exact ⟨hsk.1, fun _ => hsk.2⟩
    · have hy' : P l'.sender y := by simp only [Pk', hcase, ↓reduceIte] at hy; exact hy
      have ht := keep_triples hl' y hy' hin
      have hpz : ∀ o, (∀ z, o = some z → PostZ (kind l'.sender) (kind v) l'.session.remoteIp z) →
          ∀ z, o = some z → CandQ v l.session.remoteIp z := by
        intro o h z hz
        obtain ⟨-, hpk, ⟨a, hb, hrf⟩, hlen⟩ := h z hz
        refine ⟨hpk, fun hr => ?_⟩
        rw [hb] at hr
        simp only [Option.map_some, Option.some.injEq, hrf, ReceivedFrom.ip.injEq] at hr
        have hsame := ips_distinct v l' l hl' hl hr
        have hku : kind u = .e0 := by
          refine Classical.byContradiction fun hne => hcase ⟨hsame.trans hlu, hne⟩
        rw [hsame, hlu, hku] at hlen
        obtain ⟨a', hb', hl1⟩ := hlen rfl
        refine ⟨a', hb', ?_⟩
        rcases step_kinds hstep with h | h | h | h | h <;> rw [hku] at h <;>
          first | (rw [h.2, hl1]; rfl) | (cases h.1)
      exact sendFitsP_of_main (sender_cfg hl' hk) (triple_mono ht.1 hpz)
        (fun hb => ⟨(ht.2 hb).1, triple_mono (ht.2 hb).2 hpz⟩)
  · exact (Every.ofKeepsP (hY v)).1
  · intro a ha; rw [hx] at ha; simp at ha
  · intro l' hl'
    by_cases hcase : l'.sender = u.val ∧ kind u ≠ .e0
    · intro y hy hin
      simp only [Pk']
      rw [if_pos hcase]
      have hq : Qconv u (Y u) := hsrc
      unfold Qconv at hq
      rw [if_neg hcase.2] at hq
      have : network.states Y l'.sender = Y u := by rw [hcase.1, states_eq]
      rw [this] at hy
      exact hq.2.2.2 y hy (net_of_in hin)
    · have := (Every.ofKeepsP (keeps_states hY l'.sender)).1
      intro y hy hin
      simp only [Pk', hcase, ↓reduceIte]
      exact this y hy hin
  · intro l' hl'
    by_cases hcase : l'.sender = u.val ∧ kind u ≠ .e0
    · intro y hy hin
      simp only [Pk']
      rw [if_pos hcase]
      have hq : Qconv u (Y u) := hsrc
      unfold Qconv at hq
      rw [if_neg hcase.2] at hq
      have : network.states Y l'.sender = Y u := by rw [hcase.1, states_eq]
      rw [this] at hy
      exact hq.2.2.1 y hy (net_of_in hin)
    · have := (Every.ofKeepsP (keeps_states hY l'.sender)).2.2.1
      intro y hy hin
      simp only [Pk', hcase, ↓reduceIte]
      exact this y hy hin

/-! ## The CB-edges -/

theorem pk_learned {k : Kind} (hk : k = .a0 ∨ k = .e0x ∨ k = .c ∨ k = .ap ∨ k = .ep) {c : Route}
    (h : Pk k c) :
    (c.bgp.getD {}).isTrackableLocal = false := by
  have : ∀ {d re}, PIn d re c → (c.bgp.getD {}).isTrackableLocal = false := by
    intro d re h
    obtain ⟨a, hb, -, -, -, -, -, hm, -⟩ := h
    simp [hb, BgpAttrs.isTrackableLocal, hm]
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> exact this h

theorem dominates (k : Kind) (hk : k = .a0 ∨ k = .e0x ∨ k = .c ∨ k = .ap ∨ k = .ep) :
    Dominates (Pk k) (Short k) := by
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact dom_a0
  · exact dom_e0x
  · exact dom_c
  · exact dom_ap
  · exact dom_ep

theorem sk_dpre (k : Kind) (hk : k = .a0 ∨ k = .e0x ∨ k = .c ∨ k = .ap ∨ k = .ep) {b : Route}
    (h : SK k b) : DPre k b := by
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact h
  · exact h
  · refine ⟨h, ?_⟩
    obtain ⟨⟨a, hb, -, -, -, -, -, -, -, -, -, -, hre⟩, a', hb', hl⟩ := h
    rw [hb] at hb'; cases hb'
    simp only [Route.asPath, hb, Option.map_some, Option.getD_some]
    exact c_excl _ (hre hl)
  · refine ⟨h, ?_⟩
    obtain ⟨⟨a, hb, -, -, -, -, -, -, -, -, -, -, hre⟩, a', hb', hl⟩ := h
    rw [hb] at hb'; cases hb'
    simp only [Route.asPath, hb, Option.map_some, Option.getD_some]
    exact ap_excl _ (hre hl)
  · exact h

/-- The route a router delivers over a CB-edge, once its source has converged, is a candidate
of the update (up to its source). -/
theorem delivered_cand (v u : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[v].bgpLinks)
    (hlu : l.sender = u.val) (hstep : isStep (kind u, kind v) = true)
    (Y : Fin network.size → RouterState) (hsrc : Qconv u (Y u)) (hown : Qbase v (Y v))
    (p : BgpProcess) (x : Input) (cands : Array Route)
    (hc : network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
      (Rib.ofRoutes (Y v).main) x = .ok cands) :
    ∃ y ∈ cands, y.network = FatTree.dst ∧
      y.bgp.map (·.receivedFrom) = some (.ip l.session.remoteIp) := by
  have hlt := (link_facts v l hl).2.2.2.1
  have hu : (⟨l.sender, hlt⟩ : Fin network.size) = u := Fin.ext hlu
  have hk : network.routers[l.sender]? = some network.routers[u] := by
    rw [Array.getElem?_eq_getElem hlt]; congr 1; simp only [hlu]; rfl
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hsu : network.states Y l.sender = Y u := by rw [hlu]; exact states_eq Y u
  have hxs' := hxs
  rw [hsu] at hxs'
  have hst' : isStep (kind l.sender, kind v) = true := by rw [hlu]; exact hstep
  have hcfg : network.routers[u].config = configAt snapshot l.sender := by rw [hlu]; exact cfg_eq u
  obtain ⟨pu, hpu, -⟩ := bgp_facts u
  have hap := (link_facts v l hl).1
  -- The route `u` selected, and its export.
  obtain ⟨y0, hy0, hy0n, hpre, hexp⟩ : ∃ y0 ∈ (Y u).bgpBest, y0.network = FatTree.dst ∧
      DPre (kind l.sender) y0 ∧ ∀ e, Bgp.exportRoute network.routers[u].config l.session.reverse y0 =
        .ok (some e) → e ∈ xs := by
    have hq : Qconv u (Y u) := hsrc
    unfold Qconv at hq
    by_cases hku : kind u = .e0
    · rw [if_pos hku] at hq
      obtain ⟨y0, hy0, hn, a, hb, hg, h1, h2, h3, h4, hrf⟩ := hq
      refine ⟨y0, hy0, hn, ?_, fun e he => ?_⟩
      · rw [hlu, hku]; exact ⟨a, hb, hg, h1, h2, h3, h4⟩
      · exact exports_mem_self hxs' hpu hap (struct_facts u).2.2.2.2.2.2.2.2.2.1 hy0
          (by simp [hb, hrf]) he
    · rw [if_neg hku] at hq
      obtain ⟨⟨rs, hrs⟩, ⟨y0, hy0, hym, hn⟩, hall, -⟩ := hq
      refine ⟨y0, hy0, hn, by rw [hlu]; exact hall y0 hy0 hn, fun e he => ?_⟩
      refine exports_mem hxs' hpu hap hy0 ?_ he
      rw [hrs]
      exact isActive_mainRib (by rw [← hrs]; exact hym)
  obtain ⟨z, hz, hdp⟩ := delivers hl hst' y0 hy0n hpre
  obtain ⟨e, he, hi⟩ := ok_of_transfer hz
  rw [← hcfg] at he
  have hexs := hexp e he
  rw [← cfg_eq v] at hi
  obtain ⟨z', hz', -, hnh, a, hb, hrf⟩ := hdp
  cases hz'
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn; rw [hnh]; simp [resolves_of_base hown l hl]
  obtain ⟨y, hy, hsk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hexs z hi hres
  simp only [sourceKey, Prod.mk.injEq] at hsk
  have hzn : z.network = FatTree.dst := by
    rw [(Reasoning.importRoute_network hi).1, (Reasoning.exportRoute_network he).1, hy0n]
  refine ⟨y, hy, hsk.1.trans hzn, ?_⟩
  rw [hsk.2.1, hb]
  simp [hrf]

theorem kind_v (u v : Fin network.size) (hstep : isStep (kind u, kind v) = true) :
    kind v = .a0 ∨ kind v = .e0x ∨ kind v = .c ∨ kind v = .ap ∨ kind v = .ep := by
  rcases step_kinds hstep with h | h | h | h | h <;> simp [h.2]

/-- **A CB-edge**: once the source has converged (and the router's main RIB holds its
connected routes), the router converges. -/
theorem edge_vc (v u : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[v].bgpLinks)
    (hlu : l.sender = u.val) (hstep : isStep (kind u, kind v) = true)
    (Y : Fin network.size → RouterState) (x : Input) (hx : x = #[])
    (hY : ∀ w : Fin network.size, KeepsBlockP block (P w) (Y w))
    (hsrc : Qconv u (Y u)) (hown : Qbase v (Y v)) :
    Qconv v (network.system.update v Y x) := by
  have hkv := kind_v u v hstep
  have hkv0 : kind v ≠ .e0 := by rcases hkv with h | h | h | h | h <;> rw [h] <;> decide
  obtain ⟨st, hst, hup⟩ := update_ok network stepCheck_ok v Y x (by simp [hx])
  rw [hup]
  obtain ⟨p, cands, hp, hc, hsel, hmain, hmp⟩ := step_struct v Y x st hst
  have hfit := cands_fit v u l hl hlu hstep Y hY hsrc p hp x hx cands hc
  obtain ⟨y, hy, hyn, hyr⟩ := delivered_cand v u l hl hlu hstep Y hsrc hown p x cands hc
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 :=
    congrArg Prod.snd hsel
  have hC : ∀ c ∈ cands, c.network = FatTree.dst → Pk (kind v) c := fun c hc' hn =>
    (hfit c hc' (by show block c.network = true; simp [block, hn])).1
  have hyS : Short (kind v) y := by
    have := (hfit y hy (by show block y.network = true; simp [block, hyn])).2 hyr
    exact this
  have hall := selectBgp_dominant_of (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main)
    (old := (Y v).bgp) (p := FatTree.dst) hC (fun c hc' => pk_learned hkv hc') ⟨y, hy, hyn, hyS⟩
    (dominates (kind v) hkv)
  have hdpre : ∀ b ∈ st.bgpBest, b.network = FatTree.dst → DPre (kind v) b := by
    intro b hb hbn
    rw [hbest] at hb
    exact sk_dpre (kind v) hkv ⟨hC b (mem_selectBgp (Or.inr hb)) hbn, hall b hb hbn⟩
  unfold Qconv
  rw [if_neg hkv0]
  have hmain_best : ∀ m ∈ st.main, m.network = FatTree.dst → m ∈ st.bgpBest := by
    intro m hm hmn
    rw [hmain] at hm
    rcases Array.mem_append.mp (mem_mainRib hm) with hb | hb
    · exact absurd (base_facts v m hb (by simp [block, hmn])).1 hkv0
    · exact (Array.mem_filter.mp hb).1
  refine ⟨⟨_, hmain⟩, ?_, hdpre, fun m hm hmn => hdpre m (hmain_best m hm hmn) hmn⟩
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  rw [← hbest] at hb
  have hbn' : b.network = FatTree.dst := hbn.trans hyn
  have hbnr : b.nonRouting = false := by
    have h := (dpre_pk hkv0 (hdpre b hb hbn')).1
    have : ∀ {d re}, PIn d re b → b.nonRouting = false := by
      intro d re h; obtain ⟨a, -, -, -, hnr, -⟩ := h; exact hnr
    rcases hkv with hk | hk | hk | hk | hk <;> rw [hk] at h <;> exact this h
  obtain ⟨m, hm, hmn⟩ := mainRib_nonempty (rs := network.routers[v].base ++
    st.bgpBest.filter (!·.nonRouting)) (p := FatTree.dst)
    ⟨b, Array.mem_append.mpr (Or.inr (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩)), hbn', hbnr⟩
  rw [← hmain] at hm
  exact ⟨m, hmain_best m hm hmn, hm, hmn⟩

/-! ## The CB-roots -/

/-- A route that redistribution gives from the old main RIB leaves a candidate for its network. -/
theorem originated_cand {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain input = .ok cands) {name : Option String}
    {mech : OriginMechanism}
    (hnm : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
      [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, .network)]
      else [(p.redistributionPolicy, .redistribute)]))
    {pol : RoutingPolicy} (hpol : name.bind r.config.routingPolicies.find? = some pol)
    {x : Route} (hx : x ∈ old.main)
    (hsome : ∀ o, Bgp.redistribute r.config p pol mech x = .ok o → ∃ z, o = some z) :
    ∃ y ∈ cands, y.network = x.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨announced, _, h⟩ := bind_ok h
  obtain ⟨received, _, h⟩ := bind_ok h
  obtain ⟨external, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  obtain ⟨zs, hzs⟩ := collect_each horig hnm
  simp only [hpol] at hzs
  obtain ⟨ws, hws⟩ := collect_each hzs (Array.mem_toList_iff.mpr hx)
  obtain ⟨o, ho, hws'⟩ := bind_ok hws
  obtain ⟨z, rfl⟩ := hsome o ho
  have hzw : z ∈ ws := by
    simp only [pure, Except.pure, Except.ok.injEq] at hws'
    subst hws'; simp
  have hzo : z ∈ originated := collect_mem horig hnm (by simpa [hpol] using hzs)
    (collect_mem hzs (Array.mem_toList_iff.mpr hx) hws hzw)
  obtain ⟨y1, hy1, hy1n⟩ := localBest_nonempty (p := p) hzo
  obtain ⟨y, hy, hk⟩ := evictSameSource_source (rs := localBest p originated ++ _ ++ aggs)
    (Array.mem_append_left _ (Array.mem_append_left _ hy1))
  refine ⟨y, hy, ?_⟩
  simp only [sourceKey, Prod.mk.injEq] at hk
  rw [hk.1, hy1n, (Reasoning.redistribute_network ho).symm]

theorem e0_facts : kind e0 = .e0 ∧
    (network.routers[e0].base.any fun b => b.network == FatTree.dst && b.protocol == .connected &&
      b.admin == 0 && b.metric == 0 && !b.nonRouting && !b.generated && b.bgp.isNone) = true ∧
    ((configAt snapshot 108).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").isSome =
      true := by
  native_decide

theorem polE0_eq : (configAt snapshot 108).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" =
    some polE0 := by
  have h := e0_facts.2.2
  unfold polE0
  cases hf : (configAt snapshot 108).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~" with
  | none => rw [hf] at h; cases h
  | some q => rfl

theorem base_root (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : x = #[]) : Qbase v (network.system.update v Y x) := by
  obtain ⟨st, hst, hup⟩ := update_ok network stepCheck_ok v Y x (by simp [hx])
  rw [hup]
  obtain ⟨p, cands, hp, hc, hsel, hmain, hmp⟩ := step_struct v Y x st hst
  refine ⟨_, hmain, fun l hl => ?_, fun hk => ?_⟩
  · obtain ⟨b, hb, h⟩ := link_base v l hl
    exact ⟨b, Array.mem_append_left _ hb, h⟩
  · have hv : v = e0 := Fin.ext (e0_index hk)
    subst hv
    have hb0 := e0_facts.2.1
    simp only [Array.any_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      Option.isNone_iff_eq_none] at hb0
    obtain ⟨b0, hb0m, ⟨⟨⟨⟨⟨⟨hn, hpr⟩, ha⟩, hm⟩, hnr⟩, hg⟩, hbb⟩⟩ := hb0
    exact ⟨b0, Array.mem_append_left _ hb0m, hn, hpr, ha, hm, hnr, hg, hbb⟩

/-- What `edge0_0` holds for the destination is its own route. -/
theorem e0_cands (Y : Fin network.size → RouterState) (x : Input) (hx : x = #[])
    (hY : ∀ w : Fin network.size, KeepsBlockP block (P w) (Y w)) (p : BgpProcess)
    (hp : network.routers[e0].bgp = some p) (cands : Array Route)
    (hc : network.routers[e0].bgpCandidates network.routers p (network.states Y) (Y e0)
      (Rib.ofRoutes (Y e0).main) x = .ok cands) :
    Every (FitsP block OrigPost) cands := by
  have hs := struct_facts e0
  have hk : kind e0 = .e0 := e0_facts.1
  refine bgpCandidates_fits (Pold := P e0) (Pk := P) (M := fun _ _ => False) hc ?ann ?agg ?orig
    ?ext ?addp ?gens ?send ?old ?inp ?main ?best
  · rw [hs.2.2.2.1]; simp
  · obtain ⟨p', hp', hagg, -⟩ := bgp_facts e0
    rw [hp] at hp'; cases hp'; rw [hagg]; simp
  · intro name mech hnm pol hpol y hy hin
    by_cases hbgp : y.isBgpRoute = true
    · rw [redistribute_bgp hbgp]; intro z hz; cases hz
    · have hy' : PE0 y := by unfold P at hy; rw [hk] at hy; exact hy
      obtain ⟨hg, _⟩ := hy'
      have hb : y.bgp = none := by
        cases hb : y.bgp with
        | none => rfl
        | some a => simp [Route.isBgpRoute, hb, hg] at hbgp
      obtain ⟨p', hp', -, hinp, -, -, hred⟩ := bgp_facts e0
      rw [hp] at hp'; cases hp'
      have hexp := hs.2.2.2.2.2.2.2.2.2.1
      simp only [bgpOrigination, hexp, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false] at hnm
      rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hred hk] at hpol
        have hc' : network.routers[e0].config = configAt snapshot 108 := cfg_eq e0
        rw [hc'] at hpol ⊢
        simp only [Option.bind_some] at hpol
        rw [polE0_eq] at hpol
        cases hpol
        intro z hz _
        exact of_triple (orig_fits p y hb hg (net_of_in hin)) hz z rfl
      · rw [hinp] at hpol; cases hpol
  · intro ip s hmem; rw [hs.2.2.1] at hmem; simp at hmem
  · intro l' hl' k hk'; exact (link_facts e0 l' hl').1
  · intro l' hl' k hk'; rw [(link_facts e0 l' hl').2.2.1]; simp
  · intro l' hl' k hk' y hy hin
    rw [cfg_eq e0]
    have ht := keep_triples hl' y hy hin
    have hpz : ∀ o, (∀ z, o = some z → PostZ (kind l'.sender) (kind e0) l'.session.remoteIp z) →
        ∀ z, o = some z → OrigPost z := by
      intro o h z hz
      exact absurd hk (h z hz).1
    exact sendFitsP_of_main (sender_cfg hl' hk') (triple_mono ht.1 hpz)
      (fun hb => ⟨(ht.2 hb).1, triple_mono (ht.2 hb).2 hpz⟩)
  · exact (Every.ofKeepsP (hY e0)).1
  · intro a ha; rw [hx] at ha; simp at ha
  · intro l' _; exact (Every.ofKeepsP (keeps_states hY l'.sender)).1
  · intro l' _; exact (Every.ofKeepsP (keeps_states hY l'.sender)).2.2.1

/-- **The CB-root of `edge0_0`**: once its main RIB holds its connected routes, it selects its own
route to the destination. -/
theorem e0_root (Y : Fin network.size → RouterState) (x : Input) (hx : x = #[])
    (hY : ∀ w : Fin network.size, KeepsBlockP block (P w) (Y w)) (hown : Qbase e0 (Y e0)) :
    Qconv e0 (network.system.update e0 Y x) := by
  have hk : kind e0 = .e0 := e0_facts.1
  obtain ⟨st, hst, hup⟩ := update_ok network stepCheck_ok e0 Y x (by simp [hx])
  rw [hup]
  obtain ⟨p, cands, hp, hc, hsel, hmain, hmp⟩ := step_struct e0 Y x st hst
  have hfit := e0_cands Y x hx hY p hp cands hc
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y e0).main) (Y e0).bgp cands).2 :=
    congrArg Prod.snd hsel
  -- The connected route of the destination, in the old main RIB.
  obtain ⟨rs, hrs, -, hbase⟩ := hown
  obtain ⟨b0, hb0rs, hn, hpr, ha, hm, hnr, hg, hbb⟩ := hbase hk
  have hb0main : b0 ∈ (Y e0).main := by
    rw [hrs]; exact mem_mainRib_of_min hb0rs hnr ha hm
  obtain ⟨p', hp', -, -, -, -, hred⟩ := bgp_facts e0
  rw [hp] at hp'; cases hp'
  have hexp := (struct_facts e0).2.2.2.2.2.2.2.2.2.1
  have hc' : network.routers[e0].config = configAt snapshot 108 := cfg_eq e0
  obtain ⟨y, hy, hyn⟩ := originated_cand hc (name := p.redistributionPolicy) (mech := .redistribute)
    (by rw [hexp]; simp) (pol := polE0) (by rw [hred hk, hc']; simpa using polE0_eq) hb0main
    (fun o ho => by
      rw [hc'] at ho
      obtain ⟨z, hz⟩ := of_triple (orig_some p b0 hbb hg hn hpr) ho
      exact ⟨z, hz⟩)
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y e0).main) (old := (Y e0).bgp) hy
  have hbn' : b.network = FatTree.dst := hbn.trans (hyn.trans hn)
  have hbc := mem_selectBgp (Or.inr hb)
  unfold Qconv
  rw [if_pos hk, hbest]
  exact ⟨b, hb, hbn', hfit b hbc (by show block b.network = true; simp [block, hbn'])⟩

end FatTree.Plain.K12.Sol
