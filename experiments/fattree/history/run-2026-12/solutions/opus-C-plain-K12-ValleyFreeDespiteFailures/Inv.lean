import experiments.fattree.runs.trial.Keep
import experiments.fattree.runs.trial.Orig
import experiments.fattree.runs.trial.Lemmas

/-!
# Structural facts about the network, and the invariant
-/

namespace FatTree.Plain.K12.Sol

set_option maxRecDepth 100000
attribute [local irreducible] FatTree.Plain.K12.network

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt

/-- The block: the destination. -/
def block (p : Prefix) : Bool := p == FatTree.dst

/-- The interface of router `i`. -/
def P (i : Nat) : Route → Prop := Pk (kind i)

/-- No peer outside the network. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => False

/-! ## Structure, by computation (no routes) -/

theorem hosts_ok : ∀ i : Fin network.size, i.val < snapshot.configs.size ∧
    uniqueHost snapshot (snapshot.configs[i.val]!).hostname = true ∧
    network.routers[i].config.hostname = (snapshot.configs[i.val]!).hostname ∧
    network.routers[i].index = i.val := by
  native_decide

theorem net_eq : network = Network.ofSnapshot snapshot := by
  unfold network; rfl

theorem cfg_mem : ∀ i : Fin network.size, network.routers[i].config ∈ snapshot.configs := by
  have := config_mem_of_ofSnapshot snapshot (m := fun _ => true)
  rw [← net_eq] at this
  exact this

theorem cfg_eq (i : Fin network.size) : network.routers[i].config = configAt snapshot i := by
  obtain ⟨hlt, hu, hn, -⟩ := hosts_ok i
  rw [configAt_eq, getElem!_pos snapshot.configs i.val hlt]
  rw [getElem!_pos snapshot.configs i.val hlt] at hu hn
  exact config_eq_of_hostname snapshot (cfg_mem i) hlt hu hn

theorem index_eq (i : Fin network.size) : network.routers[i].index = i.val := (hosts_ok i).2.2.2

theorem size_eq : network.size = 180 := by native_decide

/-- The structural facts about a router that the proof needs (no routes). -/
def structOk (r : Router) : Bool :=
  r.ospf.isNone && r.isis.isNone && r.externalPeers.isEmpty && r.announcements.isEmpty &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  r.ospfLocal.isEmpty && r.isisLocal1.isEmpty && r.isisLocal2.isEmpty &&
  r.config.exportBgpFromBgpRib && r.addPathSessions.isEmpty

def bgpOk (r : Router) : Bool :=
  match r.bgp with
  | some p => p.aggregates.isEmpty && p.independentNetworkPolicy.isNone && !p.multipathEbgp &&
      !p.multipathIbgp &&
      (kind r.index != .e0 || p.redistributionPolicy == some "~BGP_REDISTRIBUTION_POLICY:default~")
  | none => false

def linksOk (r : Router) : Bool :=
  r.bgpLinks.all fun l => !l.session.reverse.additionalPaths && !l.session.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty && decide (l.sender < 180) &&
    decide (l.sender ≠ r.index)

def baseOk (r : Router) : Bool :=
  r.base.all fun y => !block y.network || (kind r.index == .e0 && !y.generated && y.bgp.isNone)

theorem checks_all : network.routers.all (fun r => structOk r && bgpOk r && linksOk r && baseOk r &&
    kind r.index != .other && kind r.index != .e0m && (kind r.index == .e0) == (r.index == 108)) = true := by
  native_decide

theorem checks (i : Fin network.size) :
    structOk network.routers[i] = true ∧ bgpOk network.routers[i] = true ∧
    linksOk network.routers[i] = true ∧ baseOk network.routers[i] = true ∧
    kind i ≠ .other ∧ kind i ≠ .e0m ∧ (kind i = .e0 ↔ i.val = 108) := by
  have h := Array.all_eq_true'.mp checks_all network.routers[i] (by exact Array.getElem_mem _)
  rw [index_eq] at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  rw [← beq_iff_eq, h7, beq_iff_eq]

theorem struct_facts (i : Fin network.size) :
    network.routers[i].ospf = none ∧ network.routers[i].isis = none ∧
    network.routers[i].externalPeers = #[] ∧ network.routers[i].announcements = #[] ∧
    network.routers[i].conditionalStatics = #[] ∧ network.routers[i].vrf.generatedRoutes = #[] ∧
    network.routers[i].ospfLocal = #[] ∧ network.routers[i].isisLocal1 = #[] ∧
    network.routers[i].isisLocal2 = #[] ∧ network.routers[i].config.exportBgpFromBgpRib = true ∧
    network.routers[i].addPathSessions = #[] := by
  have h := (checks i).1
  simp only [structOk, Bool.and_eq_true, Option.isNone_iff_eq_none, Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem bgp_facts (i : Fin network.size) : ∃ p, network.routers[i].bgp = some p ∧
    p.aggregates = #[] ∧ p.independentNetworkPolicy = none ∧ p.multipathEbgp = false ∧
    p.multipathIbgp = false ∧
    (kind i = .e0 → p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~") := by
  have h := (checks i).2.1
  unfold bgpOk at h
  rw [index_eq] at h
  split at h
  · rename_i p hp
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Option.isNone_iff_eq_none, Bool.not_eq_true',
      Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨p, hp, h1, h2, h3, h4, fun he => h5.resolve_left (fun h => h he)⟩
  · cases h

theorem link_facts (i : Fin network.size) (l : BgpLink) (hl : l ∈ network.routers[i].bgpLinks) :
    l.session.reverse.additionalPaths = false ∧ l.session.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧ l.sender < network.size ∧
    l.sender ≠ i.val := by
  have h := Array.all_eq_true'.mp (checks i).2.2.1 l hl
  rw [index_eq] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, size_eq ▸ h4, h5⟩

theorem base_facts (i : Fin network.size) (y : Route) (hy : y ∈ network.routers[i].base)
    (hin : block y.network = true) : kind i = .e0 ∧ y.generated = false ∧ y.bgp = none := by
  have h := Array.all_eq_true'.mp (checks i).2.2.2.1 y hy
  rw [index_eq] at h
  simp only [hin, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-! ## The link conditions in usable form -/

open Std.WP

/-- What the keep conditions give of a route delivered from a router of kind `ks` to one of
kind `kv` over a session whose remote address is `ip`. -/
def PostZ (ks kv : Kind) (ip : Ip) (z : Route) : Prop :=
  kv ≠ .e0 ∧ Pk kv z ∧ (∃ a, z.bgp = some a ∧ a.receivedFrom = .ip ip) ∧
    (ks = .e0 → ∃ a, z.bgp = some a ∧ a.asPath.length = 1)

theorem postL_imp (ks ks' kv : Kind) (hks : ks = .e0 → ks' = .e0 ∨ ks' = .e0m)
    (hks' : ks' = .e0 ∨ ks' = .e0m → ks = .e0) (ip : Ip) (o : Option Route)
    (h : PostL ks' kv ip o) : ∀ z, o = some z → PostZ ks kv ip z := by
  intro z hz
  subst hz
  have hk : (ks' = .e0 ∨ ks' = .e0m) ∨ ¬ (ks' = .e0 ∨ ks' = .e0m) := Classical.em _
  rcases hk with hk | hk
  · have h' : PostK kv ip (some z) ∧ ∀ z', some z = some z' → ∃ a, z'.bgp = some a ∧ a.asPath.length = 1 := by
      rcases hk with rfl | rfl <;> exact h
    have hlen := h'.2 z rfl
    cases kv <;> simp only [PostK, reduceCtorEq] at h' <;>
      first
      | exact ⟨by decide, (h'.1 z rfl).1, (h'.1 z rfl).2, fun _ => hlen⟩
      | exact h'.1.elim
  · have h' : PostK kv ip (some z) := by
      cases ks' <;> simp at hk <;> exact h
    cases kv <;> simp only [PostK, reduceCtorEq] at h' <;>
      first
      | exact ⟨by decide, (h' z rfl).1, (h' z rfl).2, fun he => absurd (hks he) hk⟩
      | exact h'.elim

theorem keep_mem {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    ({ sender := l.sender, receiver := v.val, session := l.session,
       label := (kind l.sender, kind v.val) } : LinkSpec (Kind × Kind)) ∈ keepTable.links ∧
    (kind l.sender = .e0 →
      ({ sender := l.sender, receiver := v.val, session := l.session, main := true,
         label := (.e0m, kind v.val) } : LinkSpec (Kind × Kind)) ∈ keepTable.links) := by
  have hv : network.routers[v] ∈ network.routers.toList :=
    Array.mem_toList_iff.mpr (by exact Array.getElem_mem _)
  have hidx := index_eq v
  constructor
  · simp only [keepTable, keepLinks, List.mem_flatMap]
    refine ⟨network.routers[v], hv, l, Array.mem_toList_iff.mpr hl, ?_⟩
    rw [hidx]; simp
  · intro he
    simp only [keepTable, keepLinks, List.mem_flatMap]
    refine ⟨network.routers[v], hv, l, Array.mem_toList_iff.mpr hl, ?_⟩
    rw [hidx]; simp [he]

theorem sender_cfg {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) :
    k.config = configAt snapshot l.sender := by
  have hlt := (link_facts v l hl).2.2.2.1
  rw [Array.getElem?_eq_getElem hlt] at hk
  cases hk
  exact cfg_eq ⟨l.sender, hlt⟩

/-- The keep conditions, for a route of the sender's interface: what the transfer (over BGP, or
from the main RIB) delivers satisfies `PostZ`. -/
theorem keep_triples {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (x : Route) (hx : P l.sender x) (hin : block x.network = true) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot v) l.session x) True
      (fun o => ∀ z, o = some z → PostZ (kind l.sender) (kind v) l.session.remoteIp z) (fun _ => True) ∧
    (x.isBgpRoute = false → x.generated = false ∧
      Triple (transferMain (configAt snapshot l.sender) (configAt snapshot v) l.session x) True
        (fun o => ∀ z, o = some z → PostZ (kind l.sender) (kind v) l.session.remoteIp z)
        (fun _ => True)) := by
  have hnet : ∀ p, keepTable.net = some p → x.network = p := by
    intro p hp
    simp only [keepTable, Option.some.injEq] at hp
    subst hp
    simpa [block] using hin
  have hlt := (link_facts v l hl).2.2.2.1
  have hks := checks ⟨l.sender, hlt⟩
  have hvc := keep_vc _ (keep_mem hl).1 x hnet
  simp only [keepTable] at hvc
  unfold P at hx
  generalize hk : kind l.sender = ks at hx hvc hks
  by_cases he : ks = .e0
  · subst he
    have hx' : PE0 x := hx
    obtain ⟨hg, hbgp⟩ := hx'
    have hvcm := keep_vc _ ((keep_mem hl).2 hk) x hnet
    simp only [keepTable] at hvcm
    constructor
    · cases hb : x.bgp with
      | none => exact triple_bgp_none hb
      | some a =>
        obtain ⟨h1, h2, h3, h4⟩ := hbgp a hb
        exact triple_mono (hvc ⟨a, hb, hg, h1, h2, h3, h4⟩)
          (postL_imp .e0 .e0 (kind v) (fun _ => Or.inl rfl) (fun _ => rfl) _)
    · intro hnb
      have hb : x.bgp = none := by
        cases hb : x.bgp with
        | none => rfl
        | some a => simp [Route.isBgpRoute, hb, hg] at hnb
      exact ⟨hg, triple_mono (hvcm ⟨hg, hb⟩)
          (postL_imp .e0 .e0m (kind v) (fun _ => Or.inr rfl) (fun _ => rfl) _)⟩
  · have hpre : PreK ks x := by
      cases ks <;> first | exact absurd rfl he | exact hx | exact absurd rfl hks.2.2.2.2.1 |
        exact absurd rfl hks.2.2.2.2.2.1
    have hnot : ¬ (ks = .e0 ∨ ks = .e0m) := by
      rintro (h | h)
      · exact he h
      · exact hks.2.2.2.2.2.1 h
    refine ⟨triple_mono (hvc hpre) (postL_imp ks ks (kind v) (fun h => absurd h he)
      (fun h => absurd h hnot) _), ?_⟩
    intro hnb
    exfalso
    have : ∃ a, x.bgp = some a ∧ x.generated = false := by
      cases ks <;> first | exact absurd rfl he | exact absurd rfl hks.2.2.2.2.1 |
        exact absurd rfl hks.2.2.2.2.2.1 |
        (obtain ⟨a, hb, -, hg, -⟩ := hx; exact ⟨a, hb, hg⟩)
    obtain ⟨a, hb, hg⟩ := this
    simp [Route.isBgpRoute, hb, hg] at hnb

theorem e0_index {v : Fin network.size} (h : kind v = .e0) : v.val = 108 := ((checks v).2.2.2.2.2.2).mp h

/-- Redistribution at a router keeps its interface. -/
theorem origination_fits (v : Fin network.size) (p : BgpProcess) (hp : network.routers[v].bgp = some p)
    (name : Option String) (mech : OriginMechanism)
    (hnm : (name, mech) ∈ bgpOrigination network.routers[v].config p) (pol : RoutingPolicy)
    (hpol : name.bind network.routers[v].config.routingPolicies.find? = some pol)
    (x : Route) (hx : P v x) (hin : InBlock block x) :
    FitsOptP block (P v) (Bgp.redistribute network.routers[v].config p pol mech x) := by
  by_cases hbgp : x.isBgpRoute = true
  · rw [redistribute_bgp hbgp]
    intro y hy; cases hy
  · have hk : kind v = .e0 := by
      refine Classical.byContradiction fun hne => ?_
      apply hbgp
      have hks := checks v
      unfold P at hx
      generalize kind v = k at hx hne hks
      cases k <;> first | exact absurd rfl hne | exact absurd rfl hks.2.2.2.2.1 |
        exact absurd rfl hks.2.2.2.2.2.1 |
        (obtain ⟨a, hb, -, hg, -⟩ := hx; simp [Route.isBgpRoute, hb, hg])
    have hx' : PE0 x := by unfold P at hx; rw [hk] at hx; exact hx
    obtain ⟨hg, _⟩ := hx'
    have hb : x.bgp = none := by
      cases hb : x.bgp with
      | none => rfl
      | some a => simp [Route.isBgpRoute, hb, hg] at hbgp
    obtain ⟨p', hp', -, hinp, -, -, hred⟩ := bgp_facts v
    rw [hp] at hp'; cases hp'
    have hexp := (struct_facts v).2.2.2.2.2.2.2.2.2.1
    simp only [bgpOrigination, hexp, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hred hk] at hpol
      have hv := e0_index hk
      have hc := cfg_eq v
      have hc8 : configAt snapshot v.val = configAt snapshot 108 := by rw [hv]
      rw [hc, hc8] at hpol ⊢
      simp only [Option.bind_some] at hpol
      have hpe : pol = polE0 := by simp [polE0, hpol]
      subst hpe
      have hn : x.network = FatTree.dst := by
        have := hin; simp only [InBlock, block, beq_iff_eq] at this; exact this
      intro y hy _
      obtain ⟨a, hya, hyg, h1, h2, h3, h4, -⟩ := of_triple (orig_fits p x hb hg hn) hy y rfl
      show Pk (kind v) y
      rw [hk]
      refine ⟨hyg, fun a' ha' => ?_⟩
      rw [hya] at ha'; cases ha'
      exact ⟨h1, h2, h3, h4⟩
    · rw [hinp] at hpol; cases hpol

theorem blockRouterP (v : Fin network.size) : BlockRouterP network block P M network.routers[v] := by
  have hs := struct_facts v
  obtain ⟨p, hp, hagg, -, -, -, -⟩ := bgp_facts v
  have hidx := index_eq v
  refine { base := ?_, statics := ?_, generated := ?_, ospfLocal := ?_, isisLocal1 := ?_,
           isisLocal2 := ?_, ospfOwn := ?_, isisOwn := ?_, bgp := ?_ }
  · intro y hy hin
    obtain ⟨hk, hg, hb⟩ := base_facts v y hy hin
    rw [hidx]; show Pk (kind v) y; rw [hk]
    exact ⟨hg, fun a ha => by simp [hb] at ha⟩
  · rw [hs.2.2.2.2.1]; simp
  · rw [hs.2.2.2.2.2.1]; simp
  · rw [hs.2.2.2.2.2.2.1]; simp
  · rw [hs.2.2.2.2.2.2.2.1]; simp
  · rw [hs.2.2.2.2.2.2.2.2.1]; simp
  · have h1 : network.routers[v.val].ospf = none := hs.1
    simp [OspfOwnP, h1]
  · have h1 : network.routers[v.val].isis = none := hs.2.1
    simp [IsisOwnP, h1]
  · refine { announcements := ?_, aggregates := ?_, origination := ?_, external := ?_,
             addPaths := ?_, generated := ?_, send := ?_ }
    · rw [hs.2.2.2.1]; simp
    · intro p' hp'; rw [hp] at hp'; cases hp'; rw [hagg]; simp
    · intro p' hp' name mech hnm pol hpol x hx hin
      rw [hidx] at hx ⊢
      exact origination_fits v p' hp' name mech hnm pol hpol x hx hin
    · intro ip s hmem; rw [hs.2.2.1] at hmem; simp at hmem
    · intro l hl k hk; exact (link_facts v l hl).1
    · intro l hl k hk; rw [(link_facts v l hl).2.2.1]; simp
    · intro l hl k hk x hx hin
      rw [hidx, cfg_eq v]
      have ht := keep_triples hl x hx hin
      have hpz : ∀ o, (∀ z, o = some z → PostZ (kind l.sender) (kind v) l.session.remoteIp z) →
          ∀ z, o = some z → P v z := fun o h z hz => (h z hz).2.1
      exact sendFitsP_of_main (sender_cfg hl hk) (triple_mono ht.1 hpz)
        (fun hb => ⟨(ht.2 hb).1, triple_mono (ht.2 hb).2 hpz⟩)

theorem stepCheck_ok : network.stepCheck = true := by native_decide

theorem keeps_states {Y : Fin network.size → RouterState} (hY : ∀ w : Fin network.size, KeepsBlockP block (P w) (Y w))
    (k : Nat) : KeepsBlockP block (P k) (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlockP_empty

theorem states_eq (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  unfold Network.states; simp [v.isLt]

/-- **Updates keep the invariant.** -/
theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : x = #[]) (hY : ∀ w : Fin network.size, KeepsBlockP block (P w) (Y w)) :
    KeepsBlockP block (P v) (network.system.update v Y x) := by
  obtain ⟨st, hst, hup⟩ := update_ok network stepCheck_ok v Y x (by simp [hx])
  rw [hup]
  have := step_blockP (M := M) hst (blockRouterP v) (keeps_states hY _) (by simp [hx])
    (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _)
  rwa [index_eq] at this

end FatTree.Plain.K12.Sol
