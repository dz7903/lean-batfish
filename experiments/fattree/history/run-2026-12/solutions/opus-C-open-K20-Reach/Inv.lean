import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Redist

/-!
# The invariant: every router keeps the destination in its interface

`KeepsBlockP blk (P i)`, kept by every update (`step_blockP`), with the conditions on the
links from the solver (`linkVcs`), on `edge0_0`'s origination (`redistE00`) and on the WAN
sessions (the import policy's residual rejects the destination).
-/

namespace FatTree.Open.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

set_option maxRecDepth 1000000

theorem network_eq : network = Network.ofSnapshot snapshot := rfl

attribute [local irreducible] network snapshot

/-! ## The structure of the network -/

theorem getR (i : Fin network.size) : network.routers[i.val]! = network.routers[i] :=
  getElem!_pos network.routers i.val i.isLt

theorem idx (i : Fin network.size) : network.routers[i].index = i.val := by
  have := bIndex_all i
  simpa [bIndex, getR] using this

theorem cfg (i : Fin network.size) : network.routers[i].config = configAt snapshot i.val := by
  have h := bCfg_all i
  simp only [bCfg, getR, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hlt, hname⟩, hu⟩ := h
  rw [configAt_eq, getElem!_pos snapshot.configs i.val hlt]
  have hu' : uniqueHost snapshot snapshot.configs[i.val].hostname = true := by
    rw [getElem!_pos snapshot.configs i.val hlt] at hu; exact hu
  rw [getElem!_pos snapshot.configs i.val hlt] at hname
  have key : ∀ (N : Network), N = Network.ofSnapshot snapshot → ∀ j : Fin N.size,
      N.routers[j].config ∈ snapshot.configs := by
    intro N hN j; subst hN; exact config_mem_of_ofSnapshot snapshot j
  exact config_eq_of_hostname snapshot (key network network_eq i) hlt hu' hname

theorem procs (i : Fin network.size) :
    let r := network.routers[i]
    r.ospf = none ∧ r.isis = none ∧ r.conditionalStatics = #[] ∧ r.vrf.generatedRoutes = #[] ∧
    r.ospfLocal = #[] ∧ r.isisLocal1 = #[] ∧ r.isisLocal2 = #[] ∧ r.announcements = #[] ∧
    r.addPathSessions = #[] ∧ r.ospfLinks = #[] ∧ r.isisLinks = #[] := by
  have h := bProcs_all i
  simp only [bProcs, getR, Bool.and_eq_true, Option.isNone_iff_eq_none,
    Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem bgpOf (i : Fin network.size) :
    ∃ p, network.routers[i].bgp = some p ∧ p.aggregates = #[] ∧
      (Bgp.ribSettings p).multipath = false := by
  have h := bBgp_all i
  unfold bBgp at h
  rw [getR] at h
  split at h
  · rename_i p hp
    simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at h
    exact ⟨p, hp, h.1, h.2⟩
  · cases h

theorem baseFacts (i : Fin network.size) : ∀ y ∈ network.routers[i].base, blk y.network = true →
    i.val = e00 ∧ y.bgp = none ∧ y.protocol = .connected ∧ y.generated = false ∧ y.admin = 0 ∧
      y.metric = 0 ∧ y.nonRouting = false := by
  have h := bBase_all i
  simp only [bBase, getR, Array.all_eq_true'] at h
  intro y hy hb
  have := h y hy
  simp only [hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at this
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := this
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem baseOut (i : Fin network.size) (hi : i.val ≠ e00) :
    network.routers[i].base.all (outsideB blk ·.network) = true := by
  have h := bBaseOut_all i
  simp only [bBaseOut, getR, Bool.or_eq_true, beq_iff_eq, hi, false_or] at h
  exact h

attribute [local irreducible] resolveLink in
theorem extOf (i : Fin network.size) : ∀ ip s, (ip, s) ∈ network.routers[i].externalPeers →
    (resolveLink (some dst) network.routers[i].config network.routers[i].config s).impPolicy =
      some (Tree.ret false : Tree Bool) := by
  have h := bExt_all i
  unfold bExt at h
  rw [getR] at h
  intro ip s hs
  have := Array.all_eq_true'.mp h _ hs
  exact of_decide_eq_true this

theorem linkOf (i : Fin network.size) : ∀ l ∈ network.routers[i].bgpLinks,
    l.sender < network.size ∧ l.sender ≠ i.val ∧ l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
    ∃ c ∈ network.routers[i].base, coversB c l.session.remoteIp = true := by
  have h := bLinks_all i
  simp only [bLinks, getR, Array.all_eq_true'] at h
  intro l hl
  have := h l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
    Array.isEmpty_iff, Array.any_eq_true'] at this
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := this
  exact ⟨h1, h2, h3, h4, h5⟩

theorem e00Facts : ∃ p, network.routers[e00]!.bgp = some p ∧ p.routerId = ⟨2886729838⟩ ∧
    p.ebgpAdminCost = 20 ∧ p.redistributionPolicy = some "~BGP_REDISTRIBUTION_POLICY:default~" ∧
    p.independentNetworkPolicy = none ∧ network.routers[e00]!.config.exportBgpFromBgpRib = true ∧
    ((snapshot.configs[e00]!).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").isSome
      = true := by
  have h := e00B_ok
  simp only [e00B, Bool.and_eq_true] at h
  obtain ⟨⟨hx, hb⟩, hf⟩ := h
  split at hb
  · rename_i p hp
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hb
    exact ⟨p, hp, hb.1.1.1, hb.1.1.2, hb.1.2, hb.2, hx, hf⟩
  · cases hb

/-! ## Links -/

/-- The label of the link of router `v` from `l.sender`. -/
def lblOf (v : Nat) (l : BgpLink) : Lbl :=
  ⟨kindOf (hostAt l.sender), kindOf (hostAt v),
    if delivers (kindOf (hostAt l.sender)) (kindOf (hostAt v)) (hostAt v) then .deliver
    else .keep⟩

theorem spec_mem (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    LinkSpec.mk l.sender v.val l.session false (lblOf v l) ∈ table.links ∧
    (kindOf (hostAt l.sender) = .e00 → LinkSpec.mk l.sender v.val l.session true
      ⟨.e00, kindOf (hostAt v), .keepMain⟩ ∈ table.links) := by
  have hv : v.val ∈ List.range network.size := List.mem_range.mpr v.isLt
  have key : ∀ x, x ∈ linksOf v.val → x ∈ table.links := fun x hx => by
    simp only [table, List.mem_flatMap]
    exact ⟨v.val, hv, hx⟩
  have hl' : l ∈ (network.routers[v.val]!).bgpLinks.toList := by
    rw [getR]; exact Array.mem_toList_iff.mpr hl
  constructor
  · apply key
    simp only [linksOf, List.mem_flatMap]
    refine ⟨l, hl', ?_⟩
    split <;> simp [lblOf]
  · intro he
    apply key
    simp only [linksOf, List.mem_flatMap]
    refine ⟨l, hl', ?_⟩
    simp [he]

theorem triple_conv {α : Type} {x : EvalM α} {Q R : α → Prop} {E F : String → Prop}
    (ht : Triple x True Q E) (hQ : ∀ a, Q a → R a) (hE : ∀ e, E e → F e) : Triple x True R F := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => hQ a (Triple.iff.mp ht trivial)
  | error m => exact Triple.iff.mpr fun _ => hE m (Triple.iff.mp ht trivial)

/-- The condition of a link from the solver. -/
theorem vc_link (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (r : Route) (hn : r.network = dst) (hpre : Pin (kindAt l.sender) r) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot v.val) l.session r) True
      (Post (lblOf v l) l.session.remoteIp) (Err (lblOf v l)) := by
  have := linkVcs _ (spec_mem v hl).1 r (fun p hp => by cases hp; exact hn) (by
    show Pre (lblOf v l) r
    unfold Pre
    split
    · rename_i h; exfalso; revert h; unfold lblOf; split <;> simp
    · exact hpre)
  exact this

theorem pin_pk {k : K} {z : Route} (h : Pin k z) : Pk k z := by
  cases k
  · exact Or.inr h
  all_goals exact h

/-- What a link delivers fits the receiver's interface. -/
theorem keep_link (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (r : Route) (hn : r.network = dst) (hpre : Pin (kindAt l.sender) r) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot v.val) l.session r) True
      (fun o => ∀ z, o = some z → Pin (kindAt v.val) z) (fun _ => True) := by
  refine triple_conv (vc_link v hl r hn hpre) ?_ (fun _ _ => trivial)
  intro o ho z hz
  subst hz
  show Pin (kindOf (hostAt v)) z
  unfold Post lblOf at ho
  dsimp only at ho
  split at ho
  · obtain ⟨z', hz', _, hp⟩ := ho
    cases hz'
    exact hp
  · exact ho z rfl

theorem keep_main (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (he : kindAt l.sender = .e00) (r : Route) (hn : r.network = dst) (hb : r.bgp = none)
    (hp : r.protocol = .connected) (hg : r.generated = false) :
    Triple (transferMain (configAt snapshot l.sender) (configAt snapshot v.val) l.session r) True
      (fun o => ∀ z, o = some z → Pin (kindAt v.val) z) (fun _ => True) := by
  have := linkVcs _ ((spec_mem v hl).2 he) r (fun p hp => by cases hp; exact hn)
    (by show r.bgp = none ∧ r.protocol = .connected ∧ r.generated = false; exact ⟨hb, hp, hg⟩)
  refine triple_conv this ?_ (fun _ _ => trivial)
  intro o ho z hz
  exact ho z hz

/-! ## The conditions on each router -/

/-- The menu: peers outside the network may announce anything. -/
def M : Nat → Ip → Route → Prop := fun _ _ _ => True

theorem isBgp_of_pin {k : K} {x : Route} (h : Pin k x) : x.isBgpRoute = true := by
  cases k <;> simp only [Pin, Learned, OwnE00] at h
  · obtain ⟨hg, a, ha, _⟩ := h
    simp [Route.isBgpRoute, ha, hg]
  all_goals
    obtain ⟨_, hg, _, a, ha, _⟩ := h
    simp [Route.isBgpRoute, ha, hg]

theorem kindAt_eq (i : Fin network.size) : kindAt i.val = kindOf (hostAt i.val) := rfl

theorem send_pin (v : Fin network.size) : ∀ l ∈ network.routers[v].bgpLinks, ∀ k,
    network.routers[l.sender]? = some k → ∀ x, P l.sender x → InBlock blk x →
    SendFitsP blk (Pin (kindAt v.val)) k l.session.reverse network.routers[v].config
      l.session x := by
  intro l hl k hk x hx hin
  have hn : x.network = dst := by simpa [InBlock, blk] using hin
  have hlt := (linkOf v l hl).1
  have hk' : k = network.routers[l.sender] := by
    rw [Array.getElem?_eq_getElem hlt] at hk; exact (Option.some.inj hk).symm
  have hcu : k.config = configAt snapshot l.sender := by
    rw [hk']; exact cfg ⟨l.sender, hlt⟩
  rw [cfg v]
  by_cases he : kindAt l.sender = .e00
  · have hx' : Pk .e00 x := by rw [← he]; exact hx
    rcases hx' with ⟨hb, hp, hg⟩ | hown
    · refine sendFitsP_of_main hcu (triple_bgp_none hb) fun _ => ⟨hg, ?_⟩
      exact keep_main v hl he x hn hb hp hg
    · have hpin : Pin (kindAt l.sender) x := by rw [he]; exact hown
      exact sendFitsP_of_bgp hcu (isBgp_of_pin hpin) (keep_link v hl x hn hpin)
  · have hpin : Pin (kindAt l.sender) x := by
      have : P l.sender x = Pin (kindAt l.sender) x := by
        unfold P; cases h : kindAt l.sender <;> first | exact absurd h he | rfl
      rw [← this]; exact hx
    exact sendFitsP_of_bgp hcu (isBgp_of_pin hpin) (keep_link v hl x hn hpin)

theorem ext_ok (v : Fin network.size) (Q : Route → Prop) : ∀ ip s, (ip, s) ∈ network.routers[v].externalPeers →
    ∀ x, M network.routers[v].index ip x → InBlock blk x →
    FitsOptP blk Q (Bgp.importRoute network.routers[v].config s x) := by
  intro ip s hs x _ hin y hy _
  have hn : x.network = dst := by simpa [InBlock, blk] using hin
  have himp := extOf v ip s hs
  have h := import_sound (some dst) network.routers[v].config network.routers[v].config s x
    (fun o => o = none) (fun _ => True) (fun p hp => by cases hp; exact hn) (by
      unfold LinkRes.vcImport
      rw [show (resolveLink (some dst) network.routers[v].config network.routers[v].config s).impPolicy
        = some (.ret false) from himp]
      split
      · rfl
      · split
        · rfl
        · split
          · trivial
          · simp [Tree.vcAcc, Tree.vc])
  rw [hy] at h
  exact absurd h (by simp [Staged.Holds])

theorem origination_pin (v : Fin network.size) : ∀ p, network.routers[v].bgp = some p →
    ∀ name mech, (name, mech) ∈ bgpOrigination network.routers[v].config p →
    ∀ pol, name.bind network.routers[v].config.routingPolicies.find? = some pol →
    ∀ x, P network.routers[v].index x → InBlock blk x →
    FitsOptP blk (Pin (kindAt v.val)) (Bgp.redistribute network.routers[v].config p pol mech x) := by
  intro p hp name mech hnm pol hpol x hx hin
  rw [idx v] at hx
  have hn : x.network = dst := by simpa [InBlock, blk] using hin
  by_cases hbgp : x.isBgpRoute = true
  · intro y hy
    rw [redistribute_bgp hbgp] at hy
    cases hy
  · -- Only `edge0_0` holds a destination route that is not a BGP route: its connected route.
    by_cases hv : v.val = e00
    · have hk : kindAt v.val = .e00 := by rw [hv]; exact kind_e00
      have hx' : Pk .e00 x := by rw [← hk]; exact hx
      rcases hx' with ⟨hb, hpr, hg⟩ | hown
      · obtain ⟨p0, hp0, hrid, hadm, hred, hind, hexp, hfind⟩ := e00Facts
        have hvv : v = ⟨e00, e00_lt⟩ := Fin.ext hv
        subst hvv
        have hrr : network.routers[(⟨e00, e00_lt⟩ : Fin network.size)] = network.routers[e00]! :=
          (getR ⟨e00, e00_lt⟩).symm
        rw [hrr] at hp hnm hpol ⊢
        have hpp : p0 = p := Option.some.inj (hp0.symm.trans hp)
        subst hpp
        simp only [bgpOrigination, hexp, ↓reduceIte, hred, hind, List.mem_cons,
          Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
        rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hc : network.routers[e00]!.config = snapshot.configs[300]! := by
            rw [getR ⟨e00, e00_lt⟩, cfg ⟨e00, e00_lt⟩, configAt_eq]; rfl
          rw [hc] at hpol ⊢
          simp only [Option.bind_some] at hpol
          have hpol' : pol = ((snapshot.configs[300]!).routingPolicies.find?
              "~BGP_REDISTRIBUTION_POLICY:default~").get! := by
            rw [hpol]; rfl
          subst hpol'
          intro y hy _
          have ht : Triple (Bgp.redistribute (snapshot.configs[300]!) p0
              (((snapshot.configs[300]!).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").get!)
                .redistribute x) True (fun o => ∃ z, o = some z ∧ OwnE00 z) (fun _ => True) :=
            triple_conv (redistE00 p0 hrid hadm x hn hb hpr hg) (fun _ h => h) (fun _ h => h.elim)
          obtain ⟨z, hz, hown⟩ := of_triple ht hy
          cases hz
          show Pin (kindAt e00) y
          rw [kind_e00]; exact hown
        · simp at hpol
      · exact absurd (isBgp_of_pin (k := .e00) hown) hbgp
    · have hpin : Pin (kindAt v.val) x := by
        have hk := kind_ne_e00 v hv
        have : P v.val x = Pin (kindAt v.val) x := by
          unfold P; cases h : kindAt v.val <;> first | exact absurd h hk | rfl
        rw [← this]; exact hx
      exact absurd (isBgp_of_pin hpin) hbgp

theorem fitsOptP_mono {Q R : Route → Prop} {e : EvalM (Option Route)} (h : FitsOptP blk Q e)
    (hQR : ∀ z, Q z → R z) : FitsOptP blk R e :=
  fun y hy hin => hQR y (h y hy hin)

theorem pin_P (v : Fin network.size) {z : Route} (h : Pin (kindAt v.val) z) :
    P network.routers[v].index z := by
  rw [idx v]; exact pin_pk h

theorem blockRouter (v : Fin network.size) : BlockRouterP network blk P M network.routers[v] := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _, _, _⟩ := procs v
  obtain ⟨p, hp, hagg, _⟩ := bgpOf v
  simp only [Fin.getElem_fin] at h1 h2 h3 h4 h5 h6 h7 h8 hp
  refine ⟨?_, by simp [h3], by simp [h4], by simp [h5], by simp [h6], by simp [h7],
    by simp [OspfOwnP, h1], by simp [IsisOwnP, h2], ?_⟩
  · intro y hy hin
    obtain ⟨hv, hb, hpr, hg, -⟩ := baseFacts v y hy hin
    rw [idx v, hv]
    show Pk (kindAt e00) y
    rw [kind_e00]
    exact Or.inl ⟨hb, hpr, hg⟩
  · refine ⟨by simp [h8], ?_,
    fun p hp n m hnm pol hpol x hx hin => fitsOptP_mono (origination_pin v p hp n m hnm pol hpol x hx hin)
      fun z hz => pin_P v hz,
    ext_ok v _, ?_, ?_,
    fun l hl k hk x hx hin => SendFitsP.mono (send_pin v l hl k hk x hx hin) fun z hz => pin_P v hz⟩
    · intro p' hp'
      simp only [Fin.getElem_fin] at hp'
      rw [hp] at hp'; cases hp'
      simp [hagg]
    · intro l hl _ _
      exact (linkOf v l hl).2.2.1
    · intro l hl _ _
      simp [(linkOf v l hl).2.2.2.1]

/-! ## The invariant -/

/-- The invariant of a router. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP blk (P v.val) x

theorem states_keeps_gen (N : Network) (Q : Nat → Route → Prop) (Y : Fin N.size → RouterState)
    (hY : ∀ w : Fin N.size, KeepsBlockP blk (Q w.val) (Y w)) (k : Nat) :
    KeepsBlockP blk (Q k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlockP_empty

theorem states_keeps (Y : network.system.States) (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlockP blk (P k) (network.states Y k) := by
  exact states_keeps_gen network P Y hY k

theorem input_ok {v : Fin network.size} {x : Input} (hx : Open network v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]
  rfl

theorem inv_update (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : Open network v x) (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_ok v Y x (input_ok hx)
  rw [hupd]
  have := step_blockP (M := M) hst (blockRouter v)
    (by rw [idx v]; exact states_keeps Y hY v)
    (fun _ _ _ => trivial)
    (fun l _ => states_keeps Y hY l.sender)
    (fun l _ => states_keeps Y hY l.sender)
    (fun l _ => states_keeps Y hY l.sender)
  rw [idx v] at this
  exact this

end FatTree.Open.K20.Sol
