import experiments.fattree.runs.trial.Basic
import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Redist

/-!
# The invariant: every router keeps the destination within its interface

`KeepsBlockP` with the interfaces `PR` of the routers' roles. An update keeps it
(`step_blockP`): the conditions on the links are the solver's (`keepOk`), the redistribution
at `edge0_0` is the solver's (`redist_e00`), the rest is structure (`rf`).
-/

namespace FatTree.Guarded.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

attribute [local irreducible] snapshot network

/-- The interface of router `i`. -/
def Pf (i : Nat) (r : Route) : Prop := PR (roleOf i) r

/-- Nothing comes from outside. -/
def MenuF : Nat → Ip → Route → Prop := fun _ _ _ => False

theorem pr_of_pb {ro : Role} {r : Route} (h : PB ro r) : PR ro r := by
  cases ro <;> simp only [PR] <;> first | exact h | exact Or.inr h

theorem isBgp_of_pb {ro : Role} {r : Route} (h : PB ro r) : r.isBgpRoute = true := by
  cases ro <;> (obtain ⟨a, hb, hg, _⟩ := h; simp [Route.isBgpRoute, hb, hg])

/-- A route of an interface that is not a BGP route is one of `edge0_0`'s. -/
theorem pn_of_pr {ro : Role} {r : Route} (h : PR ro r) (hb : r.isBgpRoute = false) :
    ro = .e00 ∧ PN r := by
  cases ro
  case e00 =>
    rcases h with h | h
    · exact ⟨rfl, h⟩
    · rw [isBgp_of_pb h] at hb; cases hb
  all_goals (simp only [PR] at h; rw [isBgp_of_pb h] at hb; cases hb)

def keepSpec (r : Router) (l : BgpLink) : LinkSpec Lbl :=
  { sender := l.sender, receiver := r.index, session := l.session,
    label := .keep (roleOf l.sender) (roleOf r.index) }

def mainSpec (r : Router) (l : BgpLink) : LinkSpec Lbl :=
  { sender := l.sender, receiver := r.index, session := l.session, main := true,
    label := .keepMain (roleOf l.sender) (roleOf r.index) }

theorem mem_linksOf {keep : Bool} {v : Fin network.size} {l : BgpLink} (hl : l ∈ (R v).bgpLinks)
    {s : LinkSpec Lbl} (hs : s ∈ linkSpecs keep (R v) l) : s ∈ linksOf keep :=
  List.mem_flatMap.mpr ⟨R v, Array.mem_toList_iff.mpr (Array.getElem_mem _),
    List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, hs⟩⟩

/-- The sender of a link of router `v`. -/
theorem sender_lt {v : Fin network.size} {l : BgpLink} (hl : l ∈ (R v).bgpLinks) :
    l.sender < network.size := by
  have := (rf v).links l hl
  simp only [linkFacts, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1

theorem sender_ne {v : Fin network.size} {l : BgpLink} (hl : l ∈ (R v).bgpLinks) :
    l.sender ≠ v.val := by
  have := (rf v).links l hl
  simp only [linkFacts, Bool.and_eq_true, bne_iff_ne] at this
  exact this.1.1.1.2

/-- What a neighbor sends over a link fits the receiver's interface, as a BGP route. -/
theorem send_fits_pb (v : Fin network.size) (l : BgpLink) (hl : l ∈ (R v).bgpLinks) (k : Router)
    (hk : network.routers[l.sender]? = some k) (x : Route) (hx : Pf l.sender x)
    (hin : InBlock blk x) :
    SendFitsP blk (PB (roleOf (R v).index)) k l.session.reverse (R v).config l.session x := by
  have hlt := sender_lt hl
  have hk' : k = R ⟨l.sender, hlt⟩ := by
    rw [Array.getElem?_eq_getElem hlt] at hk; exact (Option.some.inj hk).symm
  have hidx := (rf v).index
  have hcv := (rf v).cfg
  have hcu : k.config = configAt snapshot l.sender := by rw [hk']; exact (rf _).cfg
  have hnet : x.network = FatTree.dst := by simpa [InBlock, blk] using hin
  have hkeep := keepOk _ (mem_linksOf hl (s := keepSpec (R v) l)
    (by simp [linkSpecs, keepSpec]))
  rw [hcv]
  refine sendFitsP_of_main hcu ?_ ?_
  · -- BGP routes, by the solver; routes without BGP attributes are not sent.
    by_cases hb : x.isBgpRoute = true
    · have hpb : PB (roleOf l.sender) x := by
        unfold Pf at hx
        cases h : roleOf l.sender <;> rw [h] at hx
        case e00 =>
          rcases hx with hx | hx
          · simp [Route.isBgpRoute, hx.1] at hb
          · exact hx
        all_goals exact hx
      have ht := hkeep x (fun p hp => by cases hp; exact hnet) hpb
      simp only [keepTable, tableOf, xfer, Lbl.post, Lbl.err, keepSpec, mainSpec, hidx] at ht
      rw [hidx]
      exact ht
    · obtain ⟨_, hpn⟩ := pn_of_pr hx (by simpa using hb)
      exact triple_bgp_none hpn.1
  · intro hb
    obtain ⟨hro, hpn⟩ := pn_of_pr hx hb
    refine ⟨hpn.2.1, ?_⟩
    have hmain := keepOk _ (mem_linksOf hl (s := mainSpec (R v) l)
      (by simp [linkSpecs, mainSpec, hro]))
    have ht := hmain x (fun p hp => by cases hp; exact hnet) hpn
    simp only [keepTable, tableOf, xfer, Lbl.post, Lbl.err, keepSpec, mainSpec, hidx] at ht
    rw [hidx]
    exact ht

/-- What a neighbor sends over a link fits the receiver's interface. -/
theorem send_fits (v : Fin network.size) (l : BgpLink) (hl : l ∈ (R v).bgpLinks) (k : Router)
    (hk : network.routers[l.sender]? = some k) (x : Route) (hx : Pf l.sender x)
    (hin : InBlock blk x) :
    SendFitsP blk (Pf (R v).index) k l.session.reverse (R v).config l.session x :=
  (send_fits_pb v l hl k hk x hx hin).mono fun _ h => pr_of_pb h

/-- `edge0_0` as a router index. -/
def e00F : Fin network.size := ⟨e00, by
  have := e00Facts_ok; simp only [e00Facts, Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1.1.1.1⟩

theorem e00_role : roleOf e00 = .e00 := by
  have := e00Facts_ok; simp only [e00Facts, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1.1.2

theorem e00_facts :
    (∃ b ∈ (R e00F).base, blk b.network = true) ∧
    ((R e00F).config.routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").isSome ∧
    ∀ p, (R e00F).bgp = some p → bgpOrigination (R e00F).config p =
      [(some "~BGP_REDISTRIBUTION_POLICY:default~", .redistribute), (none, .network)] := by
  have h := e00Facts_ok
  simp only [e00Facts, Bool.and_eq_true] at h
  obtain ⟨⟨⟨_, hb⟩, hpol⟩, ho⟩ := h
  have hR : network.routers[e00]! = R e00F := getElem!_eq e00F
  rw [hR] at hb ho hpol
  refine ⟨?_, hpol, fun p hp => ?_⟩
  · obtain ⟨i, hi, h⟩ := Array.any_eq_true.mp hb
    exact ⟨_, Array.getElem_mem hi, h⟩
  rw [hp] at ho
  simpa using ho

theorem eq_e00F {v : Fin network.size} (h : roleOf v.val = .e00) : v = e00F :=
  Fin.ext ((rf v).role.mp h)

/-- Redistribution keeps the interfaces. -/
theorem origination (v : Fin network.size) : ∀ p, (R v).bgp = some p →
    ∀ name mech, (name, mech) ∈ bgpOrigination (R v).config p →
    ∀ pol, name.bind (R v).config.routingPolicies.find? = some pol →
    ∀ x, Pf (R v).index x → InBlock blk x →
    FitsOptP blk (Pf (R v).index) (Bgp.redistribute (R v).config p pol mech x) := by
  intro p hp name mech hnm pol hpol x hx hin
  cases hb : x.isBgpRoute
  · rw [(rf v).index] at hx ⊢
    obtain ⟨hro, hpn⟩ := pn_of_pr hx hb
    have hv := eq_e00F hro
    subst hv
    rw [e00_facts.2.2 p hp] at hnm
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Option.bind_some] at hpol
      rw [(rf e00F).cfg] at hpol ⊢
      have hnet : x.network = FatTree.dst := by simpa [InBlock, blk] using hin
      have ht := redist_e00 p pol hpol x hnet hpn.1 hpn.2.1 hpn.2.2
      refine fitsOptP_of_triple (triple_mono ht fun o h z hz => ?_)
      unfold Pf; rw [show (e00F : Nat) = e00 from rfl, e00_role]; exact Or.inr (h z hz)
    · simp at hpol
  · rw [redistribute_bgpRoute hb]
    intro y hy; cases hy

/-- The conditions of `step_blockP` at every router. -/
theorem blockRouter (v : Fin network.size) : BlockRouterP network blk Pf MenuF (R v) where
  base := by
    intro y hy hin
    have := (rf v).base y hy
    simp only [baseOk, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq,
      Option.isNone_iff_eq_none, Bool.not_eq_true'] at this
    rcases this with h | h
    · simp [InBlock] at hin; rw [hin] at h; cases h
    · rw [(rf v).index]
      unfold Pf
      rw [(rf v).role.mpr h.1.1.1.1.1.1]
      exact Or.inl ⟨h.1.1.1.1.1.2, by simpa using h.1.1.1.1.2, h.1.1.1.2⟩
  statics := (rf v).statics
  generated := (rf v).gens
  ospfLocal := (rf v).ospfLocal
  isisLocal1 := (rf v).isis1
  isisLocal2 := (rf v).isis2
  ospfOwn := by unfold OspfOwnP; rw [(rf v).ospf]; trivial
  isisOwn := by unfold IsisOwnP; rw [(rf v).isis]; trivial
  bgp := {
    announcements := (rf v).anns
    aggregates := by
      intro p hp
      obtain ⟨p', hp', h, _⟩ := (rf v).bgp
      rw [hp] at hp'; cases hp'; exact h
    origination := origination v
    external := by intro ip s hs; rw [(rf v).ext] at hs; simp at hs
    addPaths := by
      intro l hl k _
      have := (rf v).links l hl
      simp only [linkFacts, Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1.1.2
    generated := by
      intro l hl k _
      have := (rf v).links l hl
      simp only [linkFacts, Bool.and_eq_true] at this
      exact this.1.2
    send := fun l hl k hk x hx hin => send_fits v l hl k hk x hx hin }

end FatTree.Guarded.K20.Sol
