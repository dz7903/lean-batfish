import experiments.fattree.runs.trial.Paths

/-!
# Computable checks of the hypotheses `Hyp` and `Hyp2`
-/

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

section
variable (N : Network) (P : Prefix) (e0 : Nat) (C0 R0 : Route) (D dA : Nat → Nat)

set_option maxRecDepth 100000

/-- The checks on one link. -/
def linkCheck (i : Nat) (l : BgpLink) : Bool :=
  decide (l.sender < N.size) &&
  (let k := N.routers[l.sender]!
   let s := l.session.reverse
   s.isEbgp && s.localEnd.af.capabilities.allowRemoteAsOut == .always &&
   !s.localEnd.af.capabilities.sendCommunity && !s.localEnd.af.capabilities.sendExtendedCommunity &&
   (match k.config.routingPolicies.find? s.localEnd.af.exportPolicy with
    | some pol => trivialPolicy k.config pol
    | none => false) &&
   !s.additionalPaths && s.localEnd.peer.generatedRoutes.isEmpty &&
   l.session.localEnd.af.importPolicy.isNone &&
   dA s.localAs == D l.sender && decide (D i ≤ D l.sender + 1) &&
   Bgp.adminCost l.session.localEnd.process .bgp != 0 &&
   s.advertiseInactive &&
   (N.routers[i]!.base.any fun b => !b.nonRouting &&
      b.network == Prefix.make l.session.remoteIp b.network.len) &&
   (N.routers[i]!.bgpLinks.all fun l' =>
      l'.session.remoteIp != l.session.remoteIp || l'.sender == l.sender) &&
   s.localAs != l.session.localAs && dA l.session.localAs == D i &&
   l.sender != i)

def linksB : Bool := (List.range N.size).all fun i => N.routers[i]!.bgpLinks.all (linkCheck N D dA i)

def routerCheck (i : Nat) : Bool :=
  let r := N.routers[i]!
  fwdRouterB r && r.index == i && r.ospf.isNone && r.isis.isNone && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty &&
  (r.base.all fun b => b.network != P || (i == e0 && b == C0)) &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !p.multipathEbgp && !p.multipathIbgp &&
        p.localOriginationTypeTieBreaker == .noPreference
    | none => false) &&
  r.announcements.isEmpty && r.config.exportBgpFromBgpRib

def routersB : Bool := (List.range N.size).all (routerCheck N P e0 C0)

def redistOk (r : Router) (p : BgpProcess) (nm : Option String × OriginMechanism) : Bool :=
  match nm.1.bind r.config.routingPolicies.find? with
  | none => true
  | some pol => match Bgp.redistribute r.config p pol nm.2 C0 with
    | .ok (some y) => y == R0
    | _ => true

def redistSomeB (r : Router) (p : BgpProcess) (nm : Option String × OriginMechanism) : Bool :=
  match nm.1.bind r.config.routingPolicies.find? with
  | none => false
  | some pol => match Bgp.redistribute r.config p pol nm.2 C0 with
    | .ok (some y) => y == R0
    | _ => false

def e0B : Bool :=
  decide (e0 < N.size) &&
  (match N.routers[e0]!.bgp with
    | some p => (origination N.routers[e0]!.config p).all (redistOk C0 R0 N.routers[e0]! p) &&
        (origination N.routers[e0]!.config p).any (redistSomeB C0 R0 N.routers[e0]! p)
    | none => false) && N.routers[e0]!.base.contains C0 &&
  C0.network == P && C0.bgp.isNone && !C0.nonRouting && C0.admin == 0 &&
  !R0.generated && R0.nonRouting && R0.network == P && R0.protocol == .bgp &&
  (R0.bgp.map (·.communities)) == some {} && (R0.bgp.map (·.asPath)) == some #[] &&
  (R0.bgp.map (·.receivedFrom)) == some .self && (R0.bgp.map (decide <| 0 < ·.weight)) == some true &&
  D e0 == 0

end

theorem get!_eq' {N : Network} (i : Fin N.size) : N.routers[i.val]! = N.routers[i] := by
  simp [getElem!_pos]

section
variable {N : Network} {P : Prefix} {e0 : Nat} {C0 R0 : Route} {D dA : Nat → Nat}

theorem routerCheck_at (h : routersB N P e0 C0 = true) (i : Fin N.size) :
    routerCheck N P e0 C0 i.val = true := by
  simp only [routersB, List.all_eq_true, List.mem_range] at h
  exact h i.val i.isLt

theorem linkCheck_at (h : linksB N D dA = true) (i : Fin N.size) {l : BgpLink}
    (hl : l ∈ N.routers[i].bgpLinks) : linkCheck N D dA i.val l = true := by
  simp only [linksB, List.all_eq_true, List.mem_range, Array.all_eq_true'] at h
  rw [← get!_eq'] at hl
  exact h i.val i.isLt l hl

theorem e0B_parts (h : e0B N P e0 C0 R0 D = true) :
    e0 < N.size ∧
    (match N.routers[e0]!.bgp with
    | some p => (origination N.routers[e0]!.config p).all (redistOk C0 R0 N.routers[e0]! p) &&
        (origination N.routers[e0]!.config p).any (redistSomeB C0 R0 N.routers[e0]! p)
    | none => false) = true ∧ C0 ∈ N.routers[e0]!.base ∧
    C0.network = P ∧ C0.bgp = none ∧ C0.nonRouting = false ∧ C0.admin = 0 ∧
    R0.generated = false ∧ R0.nonRouting = true ∧ R0.network = P ∧ R0.protocol = .bgp ∧
    (R0.bgp.map (·.communities)) = some {} ∧ (R0.bgp.map (·.asPath)) = some #[] ∧
    (R0.bgp.map (·.receivedFrom)) = some .self ∧ (R0.bgp.map (decide <| 0 < ·.weight)) = some true ∧
    D e0 = 0 := by
  simp only [e0B, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    Option.isNone_iff_eq_none, Array.contains_iff_mem, and_assoc] at h
  exact h

/-- The parts of `linkCheck`. -/
theorem linkCheck_parts {i : Fin N.size} {l : BgpLink} (h : linkCheck N D dA i.val l = true) :
    ∃ hk : l.sender < N.size,
    PlainSession N.routers[l.sender].config l.session.reverse ∧
    l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
    l.session.localEnd.af.importPolicy = none ∧
    dA l.session.reverse.localAs = D l.sender ∧ D i ≤ D l.sender + 1 ∧
    Bgp.adminCost l.session.localEnd.process .bgp ≠ 0 ∧
    l.session.reverse.advertiseInactive = true ∧
    (∃ b ∈ N.routers[i].base, b.nonRouting = false ∧ ∃ len, ∃ hl : len < 33,
      b.network = Prefix.make l.session.remoteIp ⟨len, hl⟩) ∧
    (∀ l' ∈ N.routers[i].bgpLinks, l'.session.remoteIp = l.session.remoteIp → l'.sender = l.sender) ∧
    l.session.reverse.localAs ≠ l.session.localAs ∧ dA l.session.localAs = D i ∧
    l.sender ≠ i.val := by
  simp only [linkCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hk, h⟩ := h
  refine ⟨hk, ?_⟩
  have hk' : N.routers[l.sender]! = N.routers[(⟨l.sender, hk⟩ : Fin N.size)] := get!_eq' ⟨l.sender, hk⟩
  have hi' : N.routers[i.val]! = N.routers[i] := get!_eq' i
  rw [hk', hi'] at h
  simp only [beq_iff_eq, Bool.not_eq_true', Array.isEmpty_iff, Option.isNone_iff_eq_none,
    bne_iff_ne, ne_eq, Array.any_eq_true', Array.all_eq_true', and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h14, h15, h16, h17, h18⟩ := h
  refine ⟨⟨h1, h2, h3, h4, ?_⟩, h6, h7, h8, h9, h10, h11, h12, ?_, ?_, h16, h17, h18⟩
  · split at h5
    · exact ⟨_, ‹_›, h5⟩
    · cases h5
  · obtain ⟨b, hb, hbn⟩ := h14
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hbn
    exact ⟨b, hb, hbn.1, b.network.len.val, b.network.len.isLt, hbn.2⟩
  · intro l' hl' heq
    have := h15 l' hl'
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    rcases this with h | h
    · exact absurd heq h
    · exact h


theorem hyp_of (hs : N.stepCheck = true) (hr : routersB N P e0 C0 = true)
    (hlk : linksB N D dA = true) (he : e0B N P e0 C0 R0 D = true) :
    Hyp N P e0 C0 R0 D dA ∧ Hyp2 N P e0 C0 R0 D dA := by
  obtain ⟨hlt, hre0, hC0b, hC0net, hC0bgp, hC0nr, hC0adm, hR0gen, hR0nr, hR0net, hR0proto,
    hR0comm, hR0path, hR0rf, hR0w, hD0⟩ := e0B_parts he
  have hrc : ∀ i : Fin N.size, _ := fun i => routerCheck_at hr i
  have parts : ∀ i : Fin N.size,
      fwdRouterB N.routers[i] = true ∧ N.routers[i].index = i.val ∧ N.routers[i].ospf = none ∧
      N.routers[i].isis = none ∧ N.routers[i].conditionalStatics = #[] ∧
      N.routers[i].vrf.generatedRoutes = #[] ∧
      (∀ b ∈ N.routers[i].base, b.network = P → i.val = e0 ∧ b = C0) ∧
      (∃ p, N.routers[i].bgp = some p ∧ p.aggregates = #[] ∧
        p.multipathEbgp = false ∧ p.multipathIbgp = false ∧
        p.localOriginationTypeTieBreaker = .noPreference) ∧
      N.routers[i].announcements = #[] ∧ N.routers[i].config.exportBgpFromBgpRib = true := by
    intro i
    have h := hrc i
    simp only [routerCheck, get!_eq'] at h
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Array.isEmpty_iff,
      Array.all_eq_true', and_assoc] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, h9, h10⟩
    · intro b hb hbP
      have := h7 b hb
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at this
      rcases this with h | h
      · exact absurd hbP h
      · exact h
    · split at h8
      · rename_i p hp
        simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true', beq_iff_eq] at h8
        exact ⟨p, hp, h8.1.1.1, h8.1.1.2, h8.1.2, h8.2⟩
      · cases h8
  have hR0bgp : ∃ a, R0.bgp = some a ∧ a.communities = {} ∧ a.asPath = #[] ∧
      a.receivedFrom = .self ∧ 0 < a.weight := by
    cases h : R0.bgp with
    | none => rw [h] at hR0comm; cases hR0comm
    | some a =>
      rw [h] at hR0comm hR0path hR0rf hR0w
      simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at hR0comm hR0path hR0rf hR0w
      exact ⟨a, rfl, hR0comm, hR0path, hR0rf, hR0w⟩
  have he0r : ∀ i : Fin N.size, i.val = e0 → N.routers[i] = N.routers[e0]! := by
    intro i hi; rw [← hi, get!_eq']
  refine ⟨{
    step := hs
    fwd := fun i => (parts i).1
    index := fun i => (parts i).2.1
    ospf := fun i => (parts i).2.2.1
    isis := fun i => (parts i).2.2.2.1
    stat := fun i => (parts i).2.2.2.2.1
    gen := fun i => (parts i).2.2.2.2.2.1
    base := fun i => (parts i).2.2.2.2.2.2.1
    bgp := fun i => (parts i).2.2.2.2.2.2.2.1
    ann := fun i => (parts i).2.2.2.2.2.2.2.2.1
    exp := fun i => (parts i).2.2.2.2.2.2.2.2.2
    redist := fun i hi p hp nm hnm pol hpol y hy => by
      rw [he0r i hi] at hp hnm hpol hy
      rw [hp] at hre0
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hre0
      have := hre0.1 nm hnm
      simp only [redistOk, hpol, hy, beq_iff_eq] at this
      exact this
    C0net := hC0net
    C0bgp := hC0bgp
    R0gen := hR0gen
    R0nr := hR0nr
    R0bgp := by
      obtain ⟨a, h1, h2, h3, _⟩ := hR0bgp
      exact ⟨a, h1, h2, h3⟩
    D0 := hD0
    link := fun i l hl => by
      obtain ⟨hk, h1, h2, h3, h4, h5, h6, h7, _⟩ := linkCheck_parts (linkCheck_at hlk i hl)
      exact ⟨hk, h1, h2, h3, h4, h5, h6, h7⟩ }, {
    adv := fun i l hl => (linkCheck_parts (linkCheck_at hlk i hl)).2.2.2.2.2.2.2.2.1
    res := fun i l hl => (linkCheck_parts (linkCheck_at hlk i hl)).2.2.2.2.2.2.2.2.2.1
    uniq := fun i l hl => (linkCheck_parts (linkCheck_at hlk i hl)).2.2.2.2.2.2.2.2.2.2.1
    loop := fun i l hl =>
      let h := (linkCheck_parts (linkCheck_at hlk i hl)).2.2.2.2.2.2.2.2.2.2.2
      ⟨h.1, h.2.1⟩
    C0base := fun i hi => by rw [he0r i hi]; exact hC0b
    C0nr := hC0nr
    C0admin := hC0adm
    R0net := hR0net
    R0proto := hR0proto
    R0w := by
      obtain ⟨a, h1, _, _, h4, h5⟩ := hR0bgp
      exact ⟨a, h1, h5, h4⟩
    redistSome := fun i hi => by
      rw [he0r i hi]
      split at hre0
      · rename_i p hp
        refine ⟨p, hp, ?_⟩
        simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hre0
        obtain ⟨nm, hnm, hs⟩ := hre0.2
        refine ⟨nm, hnm, ?_⟩
        unfold redistSomeB at hs
        split at hs
        · cases hs
        · rename_i pol hpol
          refine ⟨pol, hpol, ?_⟩
          split at hs
          · rename_i y hy; simp only [beq_iff_eq] at hs; rw [← hs]; exact hy
          · cases hs
      · cases hre0 }⟩

end

end FatTreeTrial
