import experiments.fattree.runs.trial.VCs

/-!
# The facts, as a check computed on the network

`netCheck` computes the facts `Facts` asks for; `facts_of_check` is its soundness. The hop
distance of an AS is read from a table `T` of (AS, distance) pairs (`asDOf`).
-/

set_option linter.unusedSimpArgs false

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Reasoning

/-- The hop distance of AS `a`, from a table. -/
def asDOf (T : Array (Nat × Nat)) (a : Nat) : Nat := ((T.find? (·.1 == a)).map (·.2)).getD 1000

theorem asDOf_zero {T : Array (Nat × Nat)} {a : Nat} (h : asDOf T a = 0) :
    ∃ e ∈ T, e.1 = a ∧ e.2 = 0 := by
  unfold asDOf at h
  cases hf : T.find? (·.1 == a) with
  | none => simp [hf] at h
  | some e =>
    simp [hf] at h
    exact ⟨e, Array.mem_of_find?_eq_some hf, by simpa using Array.find?_some hf, h⟩

def sendOkB (k : Router) (s : Bgp.Session) : Bool :=
  s.isEbgp && decide (s.localEnd.af.capabilities.allowRemoteAsOut = .always) &&
  !s.localEnd.af.capabilities.sendCommunity && !s.localEnd.af.capabilities.sendExtendedCommunity &&
  match k.config.routingPolicies.find? s.localEnd.af.exportPolicy with
  | some pol => match exportShape pol with
    | some C => match k.config.routingPolicies.find? C with
      | some pc => trueShape pc
      | none => false
    | none => false
  | none => false

theorem sendOk_of {k : Router} {s : Bgp.Session} (h : sendOkB k s = true) : SendOk k s := by
  unfold sendOkB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  split at h5
  · rename_i pol hpol
    split at h5
    · rename_i C hC
      split at h5
      · rename_i pc hpc
        exact ⟨pol, C, pc, hpol, hC, hpc, h5⟩
      · cases h5
    · cases h5
  · cases h5

section
variable (N : Network) (o : Nat) (D : Nat → Nat) (T : Array (Nat × Nat))

def linkB (v : Nat) (l : BgpLink) : Bool :=
  decide (l.sender < N.size) && decide (l.sender ≠ v) &&
  (match N.routers[l.sender]? with
   | some k => sendOkB k l.session.reverse && k.config.exportBgpFromBgpRib && k.bgp.isSome
   | none => false) &&
  l.session.isEbgp && !l.session.reverse.additionalPaths && l.session.reverse.advertiseInactive &&
  l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
  l.session.localEnd.af.importPolicy.isNone &&
  decide (asDOf T l.session.localAs = D v) && decide (asDOf T l.session.remoteAs = D l.sender) &&
  decide (D v ≤ D l.sender + 1)

theorem linkFacts_of {v : Nat} {l : BgpLink} (h : linkB N D T v l = true) :
    LinkFacts N D (asDOf T) v l := by
  unfold linkB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Array.isEmpty_iff,
    Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  refine ⟨h1, h2, ?_, h4, h5, h6, h7, h8, h9, h10, h11⟩
  intro k hk
  rw [hk] at h3
  simp only [Bool.and_eq_true] at h3
  exact ⟨sendOk_of h3.1.1, h3.1.2, h3.2⟩

/-- What a route originated from the destination's base route must be. -/
def origOkB (z : Route) : Bool :=
  z.bgp.isSome && !z.generated && !z.communities.contains Bgp.noAdvertise &&
  !z.communities.contains Bgp.noExport && z.asPath.size == 0

theorem origOk_of {asD : Nat → Nat} {z : Route} (h : origOkB z = true) :
    PathOk asD 0 z ∧ z.asPath.size = 0 := by
  unfold origOkB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨⟨h1, h2, h3, h4, by omega, fun i hi => by omega⟩, h5⟩

def origB (r : Router) (p : BgpProcess) : Bool :=
  r.base.all fun y => !decide (y.network = dst) || (bgpOrigination r.config p).all fun nm =>
    match nm.1.bind r.config.routingPolicies.find? with
    | some pol => match Bgp.redistribute r.config p pol nm.2 y with
      | .ok (some z) => origOkB z
      | _ => true
    | none => true

def origExB (r : Router) (p : BgpProcess) : Bool :=
  r.base.all fun y => !decide (y.network = dst) || (bgpOrigination r.config p).any fun nm =>
    match nm.1.bind r.config.routingPolicies.find? with
    | some pol => match Bgp.redistribute r.config p pol nm.2 y with
      | .ok (some _) => true
      | _ => false
    | none => false

def routerB (v : Nat) (r : Router) : Bool :=
  decide (r.index = v) && fwdRouterB r &&
  (match r.bgp with
   | some p => !p.multipathEbgp && !p.multipathIbgp && p.aggregates.isEmpty && origB r p &&
     (!decide (v = o) || origExB r p)
   | none => false) &&
  r.announcements.isEmpty && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  r.ospf.isNone && r.isis.isNone &&
  r.base.all (fun y => !decide (y.network = dst) ||
    (decide (v = o) && !y.isBgpRoute && !y.nonRouting)) &&
  (!decide (v = o) || r.base.any (fun y => decide (y.network = dst))) &&
  r.bgpLinks.all (linkB N D T v) &&
  r.bgpLinks.all (fun l => r.base.any (fun y => !y.nonRouting &&
    decide (y.network = Prefix.make l.session.remoteIp y.network.len))) &&
  r.bgpLinks.all (fun l => r.bgpLinks.all (fun l' =>
    !decide (l'.session.remoteIp = l.session.remoteIp) || decide (l'.sender = l.sender))) &&
  (decide (v = o) || decide (1 ≤ D v)) &&
  (!decide (v = o) || (decide (D v = 0) &&
    T.all (fun e => !decide (e.2 = 0) || r.bgpLinks.all (fun l => decide (e.1 = l.session.localAs)))))

theorem routerFacts_of {v : Nat} {r : Router} (h : routerB N o D T v r = true) :
    RouterFacts N o D (asDOf T) v r := by
  unfold routerB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Array.isEmpty_iff,
    Option.isNone_iff_eq_none, Bool.or_eq_true, Array.all_eq_true', Array.any_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩ := h
  obtain ⟨p0, hp0⟩ : ∃ p, r.bgp = some p := by
    cases hb : r.bgp with
    | none => rw [hb] at h3; cases h3
    | some p => exact ⟨p, rfl⟩
  rw [hp0] at h3
  simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff, Bool.or_eq_true,
    decide_eq_true_eq] at h3
  obtain ⟨⟨⟨⟨hme, hmi⟩, hag⟩, horig⟩, horigEx⟩ := h3
  refine ⟨h1, h2, by simp [hp0], ?_, ?_, ?_, h4, h5, h6, h7, h8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; rw [hp0] at hp; cases hp; exact ⟨hme, hmi, hag⟩
  · intro p hp y hy hyd nm hnm pol hpol z hz
    rw [hp0] at hp; cases hp
    unfold origB at horig
    simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.all_eq_true] at horig
    rcases horig y hy with h | h
    · exact absurd hyd h
    · have := h nm hnm
      rw [hpol] at this
      simp only [] at this
      rw [hz] at this
      exact origOk_of this
  · intro hvo p hp y hy hyd
    rw [hp0] at hp; cases hp
    rcases horigEx with h | h
    · simp [hvo] at h
    · unfold origExB at h
      simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_true] at h
      rcases h y hy with h | ⟨nm, hnm, h⟩
      · exact absurd hyd h
      · refine ⟨nm, hnm, ?_⟩
        split at h
        · rename_i pol hpol
          refine ⟨pol, hpol, ?_⟩
          split at h
          · rename_i z hz; exact ⟨z, hz⟩
          · cases h
        · cases h
  · intro y hy hyd
    rcases h9 y hy with h | h
    · exact absurd hyd (by simpa using h)
    · exact ⟨h.1.1, h.1.2, h.2⟩
  · intro hvo
    rcases h10 with h | h
    · exact absurd hvo (by simpa using h)
    · obtain ⟨y, hy, hyd⟩ := h; exact ⟨y, hy, by simpa using hyd⟩
  · intro l hl; exact linkFacts_of N D T (h11 l hl)
  · intro l hl
    obtain ⟨y, hy, hyb⟩ := h12 l hl
    exact ⟨y, hy, by simpa using hyb.1, by simpa using hyb.2⟩
  · intro l hl l' hl' hip
    rcases h13 l hl l' hl' with h | h
    · simp at h; exact absurd hip h
    · simpa using h
  · intro hvo
    rcases h14 with h | h
    · exact absurd h hvo
    · exact h
  · intro hvo
    rcases h15 with h | h
    · simp at h; exact absurd hvo h
    · simp only [Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true', Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at h
      refine ⟨h.1, fun l hl a ha => ?_⟩
      obtain ⟨e, he, rfl, he0⟩ := asDOf_zero ha
      rcases h.2 e he with h' | h'
      · exact absurd he0 h'
      · exact h' l hl

/-- The facts, computed. -/
def netCheck : Bool :=
  N.stepCheck && (List.range N.size).all fun v => match N.routers[v]? with
    | some r => routerB N o D T v r
    | none => true

theorem facts_of_check (h : netCheck N o D T = true) : Facts N o D (asDOf T) := by
  unfold netCheck at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun v r hr => ?_⟩
  have hv : v < N.size := by
    rcases Nat.lt_or_ge v N.size with h' | h'
    · exact h'
    · simp [Array.getElem?_eq_none h'] at hr
  have := h.2 v hv
  rw [hr] at this
  exact routerFacts_of N o D T this

end

end FatTree.Sol
