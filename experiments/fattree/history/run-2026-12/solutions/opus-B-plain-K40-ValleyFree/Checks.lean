import experiments.fattree.runs.trial.Graph
set_option linter.unusedSimpArgs false

/-!
# The hypotheses, checked by computation
-/

namespace FatTree.PlainProof

open LeanBatfish LeanBatfish.Model

section
variable (N : Network) (o : Fin N.size) (d : Fin N.size → Nat) (asn : Fin N.size → Nat)

def connB (v : Fin N.size) (ip : Ip) : Bool :=
  N.routers[v].base.any fun c => !c.nonRouting && !c.nonForwarding && c.admin == 0 &&
    c.metric == 0 && c.network == Prefix.make ip c.network.len

def shapeB (v w : Fin N.size) : Bool :=
  d v != d w + 1 || match tierOfAs N (asn w) with
    | some t => T (d w) ++ [t] == T (d v)
    | none => false

def linkOkB (v : Fin N.size) (l : BgpLink) : Bool :=
  if h : l.sender < N.size then
    let w : Fin N.size := ⟨l.sender, h⟩
    l.sender != v.val && l.session.isEbgp && l.session.localAs == asn v &&
    l.session.remoteAs == asn w && !l.session.reverse.additionalPaths &&
    l.session.reverse.advertiseInactive && l.session.reverse.localEnd.peer.generatedRoutes.isEmpty &&
    stdExportB N.routers[w].config l.session.reverse.localEnd.af.exportPolicy &&
    l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut == .always &&
    l.session.localEnd.af.importPolicy.isNone && decide (d v ≤ d w + 1) && shapeB N d asn v w &&
    connB N v l.session.remoteIp &&
    N.routers[v].bgpLinks.all fun l' => l'.session.remoteIp != l.session.remoteIp || l'.sender == l.sender
  else false

theorem linkOk_of {v : Fin N.size} {l : BgpLink} (h : linkOkB N d asn v l = true) :
    LinkOk N d asn v l := by
  unfold linkOkB at h
  split at h
  · rename_i hlt
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true',
      Option.isNone_iff_eq_none, Array.isEmpty_iff, decide_eq_true_eq, Array.all_eq_true',
      Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, heb⟩, hla⟩, hra⟩, hap⟩, hadv⟩, hgen⟩, hstd⟩, hmode⟩, himp⟩, hdist⟩,
      hshape⟩, hconn⟩, huniq⟩ := h
    refine ⟨hlt, hne, heb, hla, fun _ => hra, hap, hadv, hgen, fun _ => hstd, hmode, himp,
      fun _ => hdist, fun _ hd => ?_, ?_, ?_⟩
    · unfold shapeB at hshape
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq] at hshape
      rcases hshape with hs | hs
      · exact absurd hd hs
      · split at hs
        · rename_i t ht
          exact ⟨t, ht, by simpa using hs⟩
        · cases hs
    · unfold connB at hconn
      obtain ⟨c, hc, hcc⟩ := Array.any_eq_true'.mp hconn
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcc
      obtain ⟨⟨⟨⟨hnr, hnf⟩, ha⟩, hm⟩, hn⟩ := hcc
      exact ⟨c, hc, hnr, hnf, ha, hm, c.network.len.val, c.network.len.isLt, hn⟩
    · intro l' hl' heq
      rcases huniq l' hl' with h' | h'
      · exact absurd heq h'
      · exact h'
  · cases h

/-- What `edge0_0` originates for the destination. -/
def origOkB (y : Route) : Bool :=
  y.asPath.isEmpty && y.bgp.isSome && y.communities == {} && !y.generated &&
    decide (0 < (y.bgp.getD {}).weight) && (y.bgp.getD {}).receivedFrom == .self

theorem origOk_of {y : Route} (h : origOkB y = true) : OrigOk y := by
  unfold origOkB at h
  simp only [Bool.and_eq_true, Array.isEmpty_iff, beq_iff_eq, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp, hb⟩, hc⟩, hg⟩, hw⟩, hr⟩ := h
  exact ⟨hp, ⟨hb, hc, hg⟩, hw, hr⟩

def origAllB : Bool :=
  N.routers[o].base.all fun c => c.network != dst ||
    match N.routers[o].bgp with
    | some p => (policiesOf N.routers[o].config p).all fun nm =>
      match nm.1.bind N.routers[o].config.routingPolicies.find? with
      | some pol => match Bgp.redistribute N.routers[o].config p pol nm.2 c with
        | .ok (some y) => origOkB y
        | _ => true
      | none => true
    | none => true

def origExB : Bool :=
  N.routers[o].base.any fun c => c.network == dst && !c.nonRouting && c.admin == 0 &&
    c.metric == 0 &&
    match N.routers[o].bgp with
    | some p => match p.redistributionPolicy.bind N.routers[o].config.routingPolicies.find? with
      | some pol => match Bgp.redistribute N.routers[o].config p pol .redistribute c with
        | .ok (some _) => true
        | _ => false
      | none => false
    | none => false

def routerB (v : Fin N.size) : Bool :=
  let r := N.routers[v]
  r.index == v.val &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.config.exportBgpFromBgpRib && r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty &&
  r.ospf.isNone && r.isis.isNone && r.announcements.isEmpty &&
  r.bgpLinks.all (linkOkB N d asn v) &&
  (tier (hostOf N v) != some 0 || d v != 3) &&
  (v == o || r.base.all (·.network != dst))

/-- All the checks; `inv` inverts `asn`. -/
def hypsB (inv : Nat → Nat) : Bool :=
  N.stepCheck && (List.finRange N.size).all (fun v => routerB N o d asn v && inv (asn v) == v.val) &&
    d o == 0 && origAllB N o && origExB N o

theorem hyps_of {inv : Nat → Nat} (h : hypsB N o d asn inv = true) : Hyps N o d asn := by
  unfold hypsB at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hstep, hall⟩, hdo⟩, horigAll⟩, horigEx⟩ := h
  have hr : ∀ v, routerB N o d asn v = true := fun v => (hall v).1
  have hR : ∀ v : Fin N.size, _ := fun v => by
    have := hr v
    unfold routerB at this
    simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Option.isNone_iff_eq_none,
      Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at this
    exact this
  refine ⟨hstep, fun v => (hR v).1.1.1.1.1.1.1.1.1.1, fun v => ?_, fun v => (hR v).1.1.1.1.1.1.1.1.2,
    fun v => (hR v).1.1.1.1.1.1.1.2, fun v => (hR v).1.1.1.1.1.1.2, fun v => (hR v).1.1.1.1.1.2,
    fun v => (hR v).1.1.1.1.2, fun v => (hR v).1.1.1.2,
    fun v l hl => linkOk_of N d asn ((hR v).1.1.2 l hl), fun v w heq => ?_, hdo, fun v hv => ?_,
    fun v hv c hc => ?_, ?_, ?_⟩
  · have := (hR v).1.1.1.1.1.1.1.1.1.2
    split at this
    · rename_i p hp
      simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at this
      exact ⟨p, hp, this.1, this.2⟩
    · cases this
  · have h1 := (hall v).2
    have h2 := (hall w).2
    rw [heq] at h1
    exact Fin.ext (h1.symm.trans h2)
  · rcases (hR v).1.2 with h' | h'
    · exact absurd hv h'
    · exact h'
  · rcases (hR v).2 with h' | h'
    · exact absurd h' hv
    · have := h' c hc
      simpa using this
  · intro c hc hcd p hp name mech pol hnm hpol y hred
    unfold origAllB at horigAll
    simp only [Array.all_eq_true', Bool.or_eq_true, bne_iff_ne, ne_eq] at horigAll
    rcases horigAll c hc with h' | h'
    · exact absurd hcd h'
    · rw [hp] at h'
      simp only [List.all_eq_true] at h'
      have := h' (name, mech) hnm
      simp only [hpol, hred] at this
      exact origOk_of this
  · unfold origExB at horigEx
    obtain ⟨c, hc, hcc⟩ := Array.any_eq_true'.mp horigEx
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcc
    obtain ⟨⟨⟨⟨hcd, hnr⟩, ha⟩, hm⟩, hrest⟩ := hcc
    split at hrest
    · rename_i p hp
      split at hrest
      · rename_i pol hpol
        split at hrest
        · rename_i y hy
          exact ⟨c, hc, hcd, hnr, ha, hm, p, hp, pol, hpol, y, hy⟩
        · cases hrest
      · cases hrest
    · cases hrest

end

end FatTree.PlainProof
