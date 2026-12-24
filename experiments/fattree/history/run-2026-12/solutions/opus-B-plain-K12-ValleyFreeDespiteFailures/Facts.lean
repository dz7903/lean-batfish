import experiments.fattree.runs.trial.Defs

/-!
# The computed facts, unpacked
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

attribute [local irreducible] FatTree.Plain.K12.network FatTree.Plain.K12.snapshot

theorem allOk_true : allOk = true := by native_decide

theorem size_eq : network.size = 180 := by
  have := allOk_true
  simp only [allOk, Bool.and_eq_true, beq_iff_eq] at this
  exact this.1.1

theorem routerOk_true (v : Fin network.size) : routerOk v = true := by
  have := allOk_true
  simp only [allOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at this
  exact this.1.2 v (by have h1 := v.isLt; have h2 := size_eq; omega)

theorem oOk_true : oOk = true := by
  have := allOk_true
  simp only [allOk, Bool.and_eq_true] at this
  exact this.2

theorem getElem!_eq (v : Fin network.size) : network.routers[v.val]! = network.routers[v] := by
  simp [getElem!_pos, v.isLt]

/-- `edge0_0`. -/
def o : Fin network.size := ⟨oi, by rw [size_eq]; decide⟩

structure RouterFacts (v : Fin network.size) (r : Router) : Prop where
  index : r.index = v.val
  ospf : r.ospf = none
  isis : r.isis = none
  statics : r.conditionalStatics = #[]
  gens : r.vrf.generatedRoutes = #[]
  ann : r.announcements = #[]
  ext : r.externalPeers = #[]
  addPath : r.addPathSessions = #[]
  keepsPath : r.config.keepsPath = true
  fromRib : r.config.exportBgpFromBgpRib = true
  aggMain : r.config.generateBgpAggregatesFromMainRib = false
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates = #[] ∧ (p.multipathEbgp || p.multipathIbgp) = false ∧
    (v.val ≠ oi → redistOk r p = true)
  tier : FatTree.tier r.config.hostname = some (locOf v).tier
  base : v.val ≠ oi → ∀ b ∈ r.base, b.network ≠ FatTree.dst
  links : ∀ l ∈ r.bgpLinks, linkOk v l = true

theorem facts (v : Fin network.size) : RouterFacts v network.routers[v] := by
  have h := routerOk_true v
  unfold routerOk at h
  rw [getElem!_eq] at h
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Array.isEmpty_iff,
    Bool.not_eq_true', Array.all_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h15⟩, h16⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, h13, ?_, h16⟩
  · split at h12
    · rename_i p hp
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h12
      exact ⟨p, hp, Array.isEmpty_iff.mp h12.1.1, by simpa using h12.1.2,
        fun hv => h12.2.resolve_left hv⟩
    · cases h12
  · intro hv b hb hbd
    rcases h15 with h | h
    · exact hv h
    · have h' : (network.routers[v].base.any fun x => x.network == FatTree.dst) = true :=
        Array.any_eq_true'.mpr ⟨b, hb, by simp [hbd]⟩
      rw [h'] at h; cases h


theorem stdOk_spec {c : Configuration} {name : String} (h : stdOk c name = true) :
    ∃ pol common cp, c.routingPolicies.find? name = some pol ∧ StdExport pol common ∧
      c.routingPolicies.find? common = some cp ∧ cp.statements = #[.static .returnTrue] := by
  unfold stdOk at h
  split at h
  · cases h
  · rename_i pol hpol
    split at h
    · rename_i common ts fs hst
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      split at h1
      · rename_i a b hts hfs
        simp only [Bool.and_eq_true] at h1
        split at h2
        · cases h2
        · rename_i cp hcp
          split at h2
          · rename_i x hx
            refine ⟨pol, common, cp, hpol, ?_, hcp, ?_⟩
            · unfold StdExport
              have ha : a = .static .exitAccept := by
                cases a <;> simp_all [isStatic]
              have hb : b = .static .exitReject := by
                cases b <;> simp_all [isStatic]
              subst ha hb
              apply Array.toList_inj.mp
              simp only [hst]
              simp only [List.cons.injEq, Statement.ifThen.injEq, and_true, true_and]
              exact ⟨by cases ts; simp_all, by cases fs; simp_all⟩
            · have hx' : x = .static .returnTrue := by cases x <;> simp_all [isStatic]
              subst hx'
              exact Array.toList_inj.mp (by simpa using hx)
          · cases h2
      · cases h1
    · cases h

structure LinkFacts (v : Fin network.size) (l : BgpLink) : Prop where
  sender_lt : l.sender < network.size
  sender_ne : l.sender ≠ v.val
  ebgp : l.session.isEbgp = true
  imp : l.session.localEnd.af.importPolicy = none
  addp : l.session.reverse.additionalPaths = false
  advi : l.session.reverse.advertiseInactive = true
  sc : l.session.reverse.localEnd.af.capabilities.sendCommunity = false
  se : l.session.reverse.localEnd.af.capabilities.sendExtendedCommunity = false
  mode : l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always
  gen : l.session.reverse.localEnd.peer.generatedRoutes = #[]
  std : stdOk (network.routers[l.sender]!).config l.session.reverse.localEnd.af.exportPolicy = true
  asl : asLoc l.session.localAs = some (locOf v)
  asr : asLoc l.session.reverse.localAs = some (locOf l.sender)
  adj : (locOf l.sender).adj (locOf v) = true
  res : resOk v l.session.remoteIp = true
  uniq : ∀ l' ∈ network.routers[v].bgpLinks, l'.session.remoteIp = l.session.remoteIp →
    l'.sender = l.sender

theorem linkFacts {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks) :
    LinkFacts v l := by
  have h := (facts v).links l hl
  unfold linkOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none,
    Bool.not_eq_true', Array.isEmpty_iff, beq_iff_eq, Array.all_eq_true', Bool.or_eq_true] at h
  rw [getElem!_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩ := h
  refine ⟨by rw [size_eq]; exact h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    fun l' hl' he => ?_⟩
  rcases h16 l' hl' with h | h
  · exact absurd he h
  · exact h

/-! ## `edge0_0` -/

structure OFacts : Prop where
  base : ∀ b ∈ network.routers[o].base, b.network = FatTree.dst → b = c0
  mem : c0 ∈ network.routers[o].base
  admin : c0.admin = 0
  metric : c0.metric = 0
  nonRouting : c0.nonRouting = false
  nonempty : origins ≠ []
  allOk : ∀ y ∈ origins, originOk y = true

theorem oFacts : OFacts := by
  have h := oOk_true
  unfold oOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_iff,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hr : network.routers[oi]! = network.routers[o] := getElem!_eq o
  have hmem : ∀ b ∈ network.routers[o].base, b.network = FatTree.dst →
      b ∈ (network.routers[o].base.filter (·.network == FatTree.dst)) := by
    intro b hb hbd
    exact Array.mem_filter.mpr ⟨hb, by simp [hbd]⟩
  rw [hr] at h1
  have hc0 : c0 = (network.routers[o].base.filter (·.network == FatTree.dst))[0]'(by omega) := by
    unfold c0
    rw [hr, getElem!_pos]
  refine ⟨fun b hb hbd => ?_, ?_, h2, h3, h4, by simpa using h5, h6⟩
  · have := hmem b hb hbd
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem this
    rw [hc0]
    congr
    omega
  · have : c0 ∈ (network.routers[o].base.filter (·.network == FatTree.dst)) := by
      rw [hc0]; exact Array.getElem_mem _
    exact (Array.mem_filter.mp this).1

theorem mem_origins {p : BgpProcess} (hp : network.routers[o].bgp = some p)
    {name : Option String} {mech : OriginMechanism}
    (hm : (name, mech) ∈ bgpOrigination network.routers[o].config p) {pol : RoutingPolicy}
    (hpol : name.bind network.routers[o].config.routingPolicies.find? = some pol) {y : Route}
    (hy : Bgp.redistribute network.routers[o].config p pol mech c0 = .ok (some y)) :
    y ∈ origins := by
  have hr : network.routers[oi]! = network.routers[o] := getElem!_eq o
  unfold origins
  rw [hr, hp]
  simp only [List.mem_filterMap]
  refine ⟨(name, mech), hm, ?_⟩
  simp only [Fin.getElem_fin] at hpol hy ⊢
  simp [hpol, hy]

end FatTree.Plain.K12.Sol
