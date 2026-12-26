import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.StepOkAcl

/-! # Routes for an external prefix in the fabric: facts about one router's update -/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model FatTree

/-! ## Prefix lists of the fabric's blocks -/

theorem and_mask_of_or (x a nm : UInt32) (h : (x ||| ~~~nm) = ((a &&& ~~~(~~~nm)) ||| ~~~nm))
    (ha : (a &&& nm) = a) : (x &&& nm) = a := by
  rw [← ha]
  apply UInt32.toBitVec_inj.mp
  have h := congrArg UInt32.toBitVec h
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not] at *
  ext i hi
  have e := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and, Bool.not_not] at e
  simp only [BitVec.getElem_and]
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  cases hx : x.toBitVec.getLsbD i <;> cases ha1 : a.toBitVec.getLsbD i <;>
    cases hm : nm.toBitVec.getLsbD i <;> simp_all

/-- The range is one of the fabric's blocks, at its length or longer. -/
def inBlockB (r : NetRange) : Bool :=
  fabricBlocks.any fun q => r.wild == IpWildcard.ofPrefix q && decide (q.len.val ≤ r.lens.lo) &&
    (q.addr.bits &&& netmask q.len) == q.addr.bits

theorem not_mem_of_inBlock {r : NetRange} (hr : inBlockB r = true) {p : Prefix} (hp : External p) :
    r.mem p = false := by
  simp only [inBlockB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
  obtain ⟨q, hq, ⟨⟨hw, hlo⟩, hn⟩⟩ := hr
  cases hm : r.mem p with
  | false => rfl
  | true =>
    exfalso
    simp only [NetRange.mem, Bool.and_eq_true, SubRange.contains, decide_eq_true_eq] at hm
    obtain ⟨hc, hl, _⟩ := hm
    rw [hw] at hc
    have hpq := hp q hq
    simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne] at hpq
    rcases hpq with h1 | h1
    · exact h1 (by simp only [Fin.le_def]; omega)
    · apply h1
      simp only [IpWildcard.ofPrefix, IpWildcard.make, IpWildcard.containsIp, beq_iff_eq] at hc
      exact and_mask_of_or _ _ _ hc hn

/-- Prefix-set matches whose value is known on an external prefix. -/
def fabricPfx (c : Configuration) : PrefixSetExpr → Option Bool
  | .named n => match c.routeFilterLists.find? n with
    | some l => if l.permitRanges.all inBlockB then some false else none
    | none => some false
  | _ => none

theorem fabricPfx_sound (c : Configuration) {p : Prefix} (hp : External p) :
    ∀ ps b, fabricPfx c ps = some b → psVal c ps p = b := by
  intro ps b h
  cases ps with
  | explicit _ => simp [fabricPfx] at h
  | named n =>
    simp only [fabricPfx] at h
    simp only [psVal]
    split at h
    · rename_i l hl
      rw [hl]
      split at h
      · rename_i hall
        simp only [Option.some.injEq] at h; subst h
        cases hpm : l.permits p with
        | false => simpa using hpm
        | true =>
          obtain ⟨r, hr, hm⟩ := RouteFilterList.permits_bound hpm
          simp only [List.all_eq_true] at hall
          rw [not_mem_of_inBlock (hall r hr) hp] at hm
          cases hm
      · cases h
    · rename_i hl
      rw [hl]
      simp only [Option.some.injEq] at h; exact h


/-! ## Known memberships -/

def predictOne (a : AState) (c : Community) (v : Bool) : Bool :=
  match a with
  | none => v
  | some (inc, lits) => (inc && v) || lits.contains c

theorem knownOf_predict (known : List (Community × Bool)) (a : AState) (c : Community) :
    knownOf (predict known a) c = (knownOf known c).map (predictOne a c) := by
  induction known with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨c', v⟩ := e
    unfold knownOf predict at *
    simp only [List.map_cons, List.find?_cons]
    by_cases hc : c' = c
    · subst hc; simp [predictOne]; cases a <;> rfl
    · have : (c' == c) = false := by simpa using hc
      simp only [this]
      exact ih

theorem knownOf_mem {known : List (Community × Bool)} {c : Community} {b : Bool}
    (h : knownOf known c = some b) : (c, b) ∈ known := by
  unfold knownOf at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have hc : e.1 = c := by simpa using List.find?_some he
  have := List.mem_of_find?_eq_some he
  rw [← hc]; exact this

theorem knows_predict {known : List (Community × Bool)} {a : AState} {r : Route} {cs' : CommunitySet}
    (hk : Knows known r.communities)
    (hc : ∀ c b, knownOf known c = some b → cs'.contains c = commsOf r r.communities a c) :
    Knows (predict known a) cs' := by
  intro c b hb
  rw [knownOf_predict] at hb
  simp only [Option.map_eq_some_iff] at hb
  obtain ⟨v, hv, rfl⟩ := hb
  rw [hc c v hv]
  have := hk c v hv
  cases a with
  | none => simp [commsOf, predictOne, this]
  | some p => obtain ⟨inc, lits⟩ := p; simp [commsOf, predictOne, this]

theorem knows_congr {k1 k2 : List (Community × Bool)} (h : k1 = k2) {cs : CommunitySet}
    (hk : Knows k1 cs) : Knows k2 cs := h ▸ hk

theorem knownAt_std (τ : Nat) (S : List Nat) :
    ∀ c b, knownOf (knownAt τ S) c = some b → c.isStandard = true := by
  intro c b h
  have := knownOf_mem h
  simp [knownAt, tenantsKnown, downTag, externalTag, Bgp.noExport, Bgp.noAdvertise, tenantTag] at this
  rcases this with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨t, -, rfl, -⟩ <;> rfl

theorem knownWan_std (S : List Nat) :
    ∀ c b, knownOf (knownWan S) c = some b → c.isStandard = true := by
  intro c b h
  have := knownOf_mem h
  simp [knownWan, tenantsKnown, downTag, externalTag, Bgp.noExport, Bgp.noAdvertise, tenantTag] at this
  rcases this with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨t, -, rfl, -⟩ <;> rfl

/-! ## Good routes -/

/-- The AS paths of routes for the prefix: none of the fabric's ASes at a core; only cores'
ASes at an aggregation router. -/
def ASok (τ : Nat) (path : AsPath) : Prop :=
  match τ with
  | 2 => ∀ s ∈ path, ∀ a ∈ s.asns, a < 4200000000
  | 1 => ∀ s ∈ path, ∀ a ∈ s.asns, a < 4200000000 ∨ 4200100000 ≤ a
  | _ => True

/-- A route for the prefix as a router of tier `τ` holds it. -/
structure Good (τ : Nat) (S : List Nat) (y : Route) : Prop where
  bgp : y.bgp.isSome = true
  gen : y.generated = false
  proto : y.protocol = .bgp
  known : Knows (knownAt τ S) y.communities
  asOk : ASok τ y.asPath

/-- The invariant of router `i`: its routes for `p` are good. -/
def Inv (N : Network) (p : Prefix) (S : List Nat) (i : Fin N.size) (x : RouterState) : Prop :=
  ∀ y ∈ x.main ++ x.bgp ++ x.bgpBest, y.network = p → Good (roleOf N.routers[i]) S y


theorem sessionOk_of {c : Configuration} {s : Bgp.Session} (h : sessionOkB c s = true) : SessionOk c s := by
  simp only [sessionOkB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, ?_, h5⟩
  split at h4
  · assumption
  all_goals cases h4

theorem importOk_of {c : Configuration} {s : Bgp.Session} (h : importOkB c s = true) : ImpOk c s := by
  simp only [importOkB, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1, h.2⟩

theorem asOk_cons {τ : Nat} {a : Nat} {path : AsPath} (hτ : τ = 1) (ha : 4200100000 ≤ a)
    (hp : ASok 2 path) : ASok τ (#[AsSet.single a] ++ path) := by
  subst hτ
  intro s hs b hb
  rcases Array.mem_append.mp hs with hs | hs
  · simp [AsSet.single] at hs; subst hs; simp [AsSet.single] at hb; subst hb; exact Or.inr ha
  · exact Or.inl (hp s hs b hb)

theorem link_good {N : Network} {r : Router} {l : BgpLink} {S : List Nat} {k : Router}
    (hsafe : linkSafeB N r l S = true) (hk : N.routers[l.sender]? = some k) {x' x y : Route}
    (hx' : Good (roleOf k) S x') (hex : Bgp.exportRoute k.config l.session.reverse x' = .ok (some x))
    (him : Bgp.importRoute r.config l.session x = .ok (some y)) : Good (roleOf r) S y := by
  unfold linkSafeB at hsafe
  rw [hk] at hsafe
  simp only [Bool.and_eq_true] at hsafe
  obtain ⟨⟨hs1, hs2⟩, hov⟩ := hsafe
  unfold overLink at hov
  cases habs : absExport k.config l.session.reverse (knownAt (roleOf k) S) with
  | none => rw [habs] at hov; cases hov
  | some ba =>
    obtain ⟨b, a⟩ := ba
    obtain ⟨rfl, ef⟩ := export_spec (sessionOk_of hs1) hx'.known habs hex
    rw [habs] at hov
    simp only [] at hov
    have hk1 : Knows (predict (knownAt (roleOf k) S) a) x.communities :=
      knows_predict hx'.known fun c v hv => ef.comms c (knownAt_std _ _ c v hv)
    cases habs2 : absImport r.config l.session (predict (knownAt (roleOf k) S) a) with
    | none => rw [habs2] at hov; cases hov
    | some ba2 =>
      obtain ⟨b2, a2⟩ := ba2
      obtain ⟨rfl, imf⟩ := import_spec (sessionOk_of hs2).imp hk1 (fun _ _ h => by cases h) habs2 him
      rw [habs2] at hov
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hov
      obtain ⟨hkn, hrole⟩ := hov
      refine ⟨imf.bgp, ?_, imf.proto, ?_, ?_⟩
      · rw [imf.gen, ef.gen]; exact hx'.gen
      · exact knows_congr hkn (knows_predict hk1 fun c v _ => imf.comms c)
      · rw [imf.asPath, ef.asPath]
        rcases hrole with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, -⟩
        · have hx2 := hx'.asOk
          rw [h2] at hx2
          exact asOk_cons h1 h3 hx2
        · rw [h1]; trivial


/-! ## The checks on routers -/

def linkChecksB (N : Network) (r : Router) (l : BgpLink) : Bool :=
  match N.routers[l.sender]? with
  | none => false
  | some k => k.config.exportBgpFromBgpRib && !l.session.reverse.additionalPaths &&
      l.session.reverse.localEnd.peer.generatedRoutes.isEmpty && tenantSets.all (linkSafeB N r l)

def wanSafeB (r : Router) (s : Bgp.Session) (S : List Nat) : Bool :=
  importOkB r.config s &&
  match absImport r.config s (knownWan S) (fabricPfx r.config) with
  | some (false, _) => true
  | some (true, a) => predict (knownWan S) a == knownAt 2 S
  | none => false

def routerSafeB (N : Network) (i : Nat) (r : Router) : Bool :=
  r.index == i && r.announcements.isEmpty &&
  (match r.bgp with | some p => p.aggregates.isEmpty | none => false) &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospf.isNone && r.isis.isNone &&
  r.base.all (fun b => fabricBlocks.any (·.containsPrefix b.network)) &&
  r.bgpLinks.all (linkChecksB N r) &&
  (if roleOf r == 2 then r.externalPeers.all (fun e => tenantSets.all (wanSafeB r e.2))
    else r.externalPeers.isEmpty)

def safeCheck (N : Network) : Bool :=
  (List.range N.size).all fun i => match N.routers[i]? with
    | some r => routerSafeB N i r
    | none => false

structure RouterSafe (N : Network) (i : Nat) (r : Router) : Prop where
  index : r.index = i
  ann : r.announcements = #[]
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates = #[]
  stat : r.conditionalStatics = #[]
  gens : r.vrf.generatedRoutes = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  base : ∀ b ∈ r.base, ∃ q ∈ fabricBlocks, q.containsPrefix b.network = true
  links : ∀ l ∈ r.bgpLinks, ∃ k, N.routers[l.sender]? = some k ∧ k.config.exportBgpFromBgpRib = true ∧
    l.session.reverse.additionalPaths = false ∧ l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
    ∀ S ∈ tenantSets, linkSafeB N r l S = true
  ext : roleOf r ≠ 2 → r.externalPeers = #[]
  wan : roleOf r = 2 → ∀ e ∈ r.externalPeers, ∀ S ∈ tenantSets, wanSafeB r e.2 S = true

theorem routerSafe_of {N : Network} {i : Nat} {r : Router} (h : routerSafeB N i r = true) :
    RouterSafe N i r := by
  simp only [routerSafeB, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff, Option.isNone_iff_eq_none,
    Array.all_eq_true', List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hann⟩, hbgp⟩, hstat⟩, hgens⟩, hospf⟩, hisis⟩, hbase⟩, hlinks⟩, hext⟩ := h
  refine ⟨hidx, hann, ?_, hstat, hgens, hospf, hisis, hbase, ?_, ?_, ?_⟩
  · split at hbgp
    · rename_i p hp; exact ⟨p, hp, by simpa using hbgp⟩
    · cases hbgp
  · intro l hl
    have := hlinks l hl
    unfold linkChecksB at this
    cases hk : N.routers[l.sender]? with
    | none => rw [hk] at this; cases this
    | some k =>
      rw [hk] at this
      simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff, List.all_eq_true] at this
      exact ⟨k, rfl, this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · intro hr
    simp only [hr, ite_false, Array.isEmpty_iff] at hext
    exact hext
  · intro hr e he S hS
    simp only [hr, ite_true, Array.all_eq_true', List.all_eq_true] at hext
    exact hext e he S hS

theorem routerSafe_all {N : Network} (h : safeCheck N = true) (i : Fin N.size) :
    RouterSafe N i N.routers[i] := by
  simp only [safeCheck, List.all_eq_true, List.mem_range] at h
  have := h i.val i.isLt
  simp only [Fin.getElem?_fin, Array.getElem?_eq_getElem i.isLt] at this
  exact routerSafe_of this


/-! ## Safety of one update -/

theorem knows_wan {S : List Nat} {r : Route} (h : InOrder S r) : Knows (knownWan S) r.communities := by
  intro c b hb
  have hm := knownOf_mem hb
  simp only [knownWan, tenantsKnown, List.cons_append, List.nil_append, List.mem_cons, List.mem_map,
    List.mem_range, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · have := h.1 (t + 1) (by omega) (by omega)
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem]
    exact this

theorem states_index {N : Network} {Y : N.system.States} {i : Fin N.size}
    (h : N.routers[i].index = i.val) : N.states Y N.routers[i].index = Y i := by
  unfold Network.states
  rw [h]
  exact dif_pos i.isLt

theorem update_inv {N : Network} {p : Prefix} {S : List Nat} {W : List (Fin N.size)}
    (hstep : NF.SO.Model.Network.stepCheck N = true) (hsafe : safeCheck N = true) (hS : S ∈ tenantSets)
    (hp : External p) (i : Fin N.size) (Y : N.system.States) (x : Input)
    (hx : Announced N p S W i x) (hY : ∀ k, Inv N p S k (Y k)) :
    Inv N p S i (N.system.update i Y x) := by
  have hnh : ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
    intro a ha
    obtain ⟨net, path, comms, med, origin, heq⟩ := hx.1 a ha
    rw [heq]; rfl
  obtain ⟨st, hst, hupd⟩ := NF.SO.Model.update_ok N hstep i Y x hnh
  rw [hupd]
  have hrs := routerSafe_all hsafe i
  have hold := states_index (Y := Y) hrs.index
  obtain ⟨pr, hpr, hagg⟩ := hrs.bgp
  obtain ⟨ospfRes, isisRes, stat, gens, hospf, hisis, hbgp, hstat, hgens, _, _, hmain⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hpr hbgp
  have hcand : ∀ y ∈ cands, y.network = p → Good (roleOf N.routers[i]) S y := by
    intro y hy hyp
    rcases bgpCandidates_from hc hy with ⟨pol, mech, x0, hx0, hred⟩ | ⟨a, ha, _⟩ |
        ⟨l, hl, k, hk, xs, hxs, x1, hx1, himp⟩ | ⟨a, ha, e, he, himp⟩ | ⟨ys, hys, hyy⟩
    · have hn := Reasoning.redistribute_network hred
      rw [hold] at hx0
      have hg := hY i x0 (by simp [hx0]) (by rw [← hn, hyp])
      have hb : x0.isBgpRoute = true := by simp [Route.isBgpRoute, hg.bgp, hg.gen]
      rw [redistribute_bgpRoute hb] at hred; cases hred
    · rw [hrs.ann] at ha; simp at ha
    · obtain ⟨k', hk', hexp, hadd, hgen, hlink⟩ := hrs.links l hl
      rw [hk] at hk'
      cases hk'
      have hlt : l.sender < N.size := by
        rcases Nat.lt_or_ge l.sender N.size with h | h
        · exact h
        · simp [Array.getElem?_eq_none h] at hk
      have hxn := (Reasoning.importRoute_network himp).1
      have hXs : N.states Y l.sender = Y ⟨l.sender, hlt⟩ := by
        unfold Network.states; exact dif_pos hlt
      obtain ⟨x', hx'U, hx'b, hx'e⟩ := exports_inBlock (block := (· == p))
        (U := (N.states Y l.sender).bgpBest ++ (N.states Y l.sender).main) hxs
        (fun z hz _ => Array.mem_append_left _ hz) (fun z hz _ => Array.mem_append_right _ hz) hadd
        (by simp [hgen]) hx1 (by simp [← hxn, hyp])
      have hx'p : x'.network = p := by simpa using hx'b
      have hkk : N.routers[(⟨l.sender, hlt⟩ : Fin N.size)] = k := by
        have := Array.getElem?_eq_getElem hlt (xs := N.routers)
        rw [hk] at this
        simp only [Option.some.injEq] at this
        exact this.symm
      have hgk : Good (roleOf k) S x' := by
        have := hY ⟨l.sender, hlt⟩ x'
        rw [hkk, ← hXs] at this
        apply this _ hx'p
        rcases Array.mem_append.mp hx'U with h | h
        · exact Array.mem_append_right _ h
        · exact Array.mem_append_left _ (Array.mem_append_left _ h)
      rcases hx'e with hex | ⟨hnb, _⟩
      · exact link_good (hlink S hS) hk hgk hex himp
      · simp [Route.isBgpRoute, hgk.bgp, hgk.gen] at hnb
    · have hemem : e ∈ N.routers[i].externalPeers := Array.mem_of_find?_eq_some he
      have hrole : roleOf N.routers[i] = 2 := by
        by_cases hne : roleOf N.routers[i] = 2
        · exact hne
        · rw [hrs.ext hne] at hemem
          simp at hemem
      have hw := hrs.wan hrole e hemem S hS
      have hyn := (Reasoning.importRoute_network himp).1
      have hio := hx.2.1 a ha (by rw [← hyn]; exact hyp)
      unfold wanSafeB at hw
      simp only [Bool.and_eq_true] at hw
      obtain ⟨hso, hw⟩ := hw
      cases habs : absImport N.routers[i].config e.2 (knownWan S) (fabricPfx N.routers[i].config) with
      | none => rw [habs] at hw; cases hw
      | some ba =>
        obtain ⟨b, a'⟩ := ba
        obtain ⟨rfl, imf⟩ := import_spec (importOk_of hso) (knows_wan hio)
          (fun ps b h => fabricPfx_sound _ (by rw [← hyn, hyp] at *; exact hp) ps b h) habs himp
        rw [habs] at hw
        simp only [beq_iff_eq] at hw
        obtain ⟨net, path, comms, med, origin, heq⟩ := hx.1 a ha
        refine ⟨imf.bgp, ?_, imf.proto, ?_, ?_⟩
        · rw [imf.gen, heq]; rfl
        · rw [hrole]; exact knows_congr hw (knows_predict (knows_wan hio) fun c v _ => imf.comms c)
        · rw [hrole, imf.asPath]
          exact hio.2.2.2.2.2
    · obtain ⟨ag, hag, _⟩ := Reasoning.aggregateRoutes_network hys y hyy
      rw [hagg] at hag; simp at hag
  have hstat' : stat = #[] := by
    unfold Router.activeStatics at hstat
    rw [hrs.stat] at hstat
    simpa [Router.collect, pure, Except.pure] using hstat.symm
  have hgens' : gens = #[] := by
    unfold Router.generated at hgens
    rw [hrs.gens] at hgens
    simpa [pure, Except.pure] using hgens.symm
  have hospf' : ospfRes.2.2.2.2 = #[] := by
    unfold Router.ospfStep at hospf
    rw [hrs.ospf] at hospf
    simp only [pure, Except.pure, Except.ok.injEq] at hospf
    rw [← hospf]
  have hisis' : isisRes.2.2 = #[] := by
    unfold Router.isisStep at hisis
    rw [hrs.isis] at hisis
    simp only [pure, Except.pure, Except.ok.injEq] at hisis
    rw [← hisis]
  have hsel1 : ∀ y ∈ st.bgp, y ∈ cands := by
    intro y hy
    have : st.bgp = (selectBgp (Bgp.ribSettings pr) (Rib.ofRoutes (N.states Y N.routers[i].index).main)
      (N.states Y N.routers[i].index).bgp cands).1 := by rw [← hsel]
    rw [this] at hy
    exact mem_selectBgp (Or.inl hy)
  have hsel2 : ∀ y ∈ st.bgpBest, y ∈ cands := by
    intro y hy
    have : st.bgpBest = (selectBgp (Bgp.ribSettings pr) (Rib.ofRoutes (N.states Y N.routers[i].index).main)
      (N.states Y N.routers[i].index).bgp cands).2 := by rw [← hsel]
    rw [this] at hy
    exact mem_selectBgp (Or.inr hy)
  intro y hy hyp
  rcases Array.mem_append.mp hy with hy | hy
  · rcases Array.mem_append.mp hy with hy | hy
    · rw [hmain] at hy
      have hy := mem_mainRib hy
      rw [hstat', hgens', hospf', hisis', hpr] at hy
      simp only [Array.append_empty, Array.mem_append, Array.mem_filter] at hy
      rcases hy with hy | ⟨hy, _⟩
      · obtain ⟨q, hq, hqc⟩ := hrs.base y hy
        rw [hyp, hp q hq] at hqc
        cases hqc
      · rcases mem_exposed hy with hy | hy
        · exact hcand y (hsel1 y hy) hyp
        · exact hcand y (hsel2 y hy) hyp
    · exact hcand y (hsel1 y hy) hyp
  · exact hcand y (hsel2 y hy) hyp

end FatTreeProof
