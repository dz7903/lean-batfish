import experiments.fattree.runs.trial.Lemmas

/-!
# One router's update in the fat tree

For a network with the facts `Hyp`, what an update of a router gives: the invariant `Q` is
kept, next hops resolve (`M`), and a router at distance `d` from the origin selects routes of
AS-path length `d` once its neighbors closer to the origin do (`Good`).
-/

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

set_option linter.unusedSimpArgs false

/-- The facts about the network that the proof uses. -/
structure Hyp (N : Network) (e0 : Nat) (own : Route) : Prop where
  links : ∀ i : Fin N.size, ∀ l ∈ N.routers[i].bgpLinks, LinkOK N e0 i l
  routers : ∀ i : Fin N.size, RouterOK N e0 i
  near : ∀ i : Fin N.size, i.val ≠ e0 →
    ∃ l ∈ N.routers[i].bgpLinks, dist N e0 l.sender + 1 = dist N e0 i
  dist_le : ∀ i : Fin N.size, dist N e0 i ≤ 4
  dist_e0 : dist N e0 e0 = 0
  dist_zero : ∀ i : Fin N.size, dist N e0 i = 0 → i.val = e0
  D_as : ∀ i : Fin N.size, D N e0 (asOf N i) = dist N e0 i
  D_zero : ∀ e ∈ asTable N e0, e.2 = 0 → e.1 = asOf N e0
  ipInj : ∀ i : Fin N.size, ∀ l ∈ N.routers[i].bgpLinks, ∀ l' ∈ N.routers[i].bgpLinks,
    l.session.remoteIp = l'.session.remoteIp → l.sender = l'.sender
  origin : OriginOK N e0 own
  stepCheck : N.stepCheck = true

/-- A valid AS path: each AS is a single router's, no farther from the origin than the
length of the rest of the path. -/
def VP (D : Nat → Nat) : List AsSet → Prop
  | [] => True
  | s :: P => ∃ a, s = AsSet.single a ∧ D a ≤ P.length ∧ VP D P

theorem vp_contains {D : Nat → Nat} : ∀ {l : List AsSet}, VP D l → ∀ {s : AsSet} {a : Nat},
    s ∈ l → Bgp.AsSet.contains s a = true → D a < l.length
  | [], _, _, _, hs, _ => by cases hs
  | t :: P, ⟨b, hb, hD, hP⟩, s, a, hs, hc => by
    rcases List.mem_cons.mp hs with rfl | hs
    · subst hb
      have : b = a := by simp [Bgp.AsSet.contains, AsSet.single] at hc; exact hc.symm
      subst this
      simp; omega
    · have := vp_contains hP hs hc
      simp; omega

theorem vp_last {D : Nat → Nat} : ∀ {l : List AsSet}, VP D l → l ≠ [] →
    ∃ a, AsSet.single a ∈ l ∧ D a = 0
  | [], _, h => absurd rfl h
  | t :: P, ⟨b, hb, hD, hP⟩, _ => by
    cases P with
    | nil => exact ⟨b, by simp [hb], by simpa using hD⟩
    | cons u P =>
      obtain ⟨a, ha, hDa⟩ := vp_last hP (by simp)
      exact ⟨a, List.mem_cons_of_mem _ ha, hDa⟩

theorem containsAs_of_mem {p : AsPath} {a : Nat} (h : AsSet.single a ∈ p.toList) :
    Bgp.AsPath.containsAs p a = true := by
  unfold Bgp.AsPath.containsAs
  exact Array.any_eq_true'.mpr ⟨_, Array.mem_toList_iff.mp h, by
    simp [Bgp.AsSet.contains, AsSet.single]⟩

theorem lt_of_containsAs {D : Nat → Nat} {p : AsPath} (hv : VP D p.toList) {a : Nat}
    (h : Bgp.AsPath.containsAs p a = true) : D a < p.size := by
  unfold Bgp.AsPath.containsAs at h
  obtain ⟨s, hs, hc⟩ := Array.any_eq_true'.mp h
  have := vp_contains hv (Array.mem_toList_iff.mpr hs) hc
  simpa using this

section
variable (N : Network) (e0 : Nat) (own : Route)

/-- A learned route for the destination at router `i`. -/
def QR (i : Nat) (r : Route) : Prop :=
  r.bgp.isSome = true ∧ r.generated = false ∧ (r.bgp.getD {}).communities = {} ∧
    VP (D N e0) r.asPath.toList ∧ dist N e0 i ≤ r.asPath.size

/-- A route of the BGP tables. -/
def BQ (i : Nat) (r : Route) : Prop :=
  r.network = FatTree.dst → (i = e0 → r = own) ∧ (i ≠ e0 → QR N e0 i r)

/-- A route of the main RIB. -/
def MQ (i : Nat) (r : Route) : Prop :=
  r.network = FatTree.dst → (i = e0 → r = conn) ∧ (i ≠ e0 → QR N e0 i r)

/-- The invariant. -/
def Q (i : Nat) (x : RouterState) : Prop :=
  (∀ r ∈ x.bgp, BQ N e0 own i r) ∧ (∀ r ∈ x.bgpBest, BQ N e0 own i r) ∧
    (∀ r ∈ x.main, MQ N e0 i r)

/-- Next hops resolve, and the origin's main RIB has its connected route. -/
def M (i : Fin N.size) (x : RouterState) : Prop :=
  (∀ l ∈ N.routers[i].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
    (i.val = e0 → conn ∈ x.main)

/-- The router selects a route for the destination, and all it selects have AS-path length
its distance. -/
def Good (i : Nat) (x : RouterState) : Prop :=
  (∃ r ∈ x.bgpBest, r.network = FatTree.dst) ∧
    ∀ r ∈ x.bgpBest, r.network = FatTree.dst → r.asPath.size = dist N e0 i

/-- A candidate for the destination at a router other than the origin. -/
def CandOK (X : Nat → RouterState) (i : Fin N.size) (c : Route) : Prop :=
  QR N e0 i c ∧ (c.bgp.getD {}).weight = 0 ∧ (c.bgp.getD {}).localPreference = 100 ∧
    c.protocol = .bgp ∧ (c.bgp.getD {}).originMechanism = .learned ∧
    ∃ l ∈ N.routers[i].bgpLinks, (c.bgp.getD {}).receivedFrom = .ip l.session.remoteIp ∧
      ∃ x ∈ (X l.sender).bgpBest, x.network = FatTree.dst ∧ c.asPath.size = x.asPath.size + 1

end

theorem Q_empty (N : Network) (e0 : Nat) (own : Route) (i : Nat) : Q N e0 own i {} := by
  simp [Q]

variable {N : Network} {e0 : Nat} {own : Route}

theorem states_fin (Y : Fin N.size → RouterState) (i : Fin N.size) : N.states Y i.val = Y i := by
  simp [Network.states, i.isLt]

theorem states_lt (Y : Fin N.size → RouterState) {k : Nat} (h : k < N.size) :
    N.states Y k = Y ⟨k, h⟩ := by
  simp [Network.states, h]

theorem D_zero' (H : Hyp N e0 own) {a : Nat} (h : D N e0 a = 0) : a = asOf N e0 := by
  unfold D at h
  cases hf : (asTable N e0).find? (·.1 == a) with
  | none => rw [hf] at h; simp at h
  | some e =>
    rw [hf] at h
    simp only [Option.map_some, Option.getD_some] at h
    have hm := Array.mem_of_find?_eq_some hf
    have hp := Array.find?_some hf
    simp only [beq_iff_eq] at hp
    rw [← hp]
    exact H.D_zero e hm h

/-- What a router learns from a neighbor: the export of one of the neighbor's best paths. -/
theorem import_learned (H : Hyp N e0 own) (i : Fin N.size) (X : Nat → RouterState)
    {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) {k : Router} (hk : N.routers[l.sender]? = some k)
    {xs : Array Route} (hxs : k.exports (X l.sender) l.session.reverse = .ok xs) {e : Route}
    (he : e ∈ xs) {c : Route} (hc : Bgp.importRoute N.routers[i].config l.session e = .ok (some c)) :
    ∃ x ∈ (X l.sender).bgpBest, Learned l.session.reverse l.session x c := by
  have hL := H.links i l hl
  have hkk : N.routers[l.sender]! = k := by
    rw [getElem!_pos N.routers l.sender hL.sender_lt]
    exact (Array.getElem?_eq_some_iff.mp hk).2
  have hR := H.routers ⟨l.sender, hL.sender_lt⟩
  have hk' : N.routers[l.sender]'hL.sender_lt = k := (Array.getElem?_eq_some_iff.mp hk).2
  have hexp : k.config.exportBgpFromBgpRib = true := by rw [← hk']; exact hR.exportFromRib
  obtain ⟨x, hx, hex⟩ := exports_from hxs hexp hL.noAddPath hL.noGen he
  refine ⟨x, hx, learned_of (hkk ▸ hL.acc) (by simpa [Bgp.Session.reverse] using hL.ebgp) hL.ebgp
    hL.noImport hex hc⟩

theorem own_or_qr (H : Hyp N e0 own) {k : Nat} {x : Route}
    (h : (k = e0 → x = own) ∧ (k ≠ e0 → QR N e0 k x)) :
    x.bgp.isSome = true ∧ x.generated = false ∧ (x.bgp.getD {}).communities = {} ∧
      VP (D N e0) x.asPath.toList ∧ dist N e0 k ≤ x.asPath.size := by
  by_cases hk : k = e0
  · have := h.1 hk
    subst this; subst hk
    have O := H.origin
    refine ⟨O.bgpSome, O.generated, O.comms, by simp [O.asPath, VP], by simp [O.asPath, H.dist_e0]⟩
  · exact h.2 hk

/-- **The candidates for the destination**: at the origin, its own route; elsewhere, routes
learned from a neighbor's best paths. -/
theorem cand_dst (H : Hyp N e0 own) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hQ : ∀ k : Fin N.size, Q N e0 own k (Y k)) {p : BgpProcess} (hp : N.routers[i].bgp = some p)
    {oldMain : Rib} {cands : Array Route}
    (hc : N.routers[i].bgpCandidates N.routers p (N.states Y) (Y i) oldMain #[] = .ok cands)
    {c : Route} (hcm : c ∈ cands) (hn : c.network = FatTree.dst) :
    (i.val = e0 → c = own) ∧ (i.val ≠ e0 → CandOK N e0 (N.states Y) i c) := by
  have hR := H.routers i
  rcases bgpCandidates_from' hc hcm with
    ⟨name, mech, hmem, pol, hpol, x, hx, hred⟩ | ⟨a, ha, _⟩ |
    ⟨l, hl, k, hk, xs, hxs, e, he, himp⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
  · have hxn : x.network = FatTree.dst := (redistribute_network hred) ▸ hn
    have hMQ := (hQ i).2.2 x hx hxn
    constructor
    · intro hi
      have hx' := hMQ.1 hi
      subst hx'
      obtain ⟨p', hp', hall, _⟩ := H.origin.redist
      have hr : N.routers[e0]! = N.routers[i] := by
        rw [getElem!_pos N.routers e0 (by rw [← hi]; exact i.isLt)]
        simp [← hi]
      rw [hr] at hp' hall
      rw [hp] at hp'
      cases hp'
      rw [hR.exportFromRib] at hmem
      rcases hall name mech (by simpa using hmem) pol hpol with h1 | h1
      · rw [h1] at hred; simp at hred; exact hred.symm
      · rw [h1] at hred; simp at hred
    · intro hi
      have hq := hMQ.2 hi
      have : x.isBgpRoute = true := by simp [Route.isBgpRoute, hq.1, hq.2.1]
      rw [redistribute_bgpRoute this] at hred
      simp at hred
  · rw [hR.announcements] at ha; simp at ha
  · obtain ⟨x, hx, hL⟩ := import_learned H i (N.states Y) hl hk hxs he himp
    have hLk := H.links i l hl
    have hxn : x.network = FatTree.dst := hL.network ▸ hn
    rw [states_lt Y hLk.sender_lt] at hx
    have hBQ := (hQ ⟨l.sender, hLk.sender_lt⟩).2.1 x hx hxn
    have hx4 : x.bgp.isSome = true ∧ x.generated = false ∧ (x.bgp.getD {}).communities = {} ∧
        VP (D N e0) x.asPath.toList ∧ dist N e0 l.sender ≤ x.asPath.size := own_or_qr H hBQ
    have hDs : D N e0 (asOf N l.sender) = dist N e0 l.sender := H.D_as ⟨l.sender, hLk.sender_lt⟩
    have hdz : dist N e0 l.sender = 0 → l.sender = e0 := H.dist_zero ⟨l.sender, hLk.sender_lt⟩
    have hpath : c.asPath.toList = AsSet.single (asOf N l.sender) :: x.asPath.toList := by
      rw [hL.asPath]
      simp [Bgp.Session.reverse, hLk.remoteAs]
    constructor
    · intro hi
      have hno := hL.notOwn
      rw [hLk.localAs, hi] at hno
      have : Bgp.AsPath.containsAs c.asPath (asOf N e0) = true := by
        apply containsAs_of_mem
        rw [hpath]
        by_cases hs : l.sender = e0
        · rw [hs]; exact List.mem_cons_self
        · have hd : 1 ≤ dist N e0 l.sender := by
            omega
          have hne : x.asPath.toList ≠ [] := by
            intro h0
            have : x.asPath.size = 0 := by simpa using congrArg List.length h0
            have := hx4.2.2.2.2
            omega
          obtain ⟨a, ha, hDa⟩ := vp_last hx4.2.2.2.1 hne
          rw [← D_zero' H hDa]
          exact List.mem_cons_of_mem _ ha
      rw [this] at hno
      cases hno
    · intro hi
      refine ⟨⟨hL.bgpSome, hL.generated.trans hx4.2.1, hL.comms hx4.2.2.1, ?_, ?_⟩,
        hL.weight, hL.localPref, hL.protocol, hL.mech, l, hl, hL.recv, x, ?_, hxn, ?_⟩
      · rw [hpath]
        refine ⟨_, rfl, ?_, hx4.2.2.2.1⟩
        rw [hDs]
        simpa using hx4.2.2.2.2
      · rw [hL.asPath]
        have := hLk.tri
        have := hx4.2.2.2.2
        simp; omega
      · rw [states_lt Y hLk.sender_lt]; exact hx
      · rw [hL.asPath]; simp; omega
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys _ hy
    obtain ⟨p', hp', hagg, _⟩ := hR.bgp
    rw [hp] at hp'; cases hp'
    rw [hagg] at ha; simp at ha

/-- Routing candidates are forwarding. -/
theorem cand_fwd (H : Hyp N e0 own) (i : Fin N.size) (Y : Fin N.size → RouterState)
    {p : BgpProcess} {oldMain : Rib} {cands : Array Route}
    (hc : N.routers[i].bgpCandidates N.routers p (N.states Y) (Y i) oldMain #[] = .ok cands)
    (hp : N.routers[i].bgp = some p)
    {c : Route} (hcm : c ∈ cands) (hnr : c.nonRouting = false) : c.nonForwarding = false := by
  have hR := H.routers i
  rcases bgpCandidates_from' hc hcm with
    ⟨name, mech, hmem, pol, hpol, x, hx, hred⟩ | ⟨a, ha, _⟩ |
    ⟨l, hl, k, hk, xs, hxs, e, he, himp⟩ | ⟨a, ha, _⟩ | ⟨ys, hys, hy⟩
  · rw [redistribute_nonRouting hred] at hnr; cases hnr
  · rw [hR.announcements] at ha; simp at ha
  · obtain ⟨x, hx, hL⟩ := import_learned H i (N.states Y) hl hk hxs he himp
    exact hL.nonForwarding
  · simp at ha
  · obtain ⟨a, ha, _⟩ := aggregateRoutes_network hys _ hy
    obtain ⟨p', hp', hagg, _⟩ := hR.bgp
    rw [hp] at hp'; cases hp'
    rw [hagg] at ha; simp at ha

/-- The origin's own route is a candidate, when its main RIB has the connected route. -/
theorem cand_origin (H : Hyp N e0 own) (i : Fin N.size) (hi : i.val = e0)
    (Y : Fin N.size → RouterState) {p : BgpProcess} (hp : N.routers[i].bgp = some p)
    {oldMain : Rib} {cands : Array Route}
    (hc : N.routers[i].bgpCandidates N.routers p (N.states Y) (Y i) oldMain #[] = .ok cands)
    (hconn : conn ∈ (Y i).main) : ∃ y ∈ cands, y.network = FatTree.dst := by
  have hR := H.routers i
  obtain ⟨p', hp', _, pol, hpol, hred⟩ := H.origin.redist
  have hr : N.routers[e0]! = N.routers[i] := by
    rw [getElem!_pos N.routers e0 (by rw [← hi]; exact i.isLt)]
    simp [← hi]
  rw [hr] at hp' hpol hred
  rw [hp] at hp'; cases hp'
  unfold Router.bgpCandidates at hc
  obtain ⟨originated, horig, hc⟩ := bind_ok hc
  obtain ⟨announced, hannd, hc⟩ := bind_ok hc
  obtain ⟨received, hrecv, hc⟩ := bind_ok hc
  obtain ⟨external, hextl, hc⟩ := bind_ok hc
  obtain ⟨aggs, haggs, hc⟩ := bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc
  subst hc
  have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈ (if N.routers[i].config.exportBgpFromBgpRib = true then
      [(p.redistributionPolicy, OriginMechanism.redistribute), (p.independentNetworkPolicy, OriginMechanism.network)]
      else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := by
    rw [hR.exportFromRib]; simp
  have hown : own ∈ originated := by
    obtain ⟨zs, hzs⟩ := collect_each horig hmem
    refine collect_mem horig hmem hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (x := conn) (Array.mem_toList_iff.mpr hconn)
      (by rw [hred]; rfl) (by simp)
  obtain ⟨y, hy, hyn⟩ := localBest_keeps (p := p) hown
  obtain ⟨y', hy', hk⟩ := evictSameSource_source (rs := localBest p originated ++
    (announced ++ received ++ external).filter (fun x => match x.nextHop with
      | .ip nh => x.protocol == .aggregate || Bgp.resolvable oldMain nh
      | _ => true) ++ aggs) (Array.mem_append_left _ (Array.mem_append_left _ hy))
  refine ⟨y', hy', ?_⟩
  have := congrArg (·.1) hk
  simp only [sourceKey] at this
  rw [this, hyn, H.origin.network]

/-! ## An update -/

theorem upd_shape (H : Hyp N e0 own) (i : Fin N.size) (Y : Fin N.size → RouterState) :
    ∃ p cands, N.routers[i].bgp = some p ∧
      N.routers[i].bgpCandidates N.routers p (N.states Y) (Y i) (Rib.ofRoutes (Y i).main) #[] =
        .ok cands ∧
      ((N.system.update i Y #[]).bgp, (N.system.update i Y #[]).bgpBest) =
        selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp cands ∧
      (N.system.update i Y #[]).main =
        mainRib (N.routers[i].base ++ (N.system.update i Y #[]).bgpBest.filter (!·.nonRouting)) := by
  obtain ⟨st, hst, heq⟩ := update_ok N H.stepCheck i Y #[] (by simp)
  rw [heq]
  have hR := H.routers i
  obtain ⟨p, hp, _, hmp, hmp'⟩ := hR.bgp
  obtain ⟨cands, hc, hsel, hmain⟩ :=
    step_shape hst hR.ospf hR.isis hR.statics hR.gens hp hmp hmp'
  rw [hR.index, states_fin] at hc hsel
  exact ⟨p, cands, hp, hc, hsel, hmain⟩

theorem mem_cands_of_bgp {st : Bgp.RibSettings} {main : Rib} {old cands : Array Route}
    {kept best : Array Route} (h : (kept, best) = selectBgp st main old cands) {x : Route}
    (hx : x ∈ kept ∨ x ∈ best) : x ∈ cands := by
  apply mem_selectBgp
  rw [← h]; exact hx

theorem upd_Q (H : Hyp N e0 own) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hQ : ∀ k : Fin N.size, Q N e0 own k (Y k)) : Q N e0 own i (N.system.update i Y #[]) := by
  obtain ⟨p, cands, hp, hc, hsel, hmain⟩ := upd_shape H i Y
  have hR := H.routers i
  have hB : ∀ r, r ∈ (N.system.update i Y #[]).bgp ∨ r ∈ (N.system.update i Y #[]).bgpBest →
      BQ N e0 own i r := by
    intro r hr hn
    have := cand_dst H i Y hQ hp hc (mem_cands_of_bgp hsel hr) hn
    exact ⟨this.1, fun h => (this.2 h).1⟩
  refine ⟨fun r hr => hB r (Or.inl hr), fun r hr => hB r (Or.inr hr), ?_⟩
  intro r hr hn
  rw [hmain] at hr
  rcases Array.mem_append.mp (mem_mainRib hr) with hb | hb
  · obtain ⟨hie, hrc⟩ := (hR.base r hb).2 hn
    exact ⟨fun _ => hrc, fun h => absurd hie h⟩
  · obtain ⟨hb, hnr⟩ := Array.mem_filter.mp hb
    have := hB r (Or.inr hb) hn
    constructor
    · intro hi
      have := this.1 hi
      subst this
      rw [H.origin.nonRouting] at hnr; cases hnr
    · exact this.2

theorem upd_M (H : Hyp N e0 own) (i : Fin N.size) (Y : Fin N.size → RouterState)
    (hQ : ∀ k : Fin N.size, Q N e0 own k (Y k)) : M N e0 i (N.system.update i Y #[]) := by
  obtain ⟨p, cands, hp, hc, hsel, hmain⟩ := upd_shape H i Y
  have hR := H.routers i
  constructor
  · intro l hl
    obtain ⟨b, hb, hbn, hbr⟩ := (H.links i l hl).conn
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty (rs := N.routers[i].base ++
      (N.system.update i Y #[]).bgpBest.filter (!·.nonRouting)) ⟨b, Array.mem_append_left _ hb, rfl, hbr⟩
    have hf : y.nonForwarding = false := by
      rcases Array.mem_append.mp (mem_mainRib hy) with hy' | hy'
      · exact (hR.base y hy').1
      · obtain ⟨hy', hnr⟩ := Array.mem_filter.mp hy'
        exact cand_fwd H i Y hc hp (mem_cands_of_bgp hsel (Or.inr hy')) (by simpa using hnr)
    rw [hmain]
    exact resolvable_mainRib hy hf (by decide) (hyn.trans hbn)
  · intro hi
    have hr : N.routers[e0]! = N.routers[i] := by
      rw [getElem!_pos N.routers e0 (by rw [← hi]; exact i.isLt)]
      simp [← hi]
    have hcm := H.origin.conn_mem
    rw [hr] at hcm
    rw [hmain]
    refine mem_mainRib_of_only (Array.mem_append_left _ hcm) rfl ?_
    intro y hy hyn hnr
    rcases Array.mem_append.mp hy with hy' | hy'
    · exact ((hR.base y hy').2 hyn).2
    · obtain ⟨hy', _⟩ := Array.mem_filter.mp hy'
      have := (cand_dst H i Y hQ hp hc (mem_cands_of_bgp hsel (Or.inr hy')) hyn).1 hi
      subst this
      rw [H.origin.nonRouting] at hnr; cases hnr

theorem upd_good_e0 (H : Hyp N e0 own) (i : Fin N.size) (hi : i.val = e0)
    (Y : Fin N.size → RouterState) (hQ : ∀ k : Fin N.size, Q N e0 own k (Y k))
    (hM : M N e0 i (Y i)) : Good N e0 i (N.system.update i Y #[]) := by
  obtain ⟨p, cands, hp, hc, hsel, hmain⟩ := upd_shape H i Y
  have hbest : (N.system.update i Y #[]).bgpBest =
      (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).2 := by
    rw [← hsel]
  constructor
  · obtain ⟨y, hy, hyn⟩ := cand_origin H i hi Y hp hc (hM.2 hi)
    obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy
    exact ⟨b, hbest ▸ hb, hbn.trans hyn⟩
  · intro r hr hn
    have := (cand_dst H i Y hQ hp hc (mem_cands_of_bgp hsel (Or.inr hr)) hn).1 hi
    subst this
    rw [H.origin.asPath, hi, H.dist_e0]
    rfl

theorem vp_length {D : Nat → Nat} : ∀ {l : List AsSet}, VP D l →
    (l.filter (!·.confederation)).length = l.length
  | [], _ => rfl
  | _ :: P, ⟨b, hb, _, hP⟩ => by
    subst hb
    simp [List.filter_cons, AsSet.single, vp_length hP]

theorem length_of_vp {D : Nat → Nat} {p : AsPath} (h : VP D p.toList) : p.length = p.size := by
  unfold AsPath.length
  rw [← Array.length_toList, Array.toList_filter, vp_length h, Array.length_toList]

theorem asPath_getD {r : Route} (h : r.bgp.isSome = true) : (r.bgp.getD {}).asPath = r.asPath := by
  cases hb : r.bgp with
  | none => rw [hb] at h; cases h
  | some a => simp [Route.asPath, hb]

theorem candOK_beats {X : Nat → RouterState} {i : Fin N.size} {c s : Route}
    (hc : CandOK N e0 X i c) (hs : CandOK N e0 X i s) (hlt : s.asPath.size < c.asPath.size)
    (st : Bgp.RibSettings) (igp arr : Route → Nat) :
    Bgp.comparePreference st igp arr c s < 0 ∧ Bgp.comparePreference st igp arr s c > 0 := by
  obtain ⟨hcq, hcw, hcl, hcp, hcm, -⟩ := hc
  obtain ⟨hsq, hsw, hsl, hsp, hsm, -⟩ := hs
  have hcl' : (c.bgp.getD {}).asPath.length = c.asPath.size := by
    rw [asPath_getD hcq.1]; exact length_of_vp hcq.2.2.2.1
  have hsl' : (s.bgp.getD {}).asPath.length = s.asPath.size := by
    rw [asPath_getD hsq.1]; exact length_of_vp hsq.2.2.2.1
  apply Bgp.beats_of_prefCmp
  · simp [BgpAttrs.isTrackableLocal, hsm]
  · simp [BgpAttrs.isTrackableLocal, hcm]
  · unfold Bgp.prefCmp
    simp [hcw, hsw, hcl, hsl, hcp, hsp, hcl', hsl', Bgp.cmpHigher, Bgp.cmpLower,
      Bgp.aggregatePreference, hlt, Nat.not_lt_of_gt hlt]
  · unfold Bgp.prefCmp
    simp [hcw, hsw, hcl, hsl, hcp, hsp, hcl', hsl', Bgp.cmpHigher, Bgp.cmpLower,
      Bgp.aggregatePreference, hlt, Nat.not_lt_of_gt hlt]

theorem upd_good (H : Hyp N e0 own) (i : Fin N.size) (hi : i.val ≠ e0)
    (Y : Fin N.size → RouterState) (hQ : ∀ k : Fin N.size, Q N e0 own k (Y k))
    (hM : M N e0 i (Y i))
    (hG : ∀ k : Fin N.size, dist N e0 k + 1 = dist N e0 i → Good N e0 k (Y k)) :
    Good N e0 i (N.system.update i Y #[]) := by
  obtain ⟨p, cands, hp, hc, hsel, hmain⟩ := upd_shape H i Y
  have hbest : (N.system.update i Y #[]).bgpBest =
      (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y i).main) (Y i).bgp cands).2 := by
    rw [← hsel]
  obtain ⟨l, hl, hdl⟩ := H.near i hi
  have hL := H.links i l hl
  let ks : Fin N.size := ⟨l.sender, hL.sender_lt⟩
  obtain ⟨⟨x, hx, hxn⟩, hxall⟩ := hG ks hdl
  have hxlen : x.asPath.size = dist N e0 l.sender := hxall x hx hxn
  have hx4 : x.bgp.isSome = true ∧ x.generated = false ∧ (x.bgp.getD {}).communities = {} ∧
      VP (D N e0) x.asPath.toList ∧ dist N e0 l.sender ≤ x.asPath.size :=
    own_or_qr H ((hQ ks).2.1 x hx hxn)
  obtain ⟨ax, hax⟩ := Option.isSome_iff_exists.mp hx4.1
  have hk : N.routers[l.sender]? = some N.routers[ks] := by
    simp [ks, hL.sender_lt]
  have hkk : N.routers[l.sender]! = N.routers[ks] := by
    rw [getElem!_pos N.routers l.sender hL.sender_lt]; rfl
  have hRk := H.routers ks
  obtain ⟨pk, hpk, -⟩ := hRk.bgp
  have hDs : D N e0 (asOf N l.sender) = dist N e0 l.sender := H.D_as ks
  have hDi : D N e0 (asOf N i) = dist N e0 i := H.D_as i
  have hnot : Bgp.AsPath.containsAs (#[AsSet.single l.session.reverse.localAs] ++ x.asPath)
      l.session.localAs = false := by
    cases h : Bgp.AsPath.containsAs (#[AsSet.single l.session.reverse.localAs] ++ x.asPath)
      l.session.localAs with
    | false => rfl
    | true =>
      exfalso
      have hv : VP (D N e0) (#[AsSet.single l.session.reverse.localAs] ++ x.asPath).toList := by
        simp only [Array.toList_append, List.cons_append, List.nil_append]
        refine ⟨_, rfl, ?_, hx4.2.2.2.1⟩
        simp [Bgp.Session.reverse, hL.remoteAs, hDs, hxlen]
      have h2 := lt_of_containsAs hv h
      rw [hL.localAs, hDi] at h2
      simp at h2
      omega
  obtain ⟨e, z, he, hz⟩ := learned_exists (c := N.routers[ks].config)
    (c' := N.routers[i].config) (hkk ▸ hL.acc)
    (by simpa [Bgp.Session.reverse] using hL.ebgp) hL.noImport hL.mode hax
    (by simpa [hax] using hx4.2.2.1) hnot
  have hLz := learned_of (hkk ▸ hL.acc) (by simpa [Bgp.Session.reverse] using hL.ebgp) hL.ebgp
    hL.noImport he hz
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hxX : x ∈ (N.states Y l.sender).bgpBest := by rw [states_lt Y hL.sender_lt]; exact hx
  have hexs := exports_mem' hxs hpk hL.noAddPath hL.advInactive hxX he
  have hres : resolvedIn (Rib.ofRoutes (Y i).main) z = true := by
    unfold resolvedIn
    rw [hLz.nextHop, hLz.protocol]
    simpa [Bgp.Session.reverse] using hM.1 l hl
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hexs z hz hres
  have hyn : y.network = FatTree.dst := by
    have := congrArg (·.1) hyk
    simp only [sourceKey] at this
    rw [this, hLz.network, hxn]
  have hyok := (cand_dst H i Y hQ hp hc hy hyn).2 hi
  have hylen : y.asPath.size = dist N e0 i := by
    obtain ⟨hyq, -, -, -, -, l', hl', hrecv, x', hx', hx'n, hsz⟩ := hyok
    have hrz : y.bgp.map (·.receivedFrom) = z.bgp.map (·.receivedFrom) := congrArg (·.2.1) hyk
    have h1 : (y.bgp.getD {}).receivedFrom = (z.bgp.getD {}).receivedFrom := by
      obtain ⟨ay, hay⟩ := Option.isSome_iff_exists.mp hyq.1
      obtain ⟨az, haz⟩ := Option.isSome_iff_exists.mp hLz.bgpSome
      rw [hay, haz] at hrz ⊢
      simpa using hrz
    rw [hrecv, hLz.recv] at h1
    have hs := H.ipInj i l' hl' l hl (by simpa using h1)
    have hL' := H.links i l' hl'
    rw [hs, states_lt Y hL.sender_lt] at hx'
    have : x'.asPath.size = dist N e0 l.sender := hxall x' hx' hx'n
    rw [hsz, this]
    omega
  constructor
  · obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (Y i).main) (old := (Y i).bgp) hy
    exact ⟨b, hbest ▸ hb, hbn.trans hyn⟩
  · intro r hr hrn
    rw [hbest] at hr
    refine selectBgp_dominant (S := fun c => c.asPath.size = dist N e0 i) ⟨y, hy, hyn, hylen⟩ ?_
      r hr hrn
    intro c hcm hcn hcS s hsm hsn hsS igp arr
    have hcok := (cand_dst H i Y hQ hp hc hcm hcn).2 hi
    have hsok := (cand_dst H i Y hQ hp hc hsm hsn).2 hi
    have := hcok.1.2.2.2.2
    exact candOK_beats hcok hsok (by omega) _ _ _

end Trial
