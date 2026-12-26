import experiments.fattree.runs.trial.StepOk2

/-!
# What routes for an external prefix become over one link

From the checks of `Checks.lean` and the relational lemmas of `Xfer.lean`: a route for the
prefix `p` with the pattern of its router (`Good`) gives, over each link, nothing or a route
with the pattern of the receiver (`link_safe`); over a live link it gives a route
(`link_live`); and an announcement of the WAN gives a core a route with its pattern
(`wan_safe`, `wan_live`).
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model FatTree

variable {N : Network}

theorem rt (v : Fin N.size) : N.routers[v.val]! = N.routers[v] := by
  simp [v.isLt]

theorem containsAs_prepend (x : Nat) (p : AsPath) (a : Nat) :
    Bgp.AsPath.containsAs (#[AsSet.single x] ++ p) a = (x == a || Bgp.AsPath.containsAs p a) := by
  simp only [Bgp.AsPath.containsAs, Array.any_append]
  congr 1
  by_cases hx : x = a
  · subst hx; simp [Bgp.AsSet.contains, AsSet.single]
  · simp [Bgp.AsSet.contains, AsSet.single, hx, Ne.symm hx]

theorem containsAs_empty (a : Nat) : Bgp.AsPath.containsAs #[] a = false := by
  simp [Bgp.AsPath.containsAs]

theorem containsAs_low {p : AsPath} (h : ∀ s ∈ p, ∀ b ∈ s.asns, b < 4200000000) {a : Nat}
    (ha : 4200000000 ≤ a) : Bgp.AsPath.containsAs p a = false := by
  rw [Bool.eq_false_iff]
  intro hc
  simp only [Bgp.AsPath.containsAs, Bgp.AsSet.contains, Array.any_eq_true] at hc
  obtain ⟨i, hi, hc⟩ := hc
  have := h p[i] (Array.getElem_mem hi) a (Array.contains_iff_mem.mp hc)
  exact absurd ha (Nat.not_le.mpr this)

/-- The AS numbers a route for the prefix cannot have on its path at router `v`: none of the
fabric at a core, no aggregation or edge router at an aggregation router. -/
def asLo (N : Network) (v : Nat) (a : Nat) : Bool :=
  if tierOf N v = 2 then decide (4200000000 ≤ a) else if tierOf N v = 1 then lowAs a else false

/-- A route for the prefix at router `v`: a BGP route with the communities of `v`'s pattern,
and no AS number of `asLo` on its path. -/
structure Good (N : Network) (S : List Nat) (v : Nat) (r : Route) : Prop where
  bgp : r.bgp.isSome = true
  gen : r.generated = false
  comm : CommEq Mc r.communities (CommunitySet.ofArray (pat N S v))
  path : ∀ a, asLo N v a = true → Bgp.AsPath.containsAs r.asPath a = false

theorem importRoute_loop {c : Configuration} {s : Bgp.Session} {e : Route}
    (h : Bgp.AsPath.containsAs e.asPath s.localAs = true) : Bgp.importRoute c s e = .ok none := by
  unfold Bgp.importRoute
  cases hb : e.bgp with
  | none => rfl
  | some a =>
    simp only [Route.asPath, hb, Option.map_some, Option.getD_some] at h
    simp [h, pure, Except.pure]

theorem mem_Mc_noAdvertise : Bgp.noAdvertise ∈ Mc := by simp [Mc]
theorem mem_Mc_noExport : Bgp.noExport ∈ Mc := by simp [Mc]

/-- What `linkOk` says. -/
structure LinkFacts (N : Network) (v : Nat) (l : BgpLink) : Prop where
  lt : l.sender < N.size
  ne : l.sender ≠ v
  ebgp : l.session.isEbgp = true
  asne : l.session.localAs ≠ l.session.remoteAs
  noadd : l.session.reverse.additionalPaths = false
  inact : l.session.reverse.advertiseInactive = true
  mode : l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always
  gens : l.session.reverse.localEnd.peer.generatedRoutes = #[]
  pol : polOk Mc N.routers[l.sender]!.config l.session.reverse.localEnd.af.exportPolicy = true
  imp : impOk Mc N.routers[v]!.config l.session = true
  bgp : N.routers[l.sender]!.bgp.isSome = true
  uoa : Policy.useOutputAttributesFor N.routers[l.sender]!.config = false

theorem linkFacts {v : Nat} {l : BgpLink} (h : linkOk N v l = true) : LinkFacts N v l := by
  simp only [linkOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
    beq_iff_eq, Array.isEmpty_iff, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- The route-filter lists of the routers do not tell the prefix `p` from `p0`. -/
def NetLike (N : Network) (p : Prefix) : Prop :=
  ∀ (w : Nat) name lst, N.routers[w]!.config.routeFilterLists.find? name = some lst →
    lst.permits p = lst.permits p0

theorem good_rep {S : List Nat} {v : Nat} {r : Route} (hr : Good N S v r) :
    ∃ a, r.bgp = some a := Option.isSome_iff_exists.mp hr.bgp

/-- Over a link, the export to the receiver and its import, of a route and of the
representative of its pattern. -/
theorem link_rel {p : Prefix} (hN : NetLike N p) {S : List Nat} {v : Nat} {l : BgpLink}
    (hf : LinkFacts N v l) (huv : Policy.useOutputAttributesFor N.routers[v]!.config = false)
    {r : Route} (hr : Good N S l.sender r) (hrp : r.network = p) {a1 : BgpAttrs}
    (ha1 : r.bgp = some a1) :
    OptRel Mc (Prepended (fun x y => x = a1.asPath ∧ y = #[]) l.session.reverse.localAs)
      (Bgp.exportRoute N.routers[l.sender]!.config l.session.reverse r)
      (Bgp.exportRoute N.routers[l.sender]!.config l.session.reverse (repRoute (pat N S l.sender))) := by
  have h2 : (repRoute (pat N S l.sender)).bgp = some { communities := .ofArray (pat N S l.sender) } := rfl
  have hc : CommEq Mc r.communities (repRoute (pat N S l.sender)).communities := hr.comm
  have hg : r.generated = (repRoute (pat N S l.sender)).generated := hr.gen
  exact exportRoute_rel hf.uoa l.session.reverse hf.ebgp hf.mode mem_Mc_noAdvertise mem_Mc_noExport hf.pol
    ha1 h2 hc hg (fun name lst h => by rw [hrp]; exact hN _ name lst h)

theorem export_network {c : Configuration} {s : Bgp.Session} {r e : Route}
    (h : Bgp.exportRoute c s r = .ok (some e)) : e.network = r.network :=
  (Reasoning.exportRoute_network h).1

theorem import_network {c : Configuration} {s : Bgp.Session} {r e : Route}
    (h : Bgp.importRoute c s r = .ok (some e)) : e.network = r.network :=
  (Reasoning.importRoute_network h).1

theorem repRoute_network (cs : Array Community) : (repRoute cs).network = p0 := rfl

/-- **Safety over a link.** -/
theorem link_safe {p : Prefix} (hN : NetLike N p) {S : List Nat} {v : Nat} {l : BgpLink}
    (hf : LinkFacts N v l) (huv : Policy.useOutputAttributesFor N.routers[v]!.config = false)
    (hsafe : linkSafe N S v l = true)
    {r : Route} (hr : Good N S l.sender r) (hrp : r.network = p) {e z : Route}
    (he : Bgp.exportRoute N.routers[l.sender]!.config l.session.reverse r = .ok (some e))
    (hz : Bgp.importRoute N.routers[v]!.config l.session e = .ok (some z)) : Good N S v z := by
  obtain ⟨a1, ha1⟩ := good_rep hr
  have hx := link_rel hN hf huv hr hrp ha1
  rw [he] at hx
  unfold linkSafe overLink at hsafe
  rcases hrep : Bgp.exportRoute N.routers[l.sender]!.config l.session.reverse
      (repRoute (pat N S l.sender)) with _ | _ | e2
  · rw [hrep] at hx; exact absurd hx (by simp [OptRel])
  · rw [hrep] at hx; exact absurd hx (by simp [OptRel])
  rw [hrep] at hx hsafe
  simp only [OptRel] at hx
  obtain ⟨x0, y0, ⟨rfl, rfl⟩, hpe, hpe2⟩ := hx.ap
  have hloop2 : Bgp.AsPath.containsAs e2.asPath l.session.localAs = false := by
    rw [hpe2, containsAs_prepend, containsAs_empty]
    simp only [Bgp.Session.reverse, Bool.or_false, beq_eq_false_iff_ne, ne_eq]
    exact fun h => hf.asne h.symm
  have hloop : Bgp.AsPath.containsAs e.asPath l.session.localAs = false := by
    cases h : Bgp.AsPath.containsAs e.asPath l.session.localAs
    · rfl
    · rw [importRoute_loop h] at hz; cases hz
  have hi := importRoute_rel (M := Mc) huv l.session hf.imp hx (by rw [hloop, hloop2])
    (fun name lst h => by
      rw [export_network he, hrp, export_network hrep, repRoute_network]
      exact hN _ name lst h)
  rw [hz] at hi
  rcases hz2 : Bgp.importRoute N.routers[v]!.config l.session e2 with _ | _ | z2
  · rw [hz2] at hi; exact absurd hi (by simp [OptRel])
  · rw [hz2] at hi; exact absurd hi (by simp [OptRel])
  rw [hz2] at hi
  simp only [hz2] at hsafe
  simp only [OptRel] at hi
  simp only [patOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq,
    bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq] at hsafe
  obtain ⟨⟨⟨⟨hb2, hg2⟩, hc2⟩, ht2⟩, hta⟩ := hsafe
  refine ⟨by rw [hi.bgp]; exact hb2, by rw [hi.gen]; exact hg2, ?_, ?_⟩
  · intro c hc
    rw [hi.comm c hc]
    exact hc2 c hc
  · intro a ha
    obtain ⟨x1, y1, ⟨hx1, -⟩, hz1, -⟩ := hi.ap
    rw [hz1, hx1, containsAs_prepend]
    have hpath : a1.asPath = r.asPath := by simp [Route.asPath, ha1]
    unfold asLo at ha
    split at ha
    · exact absurd ‹_› ht2
    · split at ha
      · rename_i h1
        rcases hta with h | ⟨hs, hra⟩
        · exact absurd h1 h
        · simp only [lowAs, Bool.and_eq_true, decide_eq_true_eq] at ha
          have hne : (l.session.reverse.localAs == a) = false := by
            simp only [Bgp.Session.reverse, beq_eq_false_iff_ne, ne_eq]
            omega
          rw [hne, hpath, Bool.false_or]
          exact hr.path a (by simp [asLo, hs, ha.1])
      · cases ha

/-- **Liveness over a link.** -/
theorem link_live {p : Prefix} (hN : NetLike N p) {S : List Nat} {v : Nat} {l : BgpLink}
    (hf : LinkFacts N v l) (huv : Policy.useOutputAttributesFor N.routers[v]!.config = false)
    (hlive : linkLive N S v l = true)
    {r : Route} (hr : Good N S l.sender r) (hrp : r.network = p) :
    ∃ e z, Bgp.exportRoute N.routers[l.sender]!.config l.session.reverse r = .ok (some e) ∧
      Bgp.importRoute N.routers[v]!.config l.session e = .ok (some z) ∧
      z.nextHop = .ip l.session.remoteIp := by
  obtain ⟨a1, ha1⟩ := good_rep hr
  have hx := link_rel hN hf huv hr hrp ha1
  unfold linkLive overLink at hlive
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hlive
  obtain ⟨⟨⟨htier, hlow⟩, -⟩, hlive⟩ := hlive
  rcases hrep : Bgp.exportRoute N.routers[l.sender]!.config l.session.reverse
      (repRoute (pat N S l.sender)) with _ | _ | e2
  · rw [hrep] at hlive; cases hlive
  · rw [hrep] at hlive; cases hlive
  rw [hrep] at hx
  simp only [hrep] at hlive
  rcases her : Bgp.exportRoute N.routers[l.sender]!.config l.session.reverse r with _ | _ | e
  · rw [her] at hx; exact absurd hx (by simp [OptRel])
  · rw [her] at hx; exact absurd hx (by simp [OptRel])
  rw [her] at hx
  simp only [OptRel] at hx
  obtain ⟨x0, y0, ⟨rfl, rfl⟩, hpe, hpe2⟩ := hx.ap
  have hne : (l.session.reverse.localAs == l.session.localAs) = false := by
    simp only [Bgp.Session.reverse, beq_eq_false_iff_ne, ne_eq]
    exact fun h => hf.asne h.symm
  have hloop2 : Bgp.AsPath.containsAs e2.asPath l.session.localAs = false := by
    rw [hpe2, containsAs_prepend, containsAs_empty, hne]; rfl
  have hloop : Bgp.AsPath.containsAs e.asPath l.session.localAs = false := by
    rw [hpe, containsAs_prepend, hne, Bool.false_or]
    have hpath : a1.asPath = r.asPath := by simp [Route.asPath, ha1]
    rw [hpath]
    simp only [lowAs, Bool.and_eq_true, decide_eq_true_eq] at hlow
    refine hr.path _ ?_
    rcases htier with ⟨-, hs⟩ | ⟨-, hs⟩ <;> simp [asLo, hs, lowAs, hlow.1, hlow.2]
  have hi := importRoute_rel (M := Mc) huv l.session hf.imp hx (by rw [hloop, hloop2])
    (fun name lst h => by
      rw [export_network her, hrp, export_network hrep, repRoute_network]
      exact hN _ name lst h)
  rcases hz2 : Bgp.importRoute N.routers[v]!.config l.session e2 with _ | _ | z2
  · rw [hz2] at hlive; cases hlive
  · rw [hz2] at hlive; cases hlive
  rw [hz2] at hi
  simp only [hz2, beq_iff_eq] at hlive
  rcases hz : Bgp.importRoute N.routers[v]!.config l.session e with _ | _ | z
  · rw [hz] at hi; exact absurd hi (by simp [OptRel])
  · rw [hz] at hi; exact absurd hi (by simp [OptRel])
  rw [hz] at hi
  simp only [OptRel] at hi
  exact ⟨e, z, rfl, hz, by rw [hi.nh]; exact hlive⟩

theorem mem_Mc {c : Community} (hc : c ∈ Mc) :
    c = downTag ∨ c = externalTag ∨ c = Bgp.noExport ∨ c = Bgp.noAdvertise ∨
      ∃ i < 8, c = tenantTag (i + 1) := by
  simp only [Mc, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨1, by omega, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨2, by omega, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨3, by omega, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨4, by omega, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨5, by omega, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨6, by omega, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨7, by omega, h⟩)))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

/-- An announcement in order agrees with the representative on the observed communities. -/
theorem commEq_wan {S : List Nat} (hS : wanSane S = true) {r : Route} (hr : InOrder S r) :
    CommEq Mc r.communities (CommunitySet.ofArray (tenantComms S)) := by
  obtain ⟨hT, hd, he, hne, hna, -⟩ := hr
  simp only [wanSane, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range,
    beq_iff_eq] at hS
  obtain ⟨⟨⟨⟨hd2, he2⟩, hne2⟩, hna2⟩, hT2⟩ := hS
  intro c hc
  rcases mem_Mc hc with rfl | rfl | rfl | rfl | ⟨i, hi, rfl⟩
  · exact hd.trans hd2.symm
  · exact he.trans he2.symm
  · exact hne.trans hne2.symm
  · exact hna.trans hna2.symm
  · rw [hT2 i hi]
    have := hT (i + 1) (by omega) (by omega)
    simp only [communitiesOf] at this
    cases h : r.communities.contains (tenantTag (i + 1)) <;>
      simp_all [Route.communities]

theorem wan_rel {p : Prefix} (hN : NetLike N p) {S : List Nat} {v : Nat} {s : Bgp.Session}
    (himp : impOk Mc N.routers[v]!.config s = true)
    (huv : Policy.useOutputAttributesFor N.routers[v]!.config = false)
    (hlocal : 4200000000 ≤ s.localAs) (hS : wanSane S = true)
    {ip : Ip} {net : Prefix} {path : AsPath} {comms : CommunitySet} {med : Nat} {origin : OriginType}
    (hnet : net = p) (hin : InOrder S (announcement ip net path comms med origin)) :
    OptRel Mc (fun x y => x = path ∧ y = #[])
      (Bgp.importRoute N.routers[v]!.config s (announcement ip net path comms med origin))
      (Bgp.importRoute N.routers[v]!.config s (wanRep S ip)) := by
  have hc := commEq_wan hS hin
  refine importRoute_rel huv s himp ⟨rfl, hc, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩ ?_ ?_
  · have hl : Bgp.AsPath.containsAs path s.localAs = false :=
      containsAs_low (fun x hx b hb => hin.2.2.2.2.2 x hx b hb) hlocal
    exact hl.trans (containsAs_empty _).symm
  · intro name lst h
    show lst.permits net = lst.permits p0
    rw [hnet]
    exact hN v name lst h

theorem wanOk_mem {S : List Nat} {v : Nat} (h : wanOk N S v = true) {ip : Ip} {s : Bgp.Session}
    (hm : (ip, s) ∈ N.routers[v]!.externalPeers) :
    ∃ z2, Bgp.importRoute N.routers[v]!.config s (wanRep S ip) = .ok (some z2) ∧
      patOk N S v z2 = true ∧ z2.nextHop = .ip ip := by
  unfold wanOk at h
  have := Array.all_eq_true'.mp h _ hm
  simp only at this
  revert this
  rcases Bgp.importRoute N.routers[v]!.config s (wanRep S ip) with _ | _ | z2
  · intro h; cases h
  · intro h; cases h
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨z2, rfl, h.1, h.2⟩

/-- **Safety at the WAN.** -/
theorem wan_safe {p : Prefix} (hN : NetLike N p) {S : List Nat} {v : Nat} {s : Bgp.Session} {ip : Ip}
    (hm : (ip, s) ∈ N.routers[v]!.externalPeers) (hcore : tierOf N v = 2)
    (himp : impOk Mc N.routers[v]!.config s = true)
    (huv : Policy.useOutputAttributesFor N.routers[v]!.config = false)
    (hlocal : 4200000000 ≤ s.localAs) (hS : wanSane S = true) (hw : wanOk N S v = true)
    {net : Prefix} {path : AsPath} {comms : CommunitySet} {med : Nat} {origin : OriginType}
    (hnet : net = p) (hin : InOrder S (announcement ip net path comms med origin)) {z : Route}
    (hz : Bgp.importRoute N.routers[v]!.config s (announcement ip net path comms med origin) =
      .ok (some z)) : Good N S v z := by
  have hx := wan_rel hN himp huv hlocal hS hnet hin
  obtain ⟨z2, hz2, hp2, -⟩ := wanOk_mem hw hm
  rw [hz, hz2] at hx
  simp only [OptRel] at hx
  simp only [patOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq] at hp2
  obtain ⟨⟨hb2, hg2⟩, hc2⟩ := hp2
  refine ⟨by rw [hx.bgp]; exact hb2, by rw [hx.gen]; exact hg2, fun c hc => ?_, fun a ha => ?_⟩
  · rw [hx.comm c hc]; exact hc2 c hc
  · obtain ⟨hzp, -⟩ := hx.ap
    rw [hzp]
    simp only [asLo, hcore, if_true, decide_eq_true_eq] at ha
    exact containsAs_low (fun x hx b hb => hin.2.2.2.2.2 x hx b hb) ha

/-- **Liveness at the WAN.** -/
theorem wan_live {p : Prefix} (hN : NetLike N p) {S : List Nat} {v : Nat} {s : Bgp.Session} {ip : Ip}
    (hm : (ip, s) ∈ N.routers[v]!.externalPeers)
    (himp : impOk Mc N.routers[v]!.config s = true)
    (huv : Policy.useOutputAttributesFor N.routers[v]!.config = false)
    (hlocal : 4200000000 ≤ s.localAs) (hS : wanSane S = true) (hw : wanOk N S v = true)
    {net : Prefix} {path : AsPath} {comms : CommunitySet} {med : Nat} {origin : OriginType}
    (hnet : net = p) (hin : InOrder S (announcement ip net path comms med origin)) :
    ∃ z, Bgp.importRoute N.routers[v]!.config s (announcement ip net path comms med origin) =
      .ok (some z) ∧ z.nextHop = .ip ip := by
  have hx := wan_rel hN himp huv hlocal hS hnet hin
  obtain ⟨z2, hz2, -, hnh⟩ := wanOk_mem hw hm
  rw [hz2] at hx
  revert hx
  rcases Bgp.importRoute N.routers[v]!.config s (announcement ip net path comms med origin)
    with _ | _ | z
  · intro h; cases h
  · intro h; cases h
  · intro h
    exact ⟨z, rfl, by rw [h.nh]; exact hnh⟩

end FatTree.Trial
