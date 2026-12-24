import experiments.fattree.runs.trial.Final

/-! The facts of `Hyps` and `EdgePaths`, as computations. -/

set_option linter.unusedSimpArgs false

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

variable (P : Params)

/-- The checks of one session of router `i`. -/
def linkProp (i : Fin P.N.size) (l : BgpLink) : Prop :=
  l.sender < P.N.size ∧ l.sender ≠ i.val ∧
  exportShapeB (P.N.routers[l.sender]!).config l.session.reverse.localEnd.af.exportPolicy = true ∧
  l.session.reverse.isEbgp = true ∧
  l.session.reverse.localEnd.af.capabilities.allowRemoteAsOut = .always ∧
  l.session.reverse.localEnd.af.capabilities.sendCommunity = false ∧
  l.session.reverse.localEnd.af.capabilities.sendExtendedCommunity = false ∧
  l.session.reverse.additionalPaths = false ∧
  l.session.reverse.advertiseInactive = true ∧
  l.session.reverse.localEnd.peer.generatedRoutes.isEmpty = true ∧
  l.session.isEbgp = true ∧
  l.session.localEnd.af.importPolicy = none ∧
  l.session.localAs = rAsN P.N i.val ∧
  l.session.remoteAs = rAsN P.N l.sender ∧
  rAsN P.N i.val ≠ rAsN P.N l.sender ∧
  P.D i.val ≤ P.D l.sender + 1 ∧
  1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session) ∧
  (P.N.routers[i.val].base.any fun b => b.admin == 0 && !b.nonRouting &&
    b.network == Prefix.make l.session.remoteIp b.network.len) = true ∧
  (P.N.routers[i.val].bgpLinks.all fun l' =>
    l'.session.remoteIp != l.session.remoteIp || l'.sender == l.sender) = true

instance (i : Fin P.N.size) (l : BgpLink) : Decidable (linkProp P i l) := by
  unfold linkProp; infer_instance

theorem linkOK_of {i : Fin P.N.size} {l : BgpLink} (h : linkProp P i l) : LinkOK P i l := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := h
  refine ⟨h1, h2, ⟨h3, h4, h5, h6, h7⟩, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, ?_, ?_⟩
  · obtain ⟨b, hb, hb'⟩ := Array.any_eq_true'.mp h18
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hb'
    exact ⟨b, hb, hb'.1.1, hb'.1.2, hb'.2⟩
  · intro l' hl' hip
    have := Array.all_eq_true'.mp h19 l' hl'
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at this
    rcases this with h | h
    · exact absurd hip h
    · exact h

/-- The checks of router `i`. -/
def routerProp (i : Fin P.N.size) : Prop :=
  P.N.routers[i.val].index = i.val ∧
  P.N.routers[i.val].bgp.isSome = true ∧
  (procOf P.N.routers[i.val]).multipathEbgp = false ∧
  (procOf P.N.routers[i.val]).multipathIbgp = false ∧
  (procOf P.N.routers[i.val]).aggregates.isEmpty = true ∧
  (procOf P.N.routers[i.val]).independentNetworkPolicy = none ∧
  P.N.routers[i.val].ospf.isNone = true ∧
  P.N.routers[i.val].isis.isNone = true ∧
  P.N.routers[i.val].conditionalStatics.isEmpty = true ∧
  P.N.routers[i.val].vrf.generatedRoutes.isEmpty = true ∧
  P.N.routers[i.val].announcements.isEmpty = true ∧
  P.N.routers[i.val].externalPeers.isEmpty = true ∧
  P.N.routers[i.val].config.exportBgpFromBgpRib = true ∧
  P.N.routers[i.val].config.keepsAdmin = true ∧
  (P.N.routers[i.val].base.all fun b => !b.nonForwarding) = true ∧
  (P.N.routers[i.val].base.all fun b => b.network != P.dst || (i == P.e00 && b == P.x0)) = true ∧
  (P.N.routers[i.val].bgpLinks.all fun l => decide (linkProp P i l)) = true ∧
  (i == P.e00 || decide (1 ≤ P.D i.val)) = true

instance (i : Fin P.N.size) : Decidable (routerProp P i) := by
  unfold routerProp; infer_instance

theorem routerOK_of {i : Fin P.N.size} (h : routerProp P i) : RouterOK P i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_, ?_, ?_, ?_⟩
  · intro b hb
    have := Array.all_eq_true'.mp h15 b hb
    simpa using this
  · intro b hb hbd
    have := Array.all_eq_true'.mp h16 b hb
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · exact absurd hbd h
    · exact h
  · intro l hl
    exact linkOK_of P (of_decide_eq_true (Array.all_eq_true'.mp h17 l hl))
  · intro hi
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h18
    rcases h18 with h | h
    · exact absurd h hi
    · exact h

/-- The global checks. -/
def globalProp : Prop :=
  (∀ i : Fin P.N.size, routerProp P i) ∧
  P.N.stepCheck = true ∧
  P.D P.e00.val = 0 ∧
  ((procOf P.N.routers[P.e00.val]).redistributionPolicy.bind
    P.N.routers[P.e00.val].config.routingPolicies.find?).isSome = true ∧
  (match Bgp.redistribute P.N.routers[P.e00.val].config (procOf P.N.routers[P.e00.val]) P.pol0
    .redistribute P.x0 with
    | .ok (some y) => decide (y = P.y0)
    | _ => false) = true ∧
  P.x0 ∈ P.N.routers[P.e00.val].base ∧
  P.x0.network = P.dst ∧ P.x0.admin = 0 ∧ P.x0.nonRouting = false ∧
  P.y0.network = P.dst ∧ P.y0.generated = false ∧
  P.y0.bgp.map (·.communities) = some {} ∧ P.y0.bgp.map (·.asPath) = some #[]

instance : Decidable (globalProp P) := by
  unfold globalProp; infer_instance

theorem hyps_of (h : globalProp P) (hdist0 : ∀ a, P.dist a = 0 → a = rAsN P.N P.e00.val)
    (hpol : P.pol0 = ((procOf P.N.routers[P.e00.val]).redistributionPolicy.bind
      P.N.routers[P.e00.val].config.routingPolicies.find?).getD default) : Hyps P := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨fun i => routerOK_of P (h1 i), h2, hdist0, h3, ?_, ?_, h6, h7, h8, h9, h10, h11, h12, h13⟩
  · rw [hpol]
    cases hh : ((procOf P.N.routers[P.e00.val]).redistributionPolicy.bind
      P.N.routers[P.e00.val].config.routingPolicies.find?) with
    | none => rw [hh] at h4; cases h4
    | some q => rfl
  · split at h5
    · rename_i y hy
      rw [hy]
      have := of_decide_eq_true h5
      rw [this]
    · cases h5

/-- The topology checks, for edge router `e`. -/
def topoB : Fin P.N.size → Nat → List (Fin P.N.size) → Bool
  | _, _, [] => true
  | v, L, u :: rest => u != P.e00 &&
      (P.N.routers[u.val].bgpLinks.any fun l => l.sender == v.val) &&
      decide (L ≤ P.D u.val) && topoB u (L + 1) rest

theorem topoOK_of : ∀ {v : Fin P.N.size} {L : Nat} {vs : List (Fin P.N.size)},
    topoB P v L vs = true → TopoOK P v L vs
  | _, _, [], _ => trivial
  | v, L, u :: rest, h => by
    simp only [topoB, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨l, hl, hs⟩ := Array.any_eq_true'.mp h2
    exact ⟨h1, ⟨l, hl, by simpa using hs⟩, h3, topoOK_of h4⟩

def edgePathsB (pathFor : Fin P.N.size → Nat → List (Fin P.N.size)) (e : Fin P.N.size) : Bool :=
  let ps := (List.range 20).map (pathFor e)
  (List.range 20).all fun j =>
    let path := ps.getD j []
    topoB P P.e00 0 path && path.getLastD P.e00 == e &&
      (pairs (P.e00 :: path)).all fun ab => planeOfL P.e00 ps ab.1 ab.2 == some j

theorem edgePaths_of (pathFor : Fin P.N.size → Nat → List (Fin P.N.size)) (e : Fin P.N.size)
    (h : edgePathsB P pathFor e = true) : EdgePaths P pathFor e := by
  intro j hj
  unfold edgePathsB at h
  have := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
  have hp : ((List.range 20).map (pathFor e)).getD j [] = pathFor e j := by
    simp [List.getD, List.getElem?_map, List.getElem?_range (show j < 20 by omega)]
  simp only [hp, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨⟨h1, h2⟩, h3⟩ := this
  refine ⟨topoOK_of P h1, h2, fun ab hab => ?_⟩
  have := List.all_eq_true.mp h3 ab hab
  simpa [planeOf] using this

end FatTreeProof
