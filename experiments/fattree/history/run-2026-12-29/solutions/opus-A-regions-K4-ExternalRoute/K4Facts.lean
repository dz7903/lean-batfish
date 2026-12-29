import experiments.fattree.runs.trial.K4Defs

/-!
# `RouteFacts` for the network with 4 regions, from the crossing facts

`Crossing p t` collects the facts about single routes on single sessions that remain to be
proved (they need reasoning about the route maps on symbolic routes, hence about the Java
regexes of the configurations against `classRegex`). Everything else of `RouteFacts` is proved
here, by evaluation where it is about the topology.
-/

namespace Trial.K4

open LeanBatfish LeanBatfish.Model Company

/-- For each class (1 to 6) and router, the index of a link from the tier above that is open to
the class (0 for gateways, unused). -/
def choiceTable : List (List Nat) :=
  [[0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 3, 3, 0, 4, 1, 0, 2, 1],
   [0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 0, 0, 3, 3, 0, 5, 1, 0, 2, 1],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 4, 3, 0, 4, 2, 1, 3, 1],
   [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 0, 4, 3, 0, 0, 1, 0, 0, 0, 0, 0, 3, 6, 5, 4, 1, 0, 2, 2],
   [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 4, 0, 0, 2, 5, 0, 1, 0, 0, 0, 0, 0, 3, 3, 0, 4, 1, 0, 2, 1],
   [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 2, 2, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 3, 3, 0, 4, 1, 0, 2, 1]]

def choice (t : Nat) (i : Fin N.size) : Nat := ((choiceTable[t - 1]?).bind (·[i.val]?)).getD 0

/-- The chosen link of every router that is not a gateway comes from the tier above. -/
def choiceOkB (t : Nat) : Bool :=
  (List.finRange N.size).all fun i => rankOf i == 0 ||
    match N.routers[i].bgpLinks[choice t i]? with
    | some l => if h : l.sender < N.size then rankOf ⟨l.sender, h⟩ < rankOf i else false
    | none => false

theorem choiceOk : ∀ t ∈ List.range' 1 6, choiceOkB t = true := by native_decide

theorem tiers : (List.finRange N.size).all (fun i =>
    tier (hostOf N i) == some 0 || tier (hostOf N i) == some 1 ||
    tier (hostOf N i) == some 2 || tier (hostOf N i) == some 3) = true := by native_decide

theorem rank_ne_zero {i : Fin N.size} (h : ¬ IsGateway N i) : rankOf i ≠ 0 := by
  have := List.all_eq_true.mp tiers i (List.mem_finRange i)
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  unfold IsGateway at h
  unfold rankOf
  rcases this with ((h0 | h0) | h0) | h0 <;> rw [h0] at h ⊢ <;> simp_all

theorem classB_ofClass {t : Nat} {r : Route} (h : classB t r = true) : OfClass t r := by
  intro u hu1 hu6
  have hu : u ∈ List.range' 1 6 := List.mem_range'_1.mpr ⟨hu1, by omega⟩
  have := List.all_eq_true.mp h u hu
  unfold InClass
  split at this
  · rename_i b hb
    rw [hb]
    cases b <;> simp_all <;> omega
  · cases this

/-- The facts about single routes that remain. -/
structure Crossing (p : Prefix) (t : Nat) : Prop where
  wan_live : ∀ i, IsGateway N i → ∀ e ∈ N.routers[i].externalPeers, ∀ y : Route,
    y.network = p → InOrder t y →
    (∃ asPath communities med origin, y = announcement e.1 p asPath communities med origin) →
    ∃ z, Bgp.importRoute N.routers[i].config e.2 y = .ok (some z) ∧ z.nextHop = .ip e.1
  wan_safe : ∀ (i : Fin N.size), ∀ e ∈ N.routers[i].externalPeers, ∀ y z : Route,
    y.network = p → InOrder t y →
    (∃ asPath communities med origin, y = announcement e.1 p asPath communities med origin) →
    Bgp.importRoute N.routers[i].config e.2 y = .ok (some z) → goodB t i z = true
  link_live : ∀ (i : Fin N.size), rankOf i ≠ 0 → ∀ l, N.routers[i].bgpLinks[choice t i]? = some l →
    ∀ hk : l.sender < N.size, ∀ y : Route, y.network = p → goodB t ⟨l.sender, hk⟩ y = true →
    ∃ e z, Bgp.exportRoute N.routers[l.sender].config l.session.reverse y = .ok (some e) ∧
      Bgp.importRoute N.routers[i].config l.session e = .ok (some z) ∧
      z.nextHop = .ip l.session.remoteIp
  link_safe : ∀ (i : Fin N.size), ∀ l ∈ N.routers[i].bgpLinks, ∀ hk : l.sender < N.size,
    ∀ x e z : Route, x.network = p → goodB t ⟨l.sender, hk⟩ x = true →
    Bgp.exportRoute N.routers[l.sender].config l.session.reverse x = .ok (some e) →
    Bgp.importRoute N.routers[i].config l.session e = .ok (some z) → goodB t i z = true

def routeFacts {p : Prefix} {t : Nat} (h1 : 1 ≤ t) (h8 : t ≤ 6) (X : Crossing p t) :
    RouteFacts N p t where
  Good i r := goodB t i r = true
  Reach _ := True
  rank := rankOf
  reach_branch _ _ := trivial
  good_bgp i r h := by
    unfold goodB at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1
  good_safe i r h := by
    unfold goodB at h
    simp only [Bool.and_eq_true] at h
    exact ⟨h.1.1.1.1.1.2, classB_ofClass h.1.1.1.1.2⟩
  wan_live := X.wan_live
  wan_safe := X.wan_safe
  link_live i _ hg := by
    have hr := rank_ne_zero hg
    have hc := List.all_eq_true.mp (choiceOk t (List.mem_range'_1.mpr ⟨h1, by omega⟩)) i
      (List.mem_finRange i)
    simp only [Bool.or_eq_true, beq_iff_eq, hr, false_or] at hc
    split at hc
    · rename_i l hl
      split at hc
      · rename_i hk
        refine ⟨l, Array.mem_of_getElem? hl, hk, by simpa using hc, trivial, fun y hy hg' => ?_⟩
        exact X.link_live i hr l hl hk y hy hg'
      · cases hc
    · cases hc
  link_safe := X.link_safe

end Trial.K4
