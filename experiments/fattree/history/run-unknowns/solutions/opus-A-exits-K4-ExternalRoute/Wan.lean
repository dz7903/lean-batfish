import experiments.fattree.runs.trial.Fabric

/-!
# Announcements from the WAN, and the tenants of routes
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy FatTree

/-- The tenant mask of `S`. -/
def maskOf (S : List Nat) : List Bool := (List.range 8).map fun t => decide (t + 1 ∈ S)

theorem maskOf_mem {S : List Nat} (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) : maskOf S ∈ masks := by
  simp only [masks, List.mem_filter]
  refine ⟨mem_allBL 8 _ (by simp [maskOf]), ?_⟩
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil S hne
  obtain ⟨h1, h8⟩ := hS t ht
  simp only [List.any_eq_true, id_eq, maskOf, List.mem_map, List.mem_range]
  exact ⟨true, ⟨t - 1, by omega, by simp; rw [Nat.sub_add_cancel h1]; exact ht⟩, rfl⟩

theorem getD_maskOf (S : List Nat) (t : Nat) (ht : t < 8) :
    (maskOf S).getD t false = decide (t + 1 ∈ S) := by
  simp [maskOf, List.getD_eq_getElem?_getD, ht]

/-- What an announcement in order says of its communities. -/
theorem knows_inOrder {S : List Nat} {x : Route} (h : InOrder S x) :
    KnowsL (Kwan (maskOf S)) x.communities := by
  obtain ⟨hten, hdown, hext, hne, hna, _⟩ := h
  intro c v hv
  obtain ⟨⟨c', v'⟩, hf, hv'⟩ := Option.map_eq_some_iff.mp hv
  simp only at hv'; subst hv'
  have hc := List.find?_some hf
  simp only [beq_iff_eq] at hc; subst hc
  have hm := List.mem_of_find?_eq_some hf
  simp only [Kwan, tenantKnow, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨t, ht, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [getD_maskOf S t ht]
    have := hten (t + 1) (by omega) (by omega)
    exact Bool.eq_iff_iff.mpr (by simpa [communitiesOf, Route.communities] using this)
  · simpa [communitiesOf, Route.communities] using hne
  · simpa [communitiesOf, Route.communities] using hna
  · simpa [communitiesOf, Route.communities] using hext
  · simpa [communitiesOf, Route.communities] using hdown

/-- **Safety at the WAN**: an announcement of `p` in order that a core imports is a route of a
core. -/
theorem wan_safe {S : List Nat} {i : Nat} {ir : Router} (hi : N.routers[i]? = some ir)
    {e : Ip × Bgp.Session} (hchk : wanCheck (maskOf S) i e = true)
    (hfab : ∀ l, ir.config.routeFilterLists.find? "FABRIC" = some l → fabricList l = true)
    (hj : useOutputAttributesFor ir.config = false)
    {p : Prefix} (hp : External p) {x z : Route} (hx : x.network = p) (hin : InOrder S x)
    (hgen : x.generated = false) (hnr : x.nonRouting = false)
    (himp : Bgp.importRoute ir.config e.2 x = .ok (some z)) : RG (maskOf S) 2 z := by
  unfold wanCheck at hchk
  simp only [getElem!_of_getElem? hi] at hchk
  cases hipol : e.2.localEnd.af.importPolicy.bind ir.config.routingPolicies.find? with
  | none => simp [hipol] at hchk
  | some ipol =>
    simp only [hipol] at hchk
    cases hs : symCall ⟨ir.config, Kwan (maskOf S), ["FABRIC"]⟩ policyFuel ipol with
    | none => simp [hs] at hchk
    | some rw1 =>
      obtain ⟨r, ws⟩ := rw1
      simp only [hs, Bool.and_eq_true] at hchk
      obtain ⟨_, hent⟩ := hchk
      obtain ⟨_, attrs, nhip, hattrs, _, _, hz⟩ := importRoute_sym
        (K := ⟨ir.config, Kwan (maskOf S), ["FABRIC"]⟩) himp hipol rfl hj (knows_inOrder hin)
        (by
          intro n hn l hl
          simp at hn; subst hn
          rw [hx]; exact permits_external (hfab l hl) hp) hs
      obtain ⟨hbc, hbp, hbg, hbb, hbr⟩ := importB_fields _ attrs hattrs e.2 nhip
      rw [hz]
      obtain ⟨_, _, k3, k4, k5, _, k7⟩ := applyWs_fields x ws _
      refine ⟨?_, knows_of_entails hent (knows_applyWs ws hbc hbb (knows_inOrder hin)), ?_,
        by rw [k7, hbr, hnr]⟩
      · simp only [Route.isBgpRoute, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨by rw [k4]; exact hbb, by rw [k3, hbg, hgen]⟩
      · intro seg hseg a ha
        rw [k5, hbp] at hseg
        have := hin.2.2.2.2.2 seg (by simpa [Route.asPath, hattrs] using hseg) a ha
        simp [asOk, this]

end FatTreeProof
