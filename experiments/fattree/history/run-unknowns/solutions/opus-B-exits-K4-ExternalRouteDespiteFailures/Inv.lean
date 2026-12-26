import experiments.fattree.runs.trial.Checks

/-!
# The invariant: every route for the prefix has its router's profile

`Good p S i x`: a route `x` for `p` at router `i` is a BGP route with the communities of
`prof S i` among those of `T`, and its AS path avoids the AS numbers `forb i`. `Inv` asks it of
every route of the main RIB and the BGP RIB, and `inv_update` proves that updates keep it.
-/

namespace FatTree.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

set_option linter.unusedSimpArgs false

/-- The AS path contains none of the AS numbers `L`. -/
def Avoids (L : List Nat) (path : AsPath) : Prop := ∀ a ∈ L, Bgp.AsPath.containsAs path a = false

section
variable (p : Prefix) (S : List Nat)

def Good (i : Nat) (x : Route) : Prop :=
  x.network = p → x.bgp.isSome = true ∧ HasProf (prof S i) x ∧ Avoids (forb i) x.asPath ∧
    x.protocol = .bgp ∧ x.nonRouting = false ∧ x.generated = false

def Inv (i : Nat) (X : RouterState) : Prop :=
  (∀ x ∈ X.main, Good p S i x) ∧ (∀ x ∈ X.bgp, Good p S i x) ∧ (∀ x ∈ X.bgpBest, Good p S i x)

/-- What the proof needs of the tenants `S`, checked by computation for each of them. -/
structure Cks : Prop where
  link : ∀ v : Fin N.size, ∀ l ∈ N.routers[v].bgpLinks, linkInvB S v l = true
  wan : ∀ v : Fin N.size, tierOf v = 2 → wanB S v = true
  wanAcc : ∀ v : Fin N.size, tierOf v = 2 → wanAccB S v = true
  noAdv : ∀ v : Fin N.size, (prof S v).contains Bgp.noAdvertise = false
  noExp : ∀ v : Fin N.size, (prof S v).contains Bgp.noExport = false
  ext : ∀ v : Fin N.size, (prof S v).contains externalTag = true
  ten : ∀ v : Fin N.size, ∀ t, 1 ≤ t → t ≤ 8 → (prof S v).contains (tenantTag t) = decide (t ∈ S)
  wten : ∀ t, 1 ≤ t → t ≤ 8 → (wanProf S).contains (tenantTag t) = decide (t ∈ S)
  wother : ∀ c ∈ [downTag, externalTag, Bgp.noExport, Bgp.noAdvertise], (wanProf S).contains c = false

end

theorem inv_empty (p : Prefix) (S : List Nat) (i : Nat) : Inv p S i {} := by
  simp [Inv]

/-! ## Facts from `routerB` -/

section
variable (i : Fin N.size)

theorem rB : routerB i = true := routerB_all i

structure RF (r : Router) : Prop where
  bp : ∃ bp, r.bgp = some bp ∧ bp.aggregates = #[] ∧ (Bgp.ribSettings bp).multipath = false
  ann : r.announcements = #[]
  cst : r.conditionalStatics = #[]
  gen : r.vrf.generatedRoutes = #[]
  ospf : r.ospf = none
  isis : r.isis = none
  ebr : r.config.exportBgpFromBgpRib = true
  fmt : useOutputAttributesFor r.config = false
  addp : r.addPathSessions = #[]
  base : ∀ b ∈ r.base, ∃ q ∈ fabricBlocks, q.containsPrefix b.network = true
  links : ∀ l ∈ r.bgpLinks, l.sender < N.size ∧ SessOk l.session ∧ SessOk l.session.reverse ∧
    l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
    ∃ k, N.routers[l.sender]? = some k ∧ k.bgp.isSome = true ∧
      useOutputAttributesFor k.config = false ∧
      k.config.routeFilterLists.all (fun x => rflB x.2) = true
  rfl : r.config.routeFilterLists.all (fun x => rflB x.2) = true
  ospfLinks : r.ospfLinks = #[]
  isisLinks : r.isisLinks = #[]

theorem rf : RF N.routers[i] := by
  have h := rB i
  simp only [routerB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Array.isEmpty_iff,
    Option.isNone_iff_eq_none, Array.all_eq_true', List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hbp⟩, hann⟩, hcst⟩, hgen⟩, hospf⟩, hisis⟩, hebr⟩, hfmt⟩, haddp⟩,
    hol⟩, hil⟩, _⟩, _⟩, _⟩, hbase⟩, hlinks⟩, _⟩, hrfl⟩ := h
  refine ⟨?_, hann, hcst, hgen, hospf, hisis, hebr, hfmt, haddp, hbase, ?_, ?_, hol, hil⟩
  · split at hbp
    · rename_i bp hb
      simp only [Bool.and_eq_true, Array.isEmpty_iff, Bool.not_eq_true'] at hbp
      exact ⟨bp, hb, hbp.1, hbp.2⟩
    · cases hbp
  · intro l hl
    have := hlinks l hl
    obtain ⟨⟨⟨⟨⟨hs, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := this
    refine ⟨hs, sessOk_of h1, sessOk_of h2, h3, h4, ?_⟩
    split at h5
    · rename_i k hk
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h5
      exact ⟨k, hk, h5.1.1, h5.1.2, h5.2⟩
    · cases h5
  · exact Array.all_eq_true'.mpr fun x hx => hrfl x hx

theorem index_eq : N.routers[i].index = i.val := by
  have h := rB i
  simp only [routerB, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

theorem ext_facts : ∀ e ∈ N.routers[i].externalPeers, tierOf i = 2 ∧ e.2.isEbgp = true ∧
    4200000000 ≤ e.2.localAs := by
  have h := rB i
  simp only [routerB, Bool.and_eq_true, Array.all_eq_true', beq_iff_eq, decide_eq_true_eq] at h
  exact fun e he => ⟨(h.1.2 e he).1.1, (h.1.2 e he).1.2, (h.1.2 e he).2⟩

end

end FatTree.Sol
