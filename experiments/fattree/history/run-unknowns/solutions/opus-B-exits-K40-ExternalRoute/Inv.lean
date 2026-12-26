import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Sound
import LeanBatfishLib

/-!
# The invariant and the converged predicates

`Good S t r`: a route for the prefix as it may be at a router of tier `t`. `Inv`: every route
a router holds is usable for forwarding, and its routes for the prefix are good. `Q conn`: the
main RIB resolves the addresses of the router's peers. `Q route`: the router selects a route for
the prefix that is active in its main RIB.
-/

namespace FatTree.Exits.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory

/-- The route carries the known communities. -/
def Sat (kn : Community → Option Bool) (r : Route) : Prop :=
  ∀ c b, kn c = some b → r.communities.contains c = b

/-- A route for the prefix as it may be at a router of tier `t`. -/
structure Good (S : List Nat) (t : Nat) (r : Route) : Prop where
  bgp : r.bgp.isSome = true
  gen : r.generated = false
  proto : r.protocol = .bgp
  nonRouting : r.nonRouting = false
  sat : Sat (knAt S t) r
  path : ∀ s ∈ r.asPath, ∀ a ∈ s.asns, a < 4200000000 ∨ t < asTier a

/-- Every route of `rs` for the prefix is good. -/
def GoodRs (p : Prefix) (S : List Nat) (t : Nat) (rs : Array Route) : Prop :=
  ∀ r ∈ rs, r.network = p → Good S t r

/-- The invariant of router `v`. -/
structure Inv (N : Network) (p : Prefix) (S : List Nat) (v : Fin N.size) (x : RouterState) :
    Prop where
  fwd : AllFwd x
  main : GoodRs p S (tierN N v) x.main
  bgp : GoodRs p S (tierN N v) x.bgp
  best : GoodRs p S (tierN N v) x.bgpBest

/-- The converged predicates. -/
inductive Ix
  | conn
  | route
  deriving DecidableEq

def Q (N : Network) (p : Prefix) (v : Fin N.size) : Ix → RouterState → Prop
  | .conn, x => (∀ l ∈ N.routers[v].bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp) ∧
      ∀ e ∈ N.routers[v].externalPeers, Bgp.resolvable (Rib.ofRoutes x.main) e.1
  | .route, x => ∃ r ∈ x.bgpBest, r.network = p ∧ (Rib.ofRoutes x.main).isActive r = true

theorem inv_empty (N : Network) (p : Prefix) (S : List Nat) (v : Fin N.size) :
    Inv N p S v {} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr; simp [RouterState.routes] at hr
  all_goals intro r hr; simp at hr

/-! ## Knowledge and goodness -/

theorem tenant_ne (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    tenantTag t ≠ externalTag ∧ tenantTag t ≠ downTag ∧ tenantTag t ≠ Bgp.noExport ∧
      tenantTag t ≠ Bgp.noAdvertise ∧ tenantList.find? (fun t' => tenantTag t' == tenantTag t) = some t := by
  have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem knAt_tenant (S : List Nat) (t' t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    knAt S t' (tenantTag t) = some (decide (t ∈ S)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tenant_ne t h1 h8
  simp [knAt, h1, h2, h3, h4, h5]

theorem knWan_tenant (S : List Nat) (t : Nat) (h1 : 1 ≤ t) (h8 : t ≤ 8) :
    knWan S (tenantTag t) = some (decide (t ∈ S)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tenant_ne t h1 h8
  simp [knWan, h1, h2, h3, h4, h5]

theorem tags_ne : externalTag ≠ downTag ∧ externalTag ≠ Bgp.noExport ∧ externalTag ≠ Bgp.noAdvertise ∧
    downTag ≠ Bgp.noExport ∧ downTag ≠ Bgp.noAdvertise ∧ Bgp.noExport ≠ Bgp.noAdvertise := by
  decide

/-- A good route carries what `knAt` says. -/
theorem sat_of_good {S : List Nat} {t : Nat} {r : Route} (h : Good S t r) : Sat (knAt S t) r := h.sat

/-- From what is known of a route's communities, if it describes tier `t`, the route carries
the external mark and is for the tenants `S`. -/
theorem goodKn_sound {S : List Nat} {t : Nat} {kn : Community → Option Bool} {r : Route}
    (hg : goodKn S t kn = true) (hs : Sat kn r) : Sat (knAt S t) r := by
  simp only [goodKn, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hg
  obtain ⟨⟨⟨⟨he, hd⟩, hx⟩, ha⟩, ht⟩ := hg
  intro c b hc
  unfold knAt at hc
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := tags_ne
  split at hc
  · subst_vars; simp only [Option.some.injEq] at hc; subst hc; exact hs _ _ he
  split at hc
  · subst_vars; simp only [Option.some.injEq] at hc; subst hc; exact hs _ _ hd
  split at hc
  · subst_vars; simp only [Option.some.injEq] at hc; subst hc; exact hs _ _ hx
  split at hc
  · subst_vars; simp only [Option.some.injEq] at hc; subst hc; exact hs _ _ ha
  split at hc
  · rename_i t' hf
    have hm := List.mem_of_find?_eq_some hf
    have hc' := List.find?_some hf
    simp only [beq_iff_eq] at hc'
    subst hc'
    simp only [Option.some.injEq] at hc; subst hc
    exact hs _ _ (ht t' hm)
  · cases hc

/-- What a good route at tier `t` gives the requirement. -/
theorem good_req {S : List Nat} {t : Nat} {r : Route} (h : Good S t r) :
    (communitiesOf r).contains externalTag = true ∧ ForTenants S r := by
  refine ⟨h.sat _ _ (by simp [knAt]), fun t' h1 h8 => ?_⟩
  have := h.sat _ _ (knAt_tenant S t t' h1 h8)
  show r.communities.contains (tenantTag t') = true ↔ t' ∈ S
  rw [this]; simp

end FatTree.Exits.K40.Sol
