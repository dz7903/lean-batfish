import experiments.fattree.runs.trial.Net

/-!
# The invariant and the converged predicates
-/

namespace FatTree.Exits.K4

open LeanBatfish LeanBatfish.Model

section
variable (p : Prefix) (S : List Nat)

/-- What every route for `p` at router `v` satisfies. -/
structure Good (v : Fin network.size) (r : Route) : Prop where
  bits : goodBits (tierOf v) (bitsOf r.communities) = true
  tenants : ForTenants S r
  bgp : r.bgp.isSome = true
  gen : r.generated = false
  wan : tierOf v = some 2 → ∀ s ∈ r.asPath, ∀ a ∈ s.asns, a < 4200000000
  aggr : tierOf v = some 1 → ∀ s ∈ r.asPath, ∀ a ∈ s.asns, a < 4200000000 ∨ 4200100000 ≤ a

/-- The invariant: every route is usable for forwarding, and every route for `p` is good. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop :=
  AllFwd x ∧ ∀ r, (r ∈ x.bgp ∨ r ∈ x.bgpBest ∨ r ∈ x.main) → r.network = p → Good S v r

/-- The converged predicates. -/
def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn, x => (∀ l ∈ network.routers[v].bgpLinks,
        Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
      ∀ e ∈ network.routers[v].externalPeers, Bgp.resolvable (Rib.ofRoutes x.main) e.1 = true
  | .has, x => ∃ r ∈ x.bgpBest, r.network = p

end

theorem Good.ext {S : List Nat} {v : Fin network.size} {r : Route} (g : Good S v r) :
    (communitiesOf r).contains externalTag = true := by
  have h := g.bits
  simp only [goodBits, Bool.and_eq_true] at h
  have := contains_bitsOf (C := r.communities) (c := externalTag) (by decide)
  show r.communities.contains externalTag = true
  rw [← this]; exact h.1.1.1

end FatTree.Exits.K4
