import experiments.fattree.«reference-c».K4.Defs
import LeanBatfishLib.Smt.Selection

/-!
# Which route a router selects (4 pods): an example of selection by the SMT solver

Written by hand, not part of the proofs of R and RF. The aggregation router `aggr0_1` is
drained: it prepends its AS three more times, so the paths through it are three ASes longer. An
edge router of another pod hears the destination from both aggregation routers of its pod, by a
path of 4 ASes or of 7, and should select a short one. Three steps prove it, the first two with
the solver:

* `links_ok`: the interfaces of `Defs.lean` with what selection compares (`RL`: the protocol,
  the weight, the local preference, and the length of the AS path) are kept by every link.
  A link's condition counts the ASes a router prepends, so the lengths are proved, not assumed.
* `short_dominates`: among the routes of an edge router's interface, a short one beats a long
  one (`Dominates`).
* `selects_short`: so every best path its BGP RIB selects for the destination is a short one,
  whenever a short one is among the candidates (`selectBgp_dominant_of`).

The solver compares lengths as numbers; it never counts the ASes of a rendered path.
-/

namespace FatTree.K4.ReferenceC

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt LeanBatfish.Bgp
  FatTree.ReferenceC

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- The two lengths of the AS paths of a role's routes: without and with the drained router. -/
def lens : Role → Nat × Nat
  | .origin => (0, 0)
  | .aggr0 => (1, 1)
  | .edge0 | .core => (2, 5)
  | .aggrOther => (3, 6)
  | .edgeOther => (4, 7)

/-- The local preference of a role's routes: 200 from below, 100 otherwise. -/
def lpOf : Role → Nat
  | .aggr0 => 200
  | _ => 100

/-- The interface of a role with what selection compares. -/
def RL (r : Role) (x : Route) : Prop :=
  ifaceR reOf r x ∧ x.protocol = .bgp ∧ ∃ a, x.bgp = some a ∧ a.weight = 0 ∧
    a.localPreference = lpOf r ∧ a.originMechanism = .learned ∧
    (a.asPath.length = (lens r).1 ∨ a.asPath.length = (lens r).2)

/-- The origin's BGP route: its path is empty. -/
def OriginBgpL (x : Route) : Prop := OriginBgp x ∧ ∃ a, x.bgp = some a ∧ a.asPath.length = 0

/-- The table of the links for these interfaces. -/
def linksL : LinkTable Label where
  net := some dst
  cfg := fun u => configAt snapshot u
  links := (linksOf network shape).filter (!·.main)
  Pre := fun l => match l.src with
    | .origin => OriginBgpL
    | r => RL r
  Post := fun l ip => if l.through then Through (RL l.dst) ip else Within (RL l.dst)
  Err := fun l _ => if l.through then False else True

-- Every link keeps the interfaces, lengths included.
link_classes links_ok' : linksL unfolding [RL, OriginBgpL, lens, lpOf, reOf, ifaceR, Through,
  Within, Origin, OriginBgp, OriginConnected, Learned, Advertisable, down, Role.down]

/-- The routes whose path avoids the drained router. -/
def Short (x : Route) : Prop := ∃ a, x.bgp = some a ∧ a.asPath.length = 4

/-- At an edge router of another pod, a short route beats a long one. -/
theorem short_dominates : Dominates (RL .edgeOther) Short := by
  dominates_vc [RL, Short, lens, lpOf, reOf, ifaceR, Learned, Advertisable, down, Role.down]

/-- So its BGP RIB selects short routes for the destination, whenever one is a candidate. -/
theorem selects_short {st : RibSettings} {main : Rib} {old cands : Array Route}
    (hC : ∀ c ∈ cands, c.network = dst → RL .edgeOther c)
    (hS : ∃ s ∈ cands, s.network = dst ∧ Short s) :
    ∀ x ∈ (selectBgp st main old cands).2, x.network = dst → Short x :=
  selectBgp_dominant_of hC
    (fun c hc => by
      obtain ⟨_, _, a, ha, _, _, hm, _⟩ := hc
      simp [ha, BgpAttrs.isTrackableLocal, hm])
    hS short_dominates

end FatTree.K4.ReferenceC
