import LeanBatfishLib.CBGraph.Indexed

namespace Tests.IndexedCBGraph
open LeanBatfish.Theory IndexedCBGraph

/-! ## A route that needs another route first

Two routers and two prefixes, `a` (index `0`) and `c` (index `1`). Router `0` originates both
and sends them to router `1`. Router `1` takes `a` always, but takes `c` only if its table
before the update already had `a`, as a BGP route is kept only if its next hop resolves in the
router's previous main RIB. So router `1` gets `a` first, then `c`: the predicate for `c` at
router `1` needs the one for `a` of the router's own state. -/

/-- A router's state: its table before the update started (`old`), and its table. -/
private structure St where
  old : Fin 2 → Bool
  rib : Fin 2 → Bool

private def net : Protocol 2 where
  State := St
  Msg := Fin 2 → Bool
  Input := Unit
  nbrs v := if v = 1 then [0] else []
  init v s _ := { old := s.rib, rib := fun _ => v == 0 }
  transfer _ _ s := s.rib
  merge _ s m := { s with rib := fun p => s.rib p || (m p && (p == 0 || s.old 0)) }

private def graph : IndexedCBGraph net (fun _ _ => True) (Fin 2) where
  Inv _ _ := True
  Q _ p s := s.rib p = true
  roots := [{ router := 0, concl := 0 }, { router := 0, concl := 1 }]
  edges := [{ src := 0, prem := 0, dst := 1, concl := 0 },
            { src := 0, prem := 1, dst := 1, own := [0], concl := 1 }]
  -- Before the edge's link, the router remembers its own predicates in `old`.
  rest e s := ∀ j ∈ e.own, s.old j = true
  comm := by
    intro _ s m₁ m₂
    simp only [net, Bool.or_assoc, St.mk.injEq, true_and]
    funext p
    generalize (p == 0 || s.old 0) = b
    cases s.rib p <;> cases m₁ p <;> cases m₂ p <;> cases b <;> rfl
  edge_link := by decide
  init_inv := by intros; trivial
  merge_inv := by intros; trivial
  rootRest r s := s.rib r.concl = true
  rootRest_init := by
    intro r hr _ _ _ _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl
  rootRest_merge := by
    intro r _ u _ _ sv _ hsv
    simp [net, hsv]
  root := fun _ _ _ h => h
  rest_init := by
    intro e _ s _ _ _ hown j hj
    exact hown j hj
  rest_merge := by
    intro e _ _ _ _ sv _ hsv
    exact hsv
  edge := by
    intro e he su sv _ hsu hrest
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp [net, show su.rib 0 = true from hsu]
    · have : sv.old 0 = true := hrest 0 (List.mem_singleton_self _)
      simp [net, show su.rib 1 = true from hsu, this]

#guard connected graph.roots graph.edges 1 1
-- Without the root for `a`, router `1` never gets `c`.
#guard !connected (graph.roots.drop 1) graph.edges 1 1
-- Router `1`'s `c` relies on the link from `0` and on router `1` reading itself.
#guard !tolerates graph.roots graph.edges 1 1 1

/-- From empty tables, router `1` eventually has `c`. -/
example : net.toSystem.EventuallyStable (fun _ _ => True)
    (fun _ => ⟨fun _ => false, fun _ => false⟩) (fun Y => (Y 1).rib 1 = true) :=
  graph.eventuallyStable (fun _ => trivial) [(1, 1)]
    (fun f hf => by
      simp only [List.mem_singleton] at hf
      subst hf; exact Connected.of_connected (by decide))
    _ fun _ _ hQ => hQ (1, 1) (List.mem_singleton_self _)

end Tests.IndexedCBGraph
