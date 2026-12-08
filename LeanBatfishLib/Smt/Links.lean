import LeanBatfishLib.Smt.Keeps
import LeanBatfishLib.Smt.Vc
import LeanBatfishLib.Smt.Bridge

/-!
# From triples about one link to the conditions of a network proof

The verification conditions of a link are triples about `transfer` (or `transferMain`, or
`Bgp.redistribute`) on literal configurations, proved by `link_vc` or `route_vc`. The lemmas
here turn them into what `step_blockP` and a CB-edge need: `SendFitsP`, the result of export
then import, and `FitsOptP`.
-/

namespace LeanBatfish.Smt

open LeanBatfish LeanBatfish.Model Std.WP

/-- A triple that excludes errors gives a result that satisfies the postcondition. -/
theorem of_triple_ok {α : Type} {x : EvalM α} {Q : α → Prop}
    (ht : Triple x True Q (fun _ => False)) : ∃ a, x = .ok a ∧ Q a := by
  have := (Triple.iff.mp ht) trivial
  match x, this with
  | .ok a, h => exact ⟨a, rfl, h⟩
  | .error _, h => exact h.elim

/-- A route that `u` exports and `v` imports is a result of `transfer`. -/
theorem transfer_of_ok {cu cv : Configuration} {s : Bgp.Session} {r e z : Route}
    (he : Bgp.exportRoute cu s.reverse r = .ok (some e)) (hz : Bgp.importRoute cv s e = .ok (some z)) :
    transfer cu cv s r = .ok (some z) := by
  simp only [transfer, he, bind, Except.bind]
  exact hz

/-- A result of `transfer` is a route that `u` exports and `v` imports. -/
theorem ok_of_transfer {cu cv : Configuration} {s : Bgp.Session} {r z : Route}
    (h : transfer cu cv s r = .ok (some z)) :
    ∃ e, Bgp.exportRoute cu s.reverse r = .ok (some e) ∧ Bgp.importRoute cv s e = .ok (some z) := by
  simp only [transfer, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i o ho
    cases o with
    | none => cases h
    | some e => exact ⟨e, ho, h⟩

/-- A main-RIB route exported directly and imported is a result of `transferMain`. -/
theorem transferMain_of_ok {cu cv : Configuration} {s : Bgp.Session} {r e z : Route}
    (he : Bgp.exportMainRibRoute cu s.reverse r = .ok (some e))
    (hz : Bgp.importRoute cv s e = .ok (some z)) : transferMain cu cv s r = .ok (some z) := by
  simp only [transferMain, he, bind, Except.bind]
  exact hz

/-- The attribute policy of generated routes plays no part in exporting a route that is not
generated. -/
theorem exportMainRibRoute_not_generated {c : Configuration} {s : Bgp.Session} {r : Route}
    (hr : r.generated = false) (f : Route → Option RoutingPolicy) :
    Bgp.exportMainRibRoute c s r f = Bgp.exportMainRibRoute c s r := by
  simp [Bgp.exportMainRibRoute, hr]

/-- Redistribution into BGP takes no BGP route. -/
theorem redistribute_bgp {c : Configuration} {p : BgpProcess} {pol : RoutingPolicy}
    {mech : OriginMechanism} {r : Route} (hr : r.isBgpRoute = true) :
    Bgp.redistribute c p pol mech r = .ok none := by
  simp [Bgp.redistribute, hr, pure, Except.pure]

/-- A triple about redistribution gives `FitsOptP`. -/
theorem fitsOptP_of_triple {block : Prefix → Bool} {Q : Route → Prop} {e : EvalM (Option Route)}
    (ht : Triple e True (fun o => ∀ z, o = some z → Q z) (fun _ => True)) :
    FitsOptP block Q e :=
  fun y hy _ => of_triple ht hy y rfl

/-- What router `k` sends over a link of router `v` (session `s` seen from `v`) of a BGP route
`x`, imported by `v` with configuration `cv`, fits `Q`, when a triple about `transfer` says
so on `k`'s configuration `cu`. -/
theorem sendFitsP_of_bgp {block : Prefix → Bool} {Q : Route → Prop} {k : Router}
    {cu cv : Configuration} {s : Bgp.Session} {x : Route} (hcu : k.config = cu)
    (hx : x.isBgpRoute = true)
    (ht : Triple (transfer cu cv s x) True (fun o => ∀ z, o = some z → Q z) (fun _ => True)) :
    SendFitsP block Q k s.reverse cv s x := by
  refine ⟨fun y hy z hz _ => ?_, fun hb => by rw [hx] at hb; cases hb⟩
  rw [hcu] at hy
  exact of_triple ht (transfer_of_ok hy hz) z rfl

/-- The same for a route that may come from the main RIB, with a triple about `transferMain`
for the routes that are not BGP routes, which are not generated. -/
theorem sendFitsP_of_main {block : Prefix → Bool} {Q : Route → Prop} {k : Router}
    {cu cv : Configuration} {s : Bgp.Session} {x : Route} (hcu : k.config = cu)
    (ht : Triple (transfer cu cv s x) True (fun o => ∀ z, o = some z → Q z) (fun _ => True))
    (hm : x.isBgpRoute = false → x.generated = false ∧
      Triple (transferMain cu cv s x) True (fun o => ∀ z, o = some z → Q z) (fun _ => True)) :
    SendFitsP block Q k s.reverse cv s x := by
  refine ⟨fun y hy z hz _ => ?_, fun hb y hy z hz _ => ?_⟩
  · rw [hcu] at hy
    exact of_triple ht (transfer_of_ok hy hz) z rfl
  · obtain ⟨hg, hmt⟩ := hm hb
    rw [hcu, exportMainRibRoute_not_generated hg] at hy
    exact of_triple hmt (transferMain_of_ok hy hz) z rfl

/-- A triple about `transfer` that excludes errors and promises a route gives the route that
`u` exports and `v` imports. -/
theorem through_of_triple {cu cv : Configuration} {s : Bgp.Session} {x : Route}
    {Q : Route → Prop}
    (ht : Triple (transfer cu cv s x) True (fun o => ∃ z, o = some z ∧ Q z) (fun _ => False)) :
    ∃ e, Bgp.exportRoute cu s.reverse x = .ok (some e) ∧
      ∃ z, Bgp.importRoute cv s e = .ok (some z) ∧ Q z := by
  obtain ⟨o, ho, z, rfl, hz⟩ := of_triple_ok ht
  obtain ⟨e, he, hi⟩ := ok_of_transfer ho
  exact ⟨e, he, z, hi, hz⟩

/-- A triple with a weaker postcondition. -/
theorem triple_mono {α : Type} {x : EvalM α} {Q R : α → Prop} {E : String → Prop}
    (ht : Triple x True Q E) (hQR : ∀ a, Q a → R a) : Triple x True R E := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => hQR a (Triple.iff.mp ht trivial)
  | error m => exact Triple.iff.mpr fun _ => Triple.iff.mp ht trivial

/-- A triple that promises a route satisfying `Q` gives the triple that every route satisfies
what `Q` implies. -/
theorem triple_weaken {x : EvalM (Option Route)} {Q R : Route → Prop}
    (ht : Triple x True (fun o => ∃ z, o = some z ∧ Q z) (fun _ => False))
    (hQR : ∀ z, Q z → R z) :
    Triple x True (fun o => ∀ z, o = some z → R z) (fun _ => True) := by
  obtain ⟨o, ho, z, rfl, hz⟩ := of_triple_ok ht
  subst ho
  apply Triple.iff.mpr
  intro _
  show ∀ z', some z = some z' → R z'
  intro z' h
  cases h
  exact hQR z hz

/-- A route without BGP attributes is not exported over a session. -/
theorem transfer_bgp_none {cu cv : Configuration} {s : Bgp.Session} {r : Route}
    (h : r.bgp = none) : transfer cu cv s r = .ok none := by
  simp [transfer, Bgp.exportRoute, Bgp.preExport, h, pure, Except.pure, bind, Except.bind]

/-- So whatever `transfer` gives of it satisfies any postcondition. -/
theorem triple_bgp_none {cu cv : Configuration} {s : Bgp.Session} {r : Route} {Q : Route → Prop}
    (h : r.bgp = none) :
    Triple (transfer cu cv s r) True (fun o => ∀ z, o = some z → Q z) (fun _ => True) := by
  rw [transfer_bgp_none h]
  apply Triple.iff.mpr
  intro _
  show ∀ z, none = some z → Q z
  intro z hz
  cases hz

/-- A route with BGP attributes that is not generated is a BGP route. -/
theorem isBgp_of {r : Route} {Q : BgpAttrs → Prop} (hg : r.generated = false)
    (hb : ∃ a, r.bgp = some a ∧ Q a) : r.isBgpRoute = true := by
  obtain ⟨a, ha, -⟩ := hb
  simp [Route.isBgpRoute, ha, hg]

end LeanBatfish.Smt
