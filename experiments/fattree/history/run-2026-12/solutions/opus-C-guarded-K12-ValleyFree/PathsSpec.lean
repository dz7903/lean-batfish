import experiments.fattree.runs.trial.Lists
import experiments.fattree.runs.trial.Render

/-!
# The AS paths of the interfaces

`paths_spec`: a route whose rendering is one of a role's (`Paths`) has one of the role's AS
paths (`listsOf`), each AS a single AS number.
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model

theorem mk {L : List (List Nat)} {r : Route} {l : List Nat} {s : String} (hl : l ≠ [])
    (hs : " ".intercalate (l.map toString) = s) (hmem : l ∈ L) (h : r.asPath.render = s) :
    ∃ l ∈ L, r.asPath = (l.map AsSet.single).toArray :=
  ⟨l, hmem, render_eq_nums hl (h.trans hs.symm)⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem paths_spec {ρ : Role} {r : Route} (h : Paths ρ r) :
    ∃ l ∈ listsOf ρ, r.asPath = (l.map AsSet.single).toArray := by
  match ρ with
  | .e00 => exact ⟨[], by decide, (AsPath.render_eq_empty_iff _).mp h⟩
  | .a0 => exact mk (l := [4200000200]) (by decide) (by decide) (by decide) h
  | .c 0 => exact mk (l := [4200000100, 4200000200]) (by decide) (by decide) (by decide) h
  | .c 1 => exact mk (l := [4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
  | .c 2 => exact mk (l := [4200000102, 4200000200]) (by decide) (by decide) (by decide) h
  | .c 3 => exact mk (l := [4200000103, 4200000200]) (by decide) (by decide) (by decide) h
  | .c 4 => exact mk (l := [4200000104, 4200000200]) (by decide) (by decide) (by decide) h
  | .c 5 => exact mk (l := [4200000105, 4200000200]) (by decide) (by decide) (by decide) h
  | .e0 =>
    rcases h with h | h | h | h | h | h
    · exact mk (l := [4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200000105, 4200000200]) (by decide) (by decide) (by decide) h
  | .a 0 =>
    rcases h with h | h | h | h | h | h
    · exact mk (l := [4200100000, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100001, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100002, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100003, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100004, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100005, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
  | .a 1 =>
    rcases h with h | h | h | h | h | h
    · exact mk (l := [4200100006, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100007, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100008, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100009, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100010, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100011, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
  | .a 2 =>
    rcases h with h | h | h | h | h | h
    · exact mk (l := [4200100012, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100013, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100014, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100015, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100016, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100017, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
  | .a 3 =>
    rcases h with h | h | h | h | h | h
    · exact mk (l := [4200100018, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100019, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100020, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100021, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100022, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100023, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
  | .a 4 =>
    rcases h with h | h | h | h | h | h
    · exact mk (l := [4200100024, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100025, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100026, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100027, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100028, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100029, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
  | .a 5 =>
    rcases h with h | h | h | h | h | h
    · exact mk (l := [4200100030, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100031, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100032, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100033, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100034, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200100035, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
  | .e 1 =>
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact mk (l := [4200001100, 4200100000, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001100, 4200100001, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001100, 4200100002, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001100, 4200100003, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001100, 4200100004, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001100, 4200100005, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001101, 4200100006, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001101, 4200100007, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001101, 4200100008, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001101, 4200100009, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001101, 4200100010, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001101, 4200100011, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001102, 4200100012, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001102, 4200100013, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001102, 4200100014, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001102, 4200100015, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001102, 4200100016, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001102, 4200100017, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001103, 4200100018, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001103, 4200100019, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001103, 4200100020, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001103, 4200100021, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001103, 4200100022, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001103, 4200100023, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001104, 4200100024, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001104, 4200100025, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001104, 4200100026, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001104, 4200100027, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001104, 4200100028, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001104, 4200100029, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001105, 4200100030, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001105, 4200100031, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001105, 4200100032, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001105, 4200100033, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001105, 4200100034, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200001105, 4200100035, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
  | .e 2 =>
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact mk (l := [4200002100, 4200100000, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002100, 4200100001, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002100, 4200100002, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002100, 4200100003, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002100, 4200100004, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002100, 4200100005, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002101, 4200100006, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002101, 4200100007, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002101, 4200100008, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002101, 4200100009, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002101, 4200100010, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002101, 4200100011, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002102, 4200100012, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002102, 4200100013, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002102, 4200100014, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002102, 4200100015, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002102, 4200100016, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002102, 4200100017, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002103, 4200100018, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002103, 4200100019, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002103, 4200100020, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002103, 4200100021, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002103, 4200100022, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002103, 4200100023, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002104, 4200100024, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002104, 4200100025, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002104, 4200100026, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002104, 4200100027, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002104, 4200100028, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002104, 4200100029, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002105, 4200100030, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002105, 4200100031, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002105, 4200100032, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002105, 4200100033, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002105, 4200100034, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200002105, 4200100035, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
  | .e 3 =>
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact mk (l := [4200003100, 4200100000, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003100, 4200100001, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003100, 4200100002, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003100, 4200100003, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003100, 4200100004, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003100, 4200100005, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003101, 4200100006, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003101, 4200100007, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003101, 4200100008, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003101, 4200100009, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003101, 4200100010, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003101, 4200100011, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003102, 4200100012, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003102, 4200100013, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003102, 4200100014, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003102, 4200100015, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003102, 4200100016, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003102, 4200100017, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003103, 4200100018, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003103, 4200100019, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003103, 4200100020, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003103, 4200100021, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003103, 4200100022, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003103, 4200100023, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003104, 4200100024, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003104, 4200100025, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003104, 4200100026, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003104, 4200100027, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003104, 4200100028, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003104, 4200100029, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003105, 4200100030, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003105, 4200100031, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003105, 4200100032, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003105, 4200100033, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003105, 4200100034, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200003105, 4200100035, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
  | .e 4 =>
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact mk (l := [4200004100, 4200100000, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004100, 4200100001, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004100, 4200100002, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004100, 4200100003, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004100, 4200100004, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004100, 4200100005, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004101, 4200100006, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004101, 4200100007, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004101, 4200100008, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004101, 4200100009, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004101, 4200100010, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004101, 4200100011, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004102, 4200100012, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004102, 4200100013, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004102, 4200100014, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004102, 4200100015, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004102, 4200100016, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004102, 4200100017, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004103, 4200100018, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004103, 4200100019, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004103, 4200100020, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004103, 4200100021, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004103, 4200100022, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004103, 4200100023, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004104, 4200100024, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004104, 4200100025, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004104, 4200100026, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004104, 4200100027, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004104, 4200100028, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004104, 4200100029, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004105, 4200100030, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004105, 4200100031, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004105, 4200100032, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004105, 4200100033, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004105, 4200100034, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200004105, 4200100035, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
  | .e 5 =>
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact mk (l := [4200005100, 4200100000, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005100, 4200100001, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005100, 4200100002, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005100, 4200100003, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005100, 4200100004, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005100, 4200100005, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005101, 4200100006, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005101, 4200100007, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005101, 4200100008, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005101, 4200100009, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005101, 4200100010, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005101, 4200100011, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005102, 4200100012, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005102, 4200100013, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005102, 4200100014, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005102, 4200100015, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005102, 4200100016, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005102, 4200100017, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005103, 4200100018, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005103, 4200100019, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005103, 4200100020, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005103, 4200100021, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005103, 4200100022, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005103, 4200100023, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005104, 4200100024, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005104, 4200100025, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005104, 4200100026, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005104, 4200100027, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005104, 4200100028, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005104, 4200100029, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005105, 4200100030, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005105, 4200100031, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005105, 4200100032, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005105, 4200100033, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005105, 4200100034, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200005105, 4200100035, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
  | .e 6 =>
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact mk (l := [4200006100, 4200100000, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006100, 4200100001, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006100, 4200100002, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006100, 4200100003, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006100, 4200100004, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006100, 4200100005, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006101, 4200100006, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006101, 4200100007, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006101, 4200100008, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006101, 4200100009, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006101, 4200100010, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006101, 4200100011, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006102, 4200100012, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006102, 4200100013, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006102, 4200100014, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006102, 4200100015, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006102, 4200100016, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006102, 4200100017, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006103, 4200100018, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006103, 4200100019, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006103, 4200100020, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006103, 4200100021, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006103, 4200100022, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006103, 4200100023, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006104, 4200100024, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006104, 4200100025, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006104, 4200100026, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006104, 4200100027, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006104, 4200100028, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006104, 4200100029, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006105, 4200100030, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006105, 4200100031, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006105, 4200100032, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006105, 4200100033, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006105, 4200100034, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200006105, 4200100035, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
  | .e 7 =>
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact mk (l := [4200007100, 4200100000, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007100, 4200100001, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007100, 4200100002, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007100, 4200100003, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007100, 4200100004, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007100, 4200100005, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007101, 4200100006, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007101, 4200100007, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007101, 4200100008, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007101, 4200100009, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007101, 4200100010, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007101, 4200100011, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007102, 4200100012, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007102, 4200100013, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007102, 4200100014, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007102, 4200100015, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007102, 4200100016, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007102, 4200100017, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007103, 4200100018, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007103, 4200100019, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007103, 4200100020, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007103, 4200100021, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007103, 4200100022, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007103, 4200100023, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007104, 4200100024, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007104, 4200100025, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007104, 4200100026, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007104, 4200100027, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007104, 4200100028, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007104, 4200100029, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007105, 4200100030, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007105, 4200100031, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007105, 4200100032, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007105, 4200100033, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007105, 4200100034, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200007105, 4200100035, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
  | .e 8 =>
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact mk (l := [4200008100, 4200100000, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008100, 4200100001, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008100, 4200100002, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008100, 4200100003, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008100, 4200100004, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008100, 4200100005, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008101, 4200100006, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008101, 4200100007, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008101, 4200100008, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008101, 4200100009, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008101, 4200100010, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008101, 4200100011, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008102, 4200100012, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008102, 4200100013, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008102, 4200100014, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008102, 4200100015, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008102, 4200100016, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008102, 4200100017, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008103, 4200100018, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008103, 4200100019, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008103, 4200100020, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008103, 4200100021, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008103, 4200100022, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008103, 4200100023, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008104, 4200100024, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008104, 4200100025, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008104, 4200100026, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008104, 4200100027, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008104, 4200100028, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008104, 4200100029, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008105, 4200100030, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008105, 4200100031, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008105, 4200100032, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008105, 4200100033, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008105, 4200100034, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200008105, 4200100035, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
  | .e 9 =>
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact mk (l := [4200009100, 4200100000, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009100, 4200100001, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009100, 4200100002, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009100, 4200100003, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009100, 4200100004, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009100, 4200100005, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009101, 4200100006, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009101, 4200100007, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009101, 4200100008, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009101, 4200100009, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009101, 4200100010, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009101, 4200100011, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009102, 4200100012, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009102, 4200100013, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009102, 4200100014, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009102, 4200100015, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009102, 4200100016, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009102, 4200100017, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009103, 4200100018, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009103, 4200100019, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009103, 4200100020, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009103, 4200100021, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009103, 4200100022, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009103, 4200100023, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009104, 4200100024, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009104, 4200100025, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009104, 4200100026, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009104, 4200100027, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009104, 4200100028, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009104, 4200100029, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009105, 4200100030, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009105, 4200100031, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009105, 4200100032, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009105, 4200100033, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009105, 4200100034, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200009105, 4200100035, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
  | .e 10 =>
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact mk (l := [4200010100, 4200100000, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010100, 4200100001, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010100, 4200100002, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010100, 4200100003, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010100, 4200100004, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010100, 4200100005, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010101, 4200100006, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010101, 4200100007, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010101, 4200100008, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010101, 4200100009, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010101, 4200100010, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010101, 4200100011, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010102, 4200100012, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010102, 4200100013, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010102, 4200100014, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010102, 4200100015, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010102, 4200100016, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010102, 4200100017, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010103, 4200100018, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010103, 4200100019, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010103, 4200100020, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010103, 4200100021, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010103, 4200100022, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010103, 4200100023, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010104, 4200100024, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010104, 4200100025, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010104, 4200100026, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010104, 4200100027, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010104, 4200100028, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010104, 4200100029, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010105, 4200100030, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010105, 4200100031, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010105, 4200100032, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010105, 4200100033, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010105, 4200100034, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200010105, 4200100035, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
  | .e 11 =>
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact mk (l := [4200011100, 4200100000, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011100, 4200100001, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011100, 4200100002, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011100, 4200100003, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011100, 4200100004, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011100, 4200100005, 4200000100, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011101, 4200100006, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011101, 4200100007, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011101, 4200100008, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011101, 4200100009, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011101, 4200100010, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011101, 4200100011, 4200000101, 4200000101, 4200000101, 4200000101, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011102, 4200100012, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011102, 4200100013, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011102, 4200100014, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011102, 4200100015, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011102, 4200100016, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011102, 4200100017, 4200000102, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011103, 4200100018, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011103, 4200100019, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011103, 4200100020, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011103, 4200100021, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011103, 4200100022, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011103, 4200100023, 4200000103, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011104, 4200100024, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011104, 4200100025, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011104, 4200100026, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011104, 4200100027, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011104, 4200100028, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011104, 4200100029, 4200000104, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011105, 4200100030, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011105, 4200100031, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011105, 4200100032, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011105, 4200100033, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011105, 4200100034, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
    · exact mk (l := [4200011105, 4200100035, 4200000105, 4200000200]) (by decide) (by decide) (by decide) h
  | .c (_+6) | .a (_+6) | .e 0 | .e (_+12) | .none => exact h.elim

end FatTree.Guarded.K12.Trial
