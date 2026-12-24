import experiments.fattree.runs.trial.Defs

/-!
# The verification conditions, by the SMT solver

* the conditions of the links (`links_ok`), with `link_classes`: the invariant and the direct
  export of main-RIB routes by z3 on classes of links; the deliveries of shortest routes by cvc5
  on each link, the identifiers left concrete (the solver decides them much faster so);
* the redistribution of `edge0_0`'s connected route into BGP (`redist_vc`);
* the selection: a shortest route of an interface beats any other (`dominates`).
-/

namespace FatTree.Plain.K4.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

/-- The links whose conditions are the invariant or the direct export. -/
def tableInv : LinkTable Label := { table with links := table.links.filter (·.label.2.2 != 1) }

/-- The links whose conditions are deliveries, up to distance 3. -/
def tableDel : LinkTable Label :=
  { table with links := table.links.filter fun l => l.label.2.2 == 1 && l.label.1 < 3 }

/-- The links whose conditions are deliveries, from distance 3 to 4. -/
def tableDel4 : LinkTable Label :=
  { table with links := table.links.filter fun l => l.label.2.2 == 1 && 3 ≤ l.label.1 }

link_classes inv_ok : tableInv unfolding [Option.getD_some, tableInv, table, Pre, Post, Err, Iface,
  Own, Conn, Short, Att, shape]

set_option crush.backend "cvc5" in
set_option crush.timeout 300 in
link_classes del_ok : tableDel unfolding [Option.getD_some, tableDel, table, Pre, Post, Err, Iface,
  Own, Conn, Short, Att, shape]

set_option crush.backend "cvc5" in
set_option crush.timeout 300 in
set_option smt.classes.ids false in
link_classes del4_ok : tableDel4 unfolding [Option.getD_some, tableDel4, table, Pre, Post, Err,
  Iface, Own, Conn, Short, Att, shape]

theorem links_ok : ∀ l ∈ table.links, table.Vc l := by
  intro l hl
  by_cases hk : l.label.2.2 = 1
  · by_cases h3 : l.label.1 < 3
    · exact del_ok l (List.mem_filter.mpr ⟨hl, by simp [hk, h3]⟩)
    · exact del4_ok l (List.mem_filter.mpr ⟨hl, by simp [hk]; omega⟩)
  · exact inv_ok l (List.mem_filter.mpr ⟨hl, by simp [hk]⟩)

set_option maxHeartbeats 4000000 in
theorem redist_vc (p : BgpProcess) (x : Route) (hn : x.network = FatTree.dst) (hx : Conn x) :
    Triple (Bgp.redistribute (configAt snapshot 12) p
      (((configAt snapshot 12).routingPolicies.find? "~BGP_REDISTRIBUTION_POLICY:default~").get!)
      .redistribute x)
      True (fun o => ∃ z, o = some z ∧ Own z) (fun _ => False) := by
  obtain ⟨hp, hb, hg⟩ := hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  simp only at hn hp hb hg
  subst hn hp hb hg
  simp only [configAt, snapshot]
  route_vc_prepare [Bgp.redistribute, Bgp.fromMainRib, Own]
  all_goals try (simp at *; done)
  all_goals add_path_facts
  all_goals path_lengths
  all_goals crush

theorem dominates (D : Nat) (h1 : 1 ≤ D) (h4 : D ≤ 4) : Dominates (Iface D) (Short D) := by
  obtain rfl | rfl | rfl | rfl : D = 1 ∨ D = 2 ∨ D = 3 ∨ D = 4 := by omega
  all_goals dominates_vc [Iface, Short, Att, shape, Option.getD_some]

end FatTree.Plain.K4.Sol
