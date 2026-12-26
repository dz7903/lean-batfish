import Crush.Frontend.Tactic
import experiments.fattree.spec.exits.k40.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Cb
import experiments.fattree.runs.trial.Step
import experiments.fattree.runs.trial.VcAll
import experiments.fattree.runs.trial.VcDel
import experiments.fattree.runs.trial.Root
import experiments.fattree.runs.trial.Edge

/-!
# `external_route_despite_failures` for the fat tree with 40 pods — INCOMPLETE

The conclusion is taken from the CB-graph theorem `SystemCBGraph.eventuallyStableExcept`.
Proved: the connectivity of the targets despite failed links and missing announcements
(`connected_targets`), the requirement from the invariant and the targets (`requirement_of`),
and that updates keep the invariant (`inv_update_of`) from the link conditions proved by the
solver (`VcAll`) and the condition on the WAN import at the cores.

NOT PROVED (`sorry`, see `NOTES.md`): the two conditions on the cores' import of the WAN
announcement, `wan_import_fits` (what is imported fits the core interface) and `wan_accepts`
(an announcement in good order is imported). Everything else is proved: the roots and edges
of the CB-graph (`root_update_of`, `edge_update_of`) from the delivery table (`VcDel`).
-/

namespace FatTree.Exits.K40

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory IndexedCBGraph Trial

/-- NOT PROVED. The cores' import of what the WAN announces in good order fits their interface.
Plan: `Staged.import_sound` with the cores' common import residual (checked by computation), its
condition by the solver; the AS-path regex of the core interface from `InOrder` needs a lemma
about renderings of paths of small AS numbers. -/
theorem wan_import_fits {p : Prefix} {S : List Nat} :
    ∀ v : Fin network.size, ∀ ip s, (ip, s) ∈ (R v).externalPeers → ∀ x, Menu S ip x →
      InBlock (block p) x → FitsOptP (block p) (P S v.val) (Bgp.importRoute (R v).config s x) :=
  sorry

/-- NOT PROVED. The cores' import accepts an announcement of `p` in good order, with the WAN
neighbor's address as next hop. Same plan and gaps as `wan_import_fits` (the FABRIC prefix-list
test on the symbolic prefix must meet `External p`). -/
theorem wan_accepts {p : Prefix} {S : List Nat} :
    ∀ c : Fin network.size, ∀ ip s, (ip, s) ∈ (R c).externalPeers → ∀ a, Menu S ip a →
      a.network = p → ∃ z, Bgp.importRoute (R c).config s a = .ok (some z) ∧ z.nextHop = .ip ip :=
  sorry

/-- The CB-graph of the network for the prefix `p`, the tenants `S` and the cores `W` without
announcement. -/
def graph (p : Prefix) (hp : External p) (S : List Nat) (W : List (Fin network.size)) :
    SystemCBGraph network.system (Announced network p S W) Nat ({} : RouterState) where
  Inv := Inv p S
  Q := Qc p
  roots := roots W
  edges := edgesN (norm S)
  edge_ne := edgesN_ne
  inv_empty _ := ⟨keepsBlockP_empty, by simp [AllFwd, RouterState.routes, Every]⟩
  inv_update v Y x hadm hY := inv_update_of hp keep_all up_all wan_import_fits v Y x hadm hY
  root_update r hr Y x hadm hY hown := root_update_of hp
    (fun v Y x hadm hY => inv_update_of hp keep_all up_all wan_import_fits v Y x hadm hY)
    wan_accepts r hr Y x hadm hY hown
  edge_update e he Y x hadm hY hsrc hown := edge_update_of hp deliver_all
    (fun v Y x hadm hY => inv_update_of hp keep_all up_all wan_import_fits v Y x hadm hY)
    e he Y x hadm hY hsrc hown

theorem external_route_despite_failures (p : Prefix) (hp : External p) (S : List Nat)
    (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) (hne : S ≠ []) (h2 : S.length ≤ 2)
    (F : List (Fin network.size × Fin network.size)) (hF : ∀ l ∈ F, Link network l.1 l.2)
    (W : List (Fin network.size)) (hk : F.length + W.length ≤ 7) :
    network.system.EventuallyStableExcept (bothWays network F) (Announced network p S W)
      network.init (External.Requirement network p S) := by
  have h1 : ∀ v, (graph p hp S W).Inv v (network.init v) := fun v => (graph p hp S W).inv_empty v
  have h2 := connected_targets (S := S) (W := W) (norm_mem hS hne h2) hF hk
  have h3 : ∀ Y : Fin network.size → RouterState, (∀ v, (graph p hp S W).Inv v (Y v)) →
      (∀ f ∈ targets, (graph p hp S W).Q f.1 f.2 (Y f.1)) → External.Requirement network p S Y :=
    fun Y hY hQ => requirement_of Y hY hQ
  have hconn : ∀ f ∈ targets, Connected (avoiding Root.links (bothWays network F) (graph p hp S W).roots)
      (avoiding Edge.links (bothWays network F) (graph p hp S W).edges) f.1 f.2 := by
    simp only [graph]
    exact h2
  haveI : DecidableEq network.system.State := inferInstanceAs (DecidableEq RouterState)
  exact SystemCBGraph.eventuallyStableExcept
    (graph p hp S W) h1 (bothWays network F) targets hconn _ h3

end FatTree.Exits.K40
