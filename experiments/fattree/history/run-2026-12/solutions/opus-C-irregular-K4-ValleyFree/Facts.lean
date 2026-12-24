import experiments.fattree.runs.trial.Tables
import experiments.fattree.runs.trial.Decode
import LeanBatfishLib.Smt.Bridge
import LeanBatfishLib.Lemmas.Model.StepOk

/-!
# Facts about the network checked by computation

Facts about the topology and the configurations, with no route of the BGP links in them:
the indices of the routers, their sessions, the processes they run, their base routes (the
connected subnets), and that the configurations of the built network are the snapshot's.
-/

namespace FatTree.Irregular.K4.Trial

open LeanBatfish LeanBatfish.Model

abbrev N : Network := FatTree.Irregular.K4.network

/-- The block: the destination. -/
def blk (p : Prefix) : Bool := p == FatTree.dst

theorem inBlock_iff {r : Route} : InBlock blk r ↔ r.network = FatTree.dst := by
  simp [InBlock, blk]

theorem size_eq : N.size = 20 := by native_decide

theorem index_eq : ∀ i : Fin N.size, N.routers[i].index = i.val := by native_decide

theorem index_eq' (i : Fin N.size) : N.routers[i.val].index = i.val := index_eq i

theorem step_check : N.stepCheck = true := by native_decide
/-! The parts of an update that do not touch the destination, router by router. -/

theorem f_statics : ∀ i : Fin N.size,
    N.routers[i].conditionalStatics.all (outsideB blk ·.network) = true := by native_decide
theorem f_generated : ∀ i : Fin N.size,
    N.routers[i].vrf.generatedRoutes.all (outsideB blk ·.network) = true := by native_decide
theorem f_ospfLocal : ∀ i : Fin N.size,
    N.routers[i].ospfLocal.all (outsideB blk ·.network) = true := by native_decide
theorem f_isisLocal1 : ∀ i : Fin N.size,
    N.routers[i].isisLocal1.all (outsideB blk ·.network) = true := by native_decide
theorem f_isisLocal2 : ∀ i : Fin N.size,
    N.routers[i].isisLocal2.all (outsideB blk ·.network) = true := by native_decide
theorem f_announcements : ∀ i : Fin N.size,
    N.routers[i].announcements.all (outsideB blk ·.network) = true := by native_decide
theorem f_ospf : ∀ i : Fin N.size, N.routers[i].ospf = none := by native_decide
theorem f_isis : ∀ i : Fin N.size, N.routers[i].isis = none := by native_decide
theorem f_external : ∀ i : Fin N.size, N.routers[i].externalPeers = #[] := by native_decide
theorem f_fromRib : ∀ i : Fin N.size, N.routers[i].config.exportBgpFromBgpRib = true := by
  native_decide
theorem f_bgp : ∀ i : Fin N.size, (N.routers[i].bgp.map fun p =>
    p.aggregates.all (outsideB blk ·.network) && !(Bgp.ribSettings p).multipath) = some true := by
  native_decide
theorem f_links : ∀ i : Fin N.size, N.routers[i].bgpLinks.all (fun l =>
    decide (l.sender < N.size) && !l.session.reverse.additionalPaths && !l.session.additionalPaths &&
      l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB blk ·.network)) = true := by
  native_decide
theorem f_base : ∀ i : Fin N.size, N.routers[i].base.all (fun y =>
    outsideB blk y.network || (i.val == 12 && !y.generated && y.bgp.isNone)) = true := by
  native_decide



/-- The connected subnet of each session, a forwarding base route of the best preference. -/
def connFacts (i : Fin N.size) : Bool :=
  N.routers[i].bgpLinks.all fun l => N.routers[i].base.any fun c =>
    c.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ && c.admin == 0 && c.metric == 0 &&
      !c.nonRouting && !c.nonForwarding

theorem connFacts_ok : ∀ i : Fin N.size, connFacts i = true := by native_decide

/-- `edge0_0`'s connected route for the destination. -/
def origFact (i : Fin N.size) : Bool :=
  N.routers[i].base.any fun c =>
    c.network == FatTree.dst && c.admin == 0 && c.metric == 0 && !c.nonRouting && c.bgp.isNone &&
      !c.generated && c.protocol == .connected

theorem origFact_ok : ∀ i : Fin N.size, i.val = 12 → origFact i = true := by native_decide

/-- `edge0_0`'s `network` statements go through the default redistribution policy. -/
def bgp12Fact (i : Fin N.size) : Bool :=
  match N.routers[i].bgp with
  | some p => p.redistributionPolicy == some redistName && p.independentNetworkPolicy == none
  | none => false

theorem bgp12Fact_ok : ∀ i : Fin N.size, i.val = 12 → bgp12Fact i = true := by native_decide

theorem pol12_ok : ∀ i : Fin N.size, i.val = 12 →
    (N.routers[i].config.routingPolicies.find? redistName).isSome = true := by native_decide

/-- The sessions of the CB-graph's edges. -/
theorem tree_links : ∀ v : Fin N.size, ∀ u : Fin N.size, (u.val, v.val) ∈ tree →
    (N.routers[v].bgpLinks.any fun l => l.sender == u.val) = true := by native_decide

theorem tree_not12 : ∀ e ∈ tree, e.2 ≠ 12 := by decide

/-! ## The configurations of the network are the snapshot's -/

theorem hostname_facts : ∀ i : Fin N.size,
    uniqueHost FatTree.Irregular.K4.snapshot
        (FatTree.Irregular.K4.snapshot.configs[i.val]!).hostname = true ∧
      N.routers[i].config.hostname = (FatTree.Irregular.K4.snapshot.configs[i.val]!).hostname := by
  native_decide

theorem configs_size : FatTree.Irregular.K4.snapshot.configs.size = N.size := by native_decide

theorem cfg_eq (i : Fin N.size) :
    N.routers[i].config = Staged.configAt FatTree.Irregular.K4.snapshot i.val := by
  have hj : i.val < FatTree.Irregular.K4.snapshot.configs.size := by rw [configs_size]; exact i.isLt
  have hget : FatTree.Irregular.K4.snapshot.configs[i.val]! =
      FatTree.Irregular.K4.snapshot.configs[i.val] := getElem!_pos FatTree.Irregular.K4.snapshot.configs i.val hj
  rw [Staged.configAt_eq, hget]
  obtain ⟨hu, hn⟩ := hostname_facts i
  rw [hget] at hu hn
  exact config_eq_of_hostname _ (config_mem_of_ofSnapshot _ i) hj hu hn

/-- What an update reads of router `k`. -/
theorem states_eq (Y : Fin N.size → RouterState) (i : Fin N.size) : N.states Y i.val = Y i := by
  simp [Network.states]

end FatTree.Irregular.K4.Trial
