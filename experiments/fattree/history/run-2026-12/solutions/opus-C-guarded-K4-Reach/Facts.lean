import experiments.fattree.runs.trial.Defs

/-!
# Facts about the structure of the network, checked by computation

These checks mention no route a BGP link carries: the size and the indices of the routers,
which processes and features the configurations use, the sessions' settings, the redistribution
policy of `edge0_0`, and the connected and local routes of the interfaces (the routers' `base`
routes, configuration literals): which prefixes they are for and their distances.
-/

namespace FatTree.Guarded.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

/-- The block of the invariant: the destination. -/
def blk (p : Prefix) : Bool := p == dstP

/-- The checks on router `i`. -/
def routerFacts (i : Nat) (r : Router) : Bool :=
  r.index == i && r.ospf.isNone && r.isis.isNone && r.conditionalStatics.isEmpty &&
  r.vrf.generatedRoutes.isEmpty && r.ospfLocal.isEmpty && r.isisLocal1.isEmpty &&
  r.isisLocal2.isEmpty && r.ospfLinks.isEmpty && r.isisLinks.isEmpty &&
  r.announcements.isEmpty && r.externalPeers.isEmpty &&
  r.config.keepsAdmin && r.config.exportBgpFromBgpRib &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.bgpLinks.all (fun l => !l.session.reverse.additionalPaths &&
    l.session.reverse.localEnd.peer.generatedRoutes.isEmpty && decide (l.sender < 20) &&
    decide (l.sender ≠ i) &&
    decide (1 ≤ Bgp.adminCost l.session.localEnd.process (learnedProto l.session)) &&
    r.base.any fun c => c.network == Prefix.make l.session.remoteIp ⟨31, by decide⟩ &&
      c.admin == 0 && c.metric == 0 && !c.nonRouting) &&
  r.base.all (fun c => !c.nonForwarding) &&
  r.base.all (fun c => !blk c.network ||
    (i == 12 && c.bgp.isNone && !c.generated && c.protocol == .connected)) &&
  (i != 12 || r.base.any fun c => c.network == dstP && c.admin == 0 && c.metric == 0 &&
    !c.nonRouting)

theorem size_eq : network.size = 20 := by native_decide

theorem routerFacts_all : ∀ i : Fin network.size, routerFacts i network.routers[i] = true := by
  native_decide

theorem stepCheck : network.stepCheck = true := by native_decide

/-- The redistribution of `edge0_0`: its network statements. -/
def redistName : String := "~BGP_REDISTRIBUTION_POLICY:default~"

theorem config12 : network.routers[12]!.config = snapshot.configs[12]! := by
  have hlt : 12 < network.size := by rw [size_eq]; decide
  have hj : 12 < snapshot.configs.size := by native_decide
  have hmem := config_mem_of_ofSnapshot snapshot (m := fun _ => true) ⟨12, hlt⟩
  have hu : uniqueHost snapshot snapshot.configs[12]!.hostname = true := by native_decide
  have hn : network.routers[12]!.config.hostname = snapshot.configs[12]!.hostname := by
    native_decide
  rw [getElem!_pos network.routers 12 hlt, getElem!_pos snapshot.configs 12 hj] at hn ⊢
  rw [getElem!_pos snapshot.configs 12 hj] at hu
  exact config_eq_of_hostname snapshot hmem hj hu hn

theorem origination12 : (match network.routers[12]!.bgp with
    | some p => decide (bgpOrigination network.routers[12]!.config p =
        [(some redistName, .redistribute), (none, .network)])
    | none => false) = true := by native_decide

end FatTree.Guarded.K4.Proof

namespace FatTree.Guarded.K4.Proof

open LeanBatfish

theorem redistPolicy_some :
    (NameMap.find? (snapshot.configs[12]!).routingPolicies redistName).isSome = true := by
  native_decide

end FatTree.Guarded.K4.Proof
