import experiments.fattree.runs.trial.NetBase
import experiments.fattree.spec.regions.k4.Model
import experiments.fattree.spec.Properties.External

/-!
# The network with 4 regions: invariants and the checks computed on it
-/

namespace Company.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy LeanBatfish.Reasoning

abbrev N : Network := Company.Regions.K4.network

def tierR (r : Router) : Nat := (tier r.config.hostname).getD 0

/-- The ASes of the routers above level `k`. -/
def upAS (k : Nat) : List Nat :=
  (N.routers.toList.filter fun r => decide (k < tierR r)).flatMap fun r => r.bgpLinks.toList.map (·.session.localAs)

theorem upAS_mono {k k' : Nat} (h : k ≤ k') {a : Nat} (ha : a ∈ upAS k') : a ∈ upAS k := by
  simp only [upAS, List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at ha ⊢
  obtain ⟨r, ⟨hr, hk⟩, hm⟩ := ha
  exact ⟨r, ⟨hr, by omega⟩, hm⟩

def comm (a b : Nat) : Community := .standard (UInt32.ofNat (a * 65536 + b))

/-- The communities the network's policies add. -/
def LNet : List Community := [comm 65000 1, comm 65003 1, comm 65020 0, comm 65020 1, comm 65020 2, comm 65020 100]

def Fany : Facts := ⟨fun _ => none, fun _ => none, fun _ => none⟩

theorem fany_ok (c : Configuration) (ctx : Policy.Context) : FactsOk c Fany ctx :=
  ⟨by simp [Fany], by simp [Fany], by simp [Fany]⟩

/-- Facts on routes that carry `65000:1` and `65003:1`. -/
def knownDown (c : Community) : Option Bool :=
  if c == extTag || c == TrialD.extTag then some true else none

def Fdown (c : Configuration) : Facts :=
  ⟨fun _ => none, fun name => (c.communitySetMatchExprs.find? name).bind (csmVal knownDown), fun _ => none⟩

theorem fdown_ok {c : Configuration} {ctx : Policy.Context} (hc : ctx.config = c)
    (h1 : ctx.original.communities.contains extTag = true)
    (h2 : ctx.original.communities.contains TrialD.extTag = true) : FactsOk c (Fdown c) ctx := by
  refine ⟨by simp [Fdown], ?_, by simp [Fdown]⟩
  intro name b hb
  simp only [Fdown] at hb
  obtain ⟨e, he, hb'⟩ := Option.bind_eq_some_iff.mp hb
  show CommunitySetMatchExpr.eval _ (255 + 1) _ _ = _
  unfold CommunitySetMatchExpr.eval
  simp only [he]
  refine csm_sound _ _ ?_ _ 252 e b hb'
  intro x bx hx
  simp only [knownDown] at hx
  split at hx
  · rename_i hxx
    simp at hx; subst hx
    simp only [Bool.or_eq_true, beq_iff_eq] at hxx
    rcases hxx with rfl | rfl
    · exact h1
    · exact h2
  · cases hx

/-- A route of the prefix at a router of level `lvl`. -/
def GoodR (t lvl : Nat) (y : Route) : Prop :=
  y.communities.contains extTag = true ∧ y.communities.contains Bgp.noExport = false ∧
  y.communities.contains Bgp.noAdvertise = false ∧ y.nonRouting = false ∧ y.generated = false ∧
  y.bgp.isSome = true ∧ (lvl < 3 → y.communities.contains TrialD.extTag = true) ∧
  ∃ pre asns, y.asPath = pathOf pre asns ∧ PreOk pre ∧ AsnsOk asns ∧ OfClassW t asns ∧ (∀ a ∈ pre, a ∈ upAS lvl)

def Inv (t : Nat) (p : Prefix) (i : Fin N.size) (x : RouterState) : Prop :=
  (∀ y ∈ x.bgp, y.network = p → GoodR t (tierR N.routers[i]) y) ∧
  (∀ y ∈ x.bgpBest, y.network = p → GoodR t (tierR N.routers[i]) y) ∧
  (∀ y ∈ x.main, y.network = p → y.isBgpRoute = true)

theorem inv_init (t : Nat) (p : Prefix) (i : Fin N.size) : Inv t p i {} := by
  simp [Inv]

/-! ## Checks -/

def exportPol (k : Router) (s : Bgp.Session) : Option RoutingPolicy := k.config.routingPolicies.find? s.localEnd.af.exportPolicy

def importPol (i : Router) (s : Bgp.Session) : Option RoutingPolicy := s.localEnd.af.importPolicy.bind i.config.routingPolicies.find?

def noAccept (o : EOut) : Bool := o.exT.isNone && o.vT.isNone

/-- What a router and its sessions satisfy, whatever the prefix and class. -/
def routerCheck (i : Nat) (r : Router) : Bool :=
  r.index == i && r.bgp.isSome && r.announcements.isEmpty && r.config.exportBgpFromBgpRib &&
  r.conditionalStatics.isEmpty && r.vrf.generatedRoutes.isEmpty && r.ospf.isNone && r.isis.isNone &&
  !Policy.useOutputAttributesFor r.config &&
  (match r.bgp with
    | some p => p.aggregates.isEmpty && !(Bgp.ribSettings p).multipath
    | none => false) &&
  r.base.all (fun b => ownBlocks.any fun q => q.containsPrefix b.network) &&
  r.externalPeers.all (fun (_, s) => s.isEbgp &&
    match importPol r s with
    | some P => match aCall r.config Fany false LNet policyFuel P false with
      | some ao => accExt ao
      | none => false
    | none => false) &&
  r.bgpLinks.all fun l =>
    match N.routers[l.sender]? with
    | none => false
    | some k =>
      let s := l.session.reverse
      l.session.isEbgp && !s.additionalPaths && s.advertiseInactive &&
      s.localEnd.af.capabilities.sendCommunity && !s.localEnd.af.capabilities.sendExtendedCommunity &&
      s.localEnd.peer.generatedRoutes.isEmpty && k.config.exportBgpFromBgpRib &&
      !Policy.useOutputAttributesFor k.config &&
      tierR k != tierR r && !(upAS (tierR r)).contains l.session.localAs &&
      (match exportPol k s with
        | some P => (aCall k.config Fany true LNet policyFuel P true).isSome &&
            (if tierR r < tierR k then
              (upAS (tierR r)).contains l.session.remoteAs &&
              (tierR k != 3 || match TrialD.aCall k.config Fany false LNet policyFuel P false with
                | some ao => TrialD.accExt ao
                | none => false)
            else
              (match aCall k.config (Fdown k.config) true LNet policyFuel P true with
                | some ao => noAccept ao
                | none => false) ||
              (match importPol r l.session with
                | some Q => match aCall r.config (Fdown r.config) true LNet policyFuel Q true with
                  | some ao => noAccept ao
                  | none => false
                | none => false))
        | none => false) &&
      (match importPol r l.session with
        | some Q => (aCall r.config Fany true LNet policyFuel Q true).isSome
        | none => false)

def netCheck : Bool :=
  N.stepCheck && (List.range N.size).all (fun i => routerCheck i (N.routers[i]!)) &&
  (List.range 4).all (fun k => (upAS k).all fun a => decide (4200000000 ≤ a ∧ a < 4300000000)) &&
  !LNet.contains Bgp.noExport && !LNet.contains Bgp.noAdvertise &&
  (List.range N.size).all (fun i => (N.routers[i]!).externalPeers.isEmpty || tierR (N.routers[i]!) == 3) &&
  classChecks

end Company.Trial
