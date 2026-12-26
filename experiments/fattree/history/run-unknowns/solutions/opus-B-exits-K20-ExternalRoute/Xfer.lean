import LeanBatfishLib
import experiments.fattree.runs.trial.Sim

/-!
# Routes that agree on the observed communities move alike

From `sim_all`: a policy of the fragment accepts two related routes alike and gives related
outputs (`process_rel`); so do the export of a BGP route over an eBGP session and its import
(`exportRoute_rel`, `importRoute_rel`).
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Policy

variable {M : List Community} {Q : AsPath → AsPath → Prop}

/-- Two results of a step that may produce a route agree. -/
def OptRel (M : List Community) (Q : AsPath → AsPath → Prop) : EvalM (Option Route) → EvalM (Option Route) → Prop
  | .ok (some a), .ok (some b) => RRel M Q a b
  | .ok none, .ok none => True
  | .error _, .error _ => True
  | _, _ => False

/-- The policies of a configuration's BGP sessions are in the fragment. -/
def polOk (M : List Community) (cfg : Configuration) (name : String) : Bool :=
  match cfg.routingPolicies.find? name with
  | some p => p.statements.all (okS M cfg 16)
  | none => false

theorem srel_init {o1 o2 : Route} (h : RRel M Q o1 o2) :
    SRel M Q ({ output := o1 } : State) { output := o2 } :=
  ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem process_rel {cfg : Configuration} {c1 c2 : Context} (hc : CRel M cfg c1 c2)
    {pol : RoutingPolicy} (hok : ∀ st ∈ pol.statements, okS M cfg 16 st = true)
    {o1 o2 : Route} (ho : RRel M Q o1 o2) :
    match process c1 pol o1, process c2 pol o2 with
    | .ok a, .ok b => a.accepted = b.accepted ∧ RRel M Q a.output b.output
    | .error _, .error _ => True
    | _, _ => False := by
  have h := (sim_all (M := M) (Q := Q) cfg policyFuel 16).2.1 pol hok c1 c2 _ _ hc (srel_init ho)
  unfold process
  simp only [StateT.run, ReaderT.run]
  revert h
  cases callPolicy policyFuel pol c1 { output := o1 } with
  | error e =>
    cases callPolicy policyFuel pol c2 { output := o2 } with
    | error e' => intro _; trivial
    | ok q => intro h; cases h
  | ok p =>
    cases callPolicy policyFuel pol c2 { output := o2 } with
    | error e' => intro h; cases h
    | ok q =>
      obtain ⟨r1, t1⟩ := p
      obtain ⟨r2, t2⟩ := q
      intro h
      obtain ⟨rfl, ht⟩ := h
      exact ⟨by simp [ht.sup], ht.out⟩

theorem preExport_rel (s : Bgp.Session) (hebgp : s.isEbgp = true)
    (hmode : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hna : Bgp.noAdvertise ∈ M) (hne : Bgp.noExport ∈ M)
    {r1 r2 : Route} {a1 a2 : BgpAttrs} (h1 : r1.bgp = some a1) (h2 : r2.bgp = some a2)
    (hc : CommEq M r1.communities r2.communities) (hg : r1.generated = r2.generated) :
    match Bgp.preExport s r1, Bgp.preExport s r2 with
    | some p1, some p2 => RRel M (fun x y => x = a1.asPath ∧ y = a2.asPath) p1 p2
    | none, none => True
    | _, _ => False := by
  have hc1 : r1.communities = a1.communities := by simp [Route.communities, h1]
  have hc2 : r2.communities = a2.communities := by simp [Route.communities, h2]
  have hA := hc _ hna
  have hE := hc _ hne
  rw [hc1, hc2] at hA hE
  unfold Bgp.preExport
  simp only [h1, h2, hebgp, hmode, Bgp.allowAsPathOut, Bgp.preExport.reflectedClusterList]
  simp [hA, hE, bind, Option.bind, guard, failure]
  cases ha : a2.communities.contains Bgp.noAdvertise <;>
    cases he : a2.communities.contains Bgp.noExport <;> simp only [Bool.true_eq_false, ite_false, ite_true, Bool.false_eq_true]
  refine ⟨rfl, ?_, rfl, hg, rfl, ⟨rfl, rfl⟩⟩
  intro c hcM
  have := hc c hcM
  rw [hc1, hc2] at this
  simpa [Route.communities] using this

theorem contains_filter (cs : CommunitySet) (p : Community → Bool) (c : Community) :
    (cs.filter p).contains c = (cs.contains c && p c) := by
  unfold CommunitySet.filter CommunitySet.contains
  cases h : p c
  · rw [Bool.and_false, Bool.eq_false_iff]
    intro hm
    rw [Array.contains_iff_mem, Array.mem_filter] at hm
    rw [hm.2] at h; cases h
  · rw [Bool.and_true]
    cases h2 : cs.toArray.contains c
    · rw [Bool.eq_false_iff]
      intro hm
      rw [Array.contains_iff_mem, Array.mem_filter] at hm
      rw [Array.contains_iff_mem.mpr hm.1] at h2; cases h2
    · rw [Array.contains_iff_mem, Array.mem_filter]
      exact ⟨Array.contains_iff_mem.mp h2, h⟩

theorem commEq_filter {a b : CommunitySet} (h : CommEq M a b) (p : Community → Bool) :
    CommEq M (a.filter p) (b.filter p) := by
  intro c hc
  rw [contains_filter, contains_filter, h c hc]

/-- What an eBGP export does to related AS paths: prepend the sender's AS. -/
def Prepended (Q : AsPath → AsPath → Prop) (asn : Nat) (x y : AsPath) : Prop :=
  ∃ x0 y0, Q x0 y0 ∧ x = #[AsSet.single asn] ++ x0 ∧ y = #[AsSet.single asn] ++ y0

theorem asPath_getD (o : Route) : (o.bgp.getD {}).asPath = o.asPath := by
  cases h : o.bgp <;> simp [Route.asPath, h] <;> rfl

theorem postExport_rel (s : Bgp.Session) (hebgp : s.isEbgp = true) (nh1 nh2 : Option Ip)
    {o1 o2 : Route} (h : RRel M Q o1 o2) :
    RRel M (Prepended Q s.localAs) (Bgp.postExport s nh1 o1) (Bgp.postExport s nh2 o2) := by
  obtain ⟨hb, hc, hn, hg, hr, hap⟩ := h
  have hnip : o1.nextHopIp? = o2.nextHopIp? := by simp [Route.nextHopIp?, hn]
  refine ⟨by simp [Bgp.postExport], ?_, ?_, by simp [Bgp.postExport, hg],
    by simp [Bgp.postExport, hr], ?_⟩
  · have hc' : CommEq M (o1.bgp.getD {}).communities (o2.bgp.getD {}).communities := by
      intro c hcM
      have := hc c hcM
      cases h1 : o1.bgp <;> cases h2 : o2.bgp <;> simp_all [Route.communities]
    simp only [Bgp.postExport, hebgp, Bgp.dropNonTransitive, ite_true]
    have hcomm : ∀ (x : CommunitySet) (y : CommunitySet), CommEq M x y → CommEq M
        (Route.communities { o1 with bgp := some { (o1.bgp.getD {}) with communities := x } })
        (Route.communities { o2 with bgp := some { (o2.bgp.getD {}) with communities := y } }) := by
      intro x y hxy
      simpa [Route.communities] using hxy
    apply hcomm
    apply commEq_filter
    split
    · split
      · exact commEq_filter hc' _
      · intro c _; rfl
    · split
      · exact commEq_filter hc' _
      · exact hc'
  · simp only [Bgp.postExport, hnip, hn, hebgp, ite_true]
  · refine ⟨o1.asPath, o2.asPath, hap, ?_, ?_⟩ <;>
      simp [Bgp.postExport, hebgp, Route.asPath, asPath_getD]

/-- The context of a session policy, in two runs on related routes. -/
theorem crel_policyContext {cfg : Configuration} (huo : useOutputAttributesFor cfg = false)
    (s : Bgp.Session) (dir : Direction) {r1 r2 : Route}
    (hc : CommEq M r1.communities r2.communities)
    (hnet : ∀ name l, cfg.routeFilterLists.find? name = some l →
      l.permits r1.network = l.permits r2.network) :
    CRel M cfg (Bgp.policyContext cfg s dir r1) (Bgp.policyContext cfg s dir r2) :=
  ⟨rfl, rfl, rfl, huo, huo, rfl, rfl, rfl, hc, hnet⟩

theorem exportRoute_rel {cfg : Configuration} (huo : useOutputAttributesFor cfg = false)
    (s : Bgp.Session) (hebgp : s.isEbgp = true)
    (hmode : s.localEnd.af.capabilities.allowRemoteAsOut = .always)
    (hna : Bgp.noAdvertise ∈ M) (hne : Bgp.noExport ∈ M)
    (hpol : polOk M cfg s.localEnd.af.exportPolicy = true)
    {r1 r2 : Route} {a1 a2 : BgpAttrs} (h1 : r1.bgp = some a1) (h2 : r2.bgp = some a2)
    (hc : CommEq M r1.communities r2.communities) (hg : r1.generated = r2.generated)
    (hnet : ∀ name l, cfg.routeFilterLists.find? name = some l →
      l.permits r1.network = l.permits r2.network) :
    OptRel M (Prepended (fun x y => x = a1.asPath ∧ y = a2.asPath) s.localAs)
      (Bgp.exportRoute cfg s r1) (Bgp.exportRoute cfg s r2) := by
  have hpre := preExport_rel s hebgp hmode hna hne h1 h2 hc hg
  unfold Bgp.exportRoute
  revert hpre
  cases Bgp.preExport s r1 with
  | none =>
    cases Bgp.preExport s r2 with
    | none => intro _; trivial
    | some _ => intro h; cases h
  | some p1 =>
    cases Bgp.preExport s r2 with
    | none => intro h; cases h
    | some p2 =>
      intro hp
      simp only []
      unfold polOk at hpol
      split at hpol
      · rename_i pol hfind
        simp only [hfind]
        simp only [Array.all_eq_true'] at hpol
        have hproc := process_rel (crel_policyContext huo s .out hc hnet) hpol hp
        revert hproc
        cases process (Bgp.policyContext cfg s .out r1) pol p1 with
        | error e =>
          cases process (Bgp.policyContext cfg s .out r2) pol p2 with
          | error _ => intro _; trivial
          | ok _ => intro h; cases h
        | ok o1 =>
          cases process (Bgp.policyContext cfg s .out r2) pol p2 with
          | error _ => intro h; cases h
          | ok o2 =>
            intro ⟨hacc, ho⟩
            simp only [bind, Except.bind, hacc]
            split
            · trivial
            · exact postExport_rel s hebgp _ _ ho
      · cases hpol

/-- The import policy of a session is in the fragment, if it has one. -/
def impOk (M : List Community) (cfg : Configuration) (s : Bgp.Session) : Bool :=
  match s.localEnd.af.importPolicy.bind cfg.routingPolicies.find? with
  | some p => p.statements.all (okS M cfg 16)
  | none => true

theorem optRel_of_process {c1 c2 : Context} {pol : RoutingPolicy} {b1 b2 : Route}
    (h : match process c1 pol b1, process c2 pol b2 with
      | .ok a, .ok b => a.accepted = b.accepted ∧ RRel M Q a.output b.output
      | .error _, .error _ => True
      | _, _ => False) :
    OptRel M Q (do let o ← process c1 pol b1; return if o.accepted then some o.output else none)
      (do let o ← process c2 pol b2; return if o.accepted then some o.output else none) := by
  revert h
  cases process c1 pol b1 with
  | error _ =>
    cases process c2 pol b2 with
    | error _ => intro _; trivial
    | ok _ => intro h; cases h
  | ok o1 =>
    cases process c2 pol b2 with
    | error _ => intro h; cases h
    | ok o2 =>
      intro ⟨hacc, ho⟩
      simp only [bind, Except.bind, pure, Except.pure, hacc]
      split
      · exact ho
      · trivial

theorem importRoute_rel {cfg : Configuration} (huo : useOutputAttributesFor cfg = false)
    (s : Bgp.Session) (hpol : impOk M cfg s = true)
    {e1 e2 : Route} (he : RRel M Q e1 e2)
    (hloop : Bgp.AsPath.containsAs e1.asPath s.localAs = Bgp.AsPath.containsAs e2.asPath s.localAs)
    (hnet : ∀ name l, cfg.routeFilterLists.find? name = some l →
      l.permits e1.network = l.permits e2.network) :
    OptRel M Q (Bgp.importRoute cfg s e1) (Bgp.importRoute cfg s e2) := by
  obtain ⟨hb, hc, hn, hg, hr, hap⟩ := he
  have hnip : e1.nextHopIp? = e2.nextHopIp? := by simp [Route.nextHopIp?, hn]
  unfold Bgp.importRoute
  cases h1 : e1.bgp with
  | none =>
    cases h2 : e2.bgp with
    | none => trivial
    | some _ => rw [h1, h2] at hb; cases hb
  | some a1 =>
    cases h2 : e2.bgp with
    | none => rw [h1, h2] at hb; cases hb
    | some a2 =>
      simp only [Route.asPath, h1, h2, Option.map_some, Option.getD_some] at hloop
      simp only [hloop, hnip]
      split
      · trivial
      · split
        · have hcm : ∀ c ∈ M, a1.communities.contains c = a2.communities.contains c := by
            intro c hcM
            have := hc c hcM
            simpa [Route.communities, h1, h2] using this
          have hap' : Q a1.asPath a2.asPath := by simpa [Route.asPath, h1, h2] using hap
          unfold impOk at hpol
          split
          · exact ⟨rfl, hcm, rfl, hg, hr, hap'⟩
          · rename_i pol hfind
            rw [hfind] at hpol
            simp only [Array.all_eq_true'] at hpol
            exact optRel_of_process (process_rel (crel_policyContext huo s .in hc hnet) hpol
              ⟨rfl, hcm, rfl, hg, hr, hap'⟩)
        · trivial

end FatTree.Trial
