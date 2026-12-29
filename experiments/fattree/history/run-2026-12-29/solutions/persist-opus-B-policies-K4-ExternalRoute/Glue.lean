import experiments.fattree.runs.trial.Net
import experiments.fattree.runs.trial.AbsSound
import experiments.fattree.runs.trial.Comm

/-!
# From the abstract evaluation to exports, imports and links
-/

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy Company

theorem strip_eq {a b : Route} (h : strip a = strip b) :
    a.network = b.network ∧ a.asPath = b.asPath ∧ a.nextHop = b.nextHop ∧ a.nonRouting = b.nonRouting ∧
      a.generated = b.generated ∧ a.bgp.isSome = b.bgp.isSome ∧ a.protocol = b.protocol := by
  have e1 := congrArg Route.network h
  have e3 := congrArg Route.nextHop h
  have e4 := congrArg Route.nonRouting h
  have e5 := congrArg Route.generated h
  have e7 := congrArg Route.protocol h
  have e6 := congrArg (fun r => r.bgp.map (·.asPath)) h
  have e8 := congrArg (fun r => r.bgp.isSome) h
  simp only [strip] at e1 e3 e4 e5 e6 e7 e8
  refine ⟨e1, ?_, e3, e4, e5, by simpa using e8, e7⟩
  simp only [Route.asPath]
  cases ha : a.bgp <;> cases hb : b.bgp <;> simp_all

/-- Running a policy that the abstract evaluator analyzes. -/
theorem process_of {V : Val} {c : Configuration} {pol : RoutingPolicy} {outs : List Out}
    (h : K4.acall V c pol = some outs) {ctx : Context} (hc : Cons V c ctx) {o0 : Route}
    (hb : o0.bgp.isSome = true) :
    ∃ r a s1, (r, a) ∈ outs ∧ Policy.process ctx pol o0 = .ok { accepted := r.value, output := s1.output } ∧
      Rel ctx.original { output := o0 } s1 a := by
  have hp : Plain ({ output := o0 } : State) := ⟨rfl, rfl, rfl, rfl, hb⟩
  obtain ⟨name, ⟨stmts⟩⟩ := pol
  obtain ⟨r, s1, a, hm, he, hrel⟩ :=
    seqCall_ok (sound_le V c 255 255 (Nat.le_refl _)).1 name stmts outs h ctx _ hc hp
  refine ⟨r, a, s1, hm, ?_, hrel⟩
  have hs : s1.suppressed = none := by rw [rel_out hrel]
  unfold Policy.process
  rw [show policyFuel = 255 + 1 from rfl]
  show (do let (r, s) ← callPolicy (255 + 1) ⟨name, ⟨stmts⟩⟩ ctx ({ output := o0 } : State)
           pure ({ accepted := r.value && s.suppressed != some true, output := s.output } : Outcome)) = _
  rw [he]
  show (Except.ok ({ accepted := r.value && s1.suppressed != some true, output := s1.output } : Outcome) : EvalM Outcome) = _
  rw [hs]; simp

theorem contains_append (a b : Array Community) (c : Community) :
    (a ++ b).contains c = (a.contains c || b.contains c) := by
  rw [Bool.eq_iff_iff, Array.contains_iff_mem, Bool.or_eq_true, Array.contains_iff_mem,
    Array.contains_iff_mem, Array.mem_append]

/-- What is known of the communities after a policy, from what was known before. -/
theorem comm_after {o out0 out : Route} {a : Added} (h : commsAfter o out0 a = out.communities)
    (h0 : out0.communities = o.communities) {K : Community → Option Bool}
    (hK : ∀ c b, K c = some b → o.communities.contains c = b) :
    ∀ c b, K4.addedKnow K a c = some b → out.communities.contains c = b := by
  intro c b hc
  cases a with
  | none => simp only [commsAfter] at h; rw [← h, h0]; exact hK c b hc
  | some L =>
    simp only [commsAfter, addC] at h
    rw [← h]
    simp only [K4.addedKnow] at hc
    have e : (CommunitySet.ofArray (#[] ++ o.communities.toArray ++ (CommunitySet.ofArray L).toArray)).contains c =
        (o.communities.contains c || L.contains c) := by
      rw [mem_ofArray, contains_append, contains_append]
      have := mem_ofArray L c
      simp only [CommunitySet.contains] at this ⊢
      rw [this]; simp
    rw [e]
    split at hc
    · rename_i hL; simp at hc; subst hc; rw [hL]; simp
    · rename_i hL; simp only [Bool.not_eq_true] at hL; rw [hL, hK c b hc]; simp

end Trial

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy Company K4

/-- **The interface** of router `i`: the routes it may hold for the prefix. -/
def PI (p : Prefix) (t s0 : Nat) (i : Nat) (r : Route) : Prop :=
  r.network = p ∧ r.isBgpRoute = true ∧ r.nonRouting = false ∧
  (∀ c b, commK (decide (tierOf i < 3)) s0 c = some b → r.communities.contains c = b) ∧
  ∃ pre asns, r.asPath = ((pre ++ 64500 :: asns).map AsSet.single).toArray ∧ (∀ a ∈ pre, a ∈ aboveL i) ∧
    (∀ a ∈ asns, 0 < a ∧ a < 4200000000) ∧ ClassOk t asns

theorem key_std {c : Community} {b : Bool} {down : Bool} {s0 : Nat} (h : commK down s0 c = some b) :
    c.isStandard = true ∧ c.isTransitive = true := by
  unfold commK at h
  repeat (split at h; (rename_i e; simp at e; subst e; exact ⟨rfl, rfl⟩))
  cases h

theorem filter_contains {cs : CommunitySet} {f : Community → Bool} {c : Community} (hf : f c = true) :
    (cs.filter f).contains c = cs.contains c := by
  simp only [CommunitySet.filter, CommunitySet.contains]
  rw [Bool.eq_iff_iff, Array.contains_iff_mem, Array.contains_iff_mem, Array.mem_filter]
  simp [hf]

/-- The communities a session sends. -/
theorem postExport_contains {s : Bgp.Session} (hs : s.localEnd.af.capabilities.sendCommunity = true)
    (nh : Option Ip) (out : Route) {c : Community} (hc : c.isStandard = true ∧ c.isTransitive = true) :
    (Bgp.postExport s nh out).communities.contains c = out.communities.contains c := by
  simp only [Bgp.postExport, Route.communities, hs, Bool.not_true, Bool.false_eq_true, ite_false]
  cases hb : out.bgp with
  | none =>
    simp only [Option.getD_none, Option.map_some]
    split <;> split <;> simp [Bgp.dropNonTransitive, CommunitySet.filter, CommunitySet.contains] <;> rfl
  | some b =>
    simp only [Option.getD_some, Option.map_some]
    split <;> split <;>
      simp only [Option.getD_some, Bgp.dropNonTransitive, filter_contains hc.1, filter_contains hc.2]

theorem preExport_eq {s : Bgp.Session} (he : s.isEbgp = true)
    (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always) {r : Route} {attrs : BgpAttrs}
    (hb : r.bgp = some attrs) (hna : attrs.communities.contains Bgp.noAdvertise = false)
    (hne : attrs.communities.contains Bgp.noExport = false) :
    ∃ pre, Bgp.preExport s r = some pre ∧ pre.network = r.network ∧ pre.asPath = r.asPath ∧
      pre.nextHop = .discard ∧ pre.nonRouting = false ∧ pre.generated = r.generated ∧
      pre.bgp.isSome = true ∧ pre.communities = r.communities := by
  cases hpe : Bgp.preExport s r with
  | none =>
    exfalso
    simp [Bgp.preExport, hb, he, hm, hna, hne, guard, Bgp.allowAsPathOut, Bgp.preExport.reflectedClusterList] at hpe
  | some pre =>
    refine ⟨pre, rfl, ?_⟩
    simp [Bgp.preExport, hb, he, hm, hna, hne, guard, Bgp.allowAsPathOut, Bgp.preExport.reflectedClusterList] at hpe
    subst hpe
    simp [Route.asPath, Route.communities, hb]

end Trial

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy Company K4

theorem aspK_sound {wan : Bool} {t : Nat} (ht1 : 1 ≤ t) (ht4 : t ≤ 4) {c : Configuration} {n : String}
    {l : AsPathAccessList} (hl : c.asPathAccessLists.find? n = some l) {b : Bool} (hb : aspK wan t c n = some b)
    {path : AsPath} (hs : Shape t wan path) : l.permits path = .ok b := by
  unfold aspK at hb
  rw [hl] at hb
  simp only at hb
  split at hb
  · rename_i hk; simp at hb; subst hb; exact known_true ht1 ht4 hk hs
  · split at hb
    · rename_i hh
      simp only [bne_iff_ne, ne_eq, Bool.and_eq_true, decide_eq_true_eq] at hh
      simp at hb; subst hb; exact hub_false hh.2 hh.1 hs
    · obtain ⟨name, ⟨lines⟩⟩ := l
      exact permits_know (fun ρ b h => know_sound h hs) lines name b hb

theorem shape_of {t : Nat} {pre asns : List Nat} (hpre : ∀ a ∈ pre, (Rx.dg a)[0]? = some '4')
    (hasns : ∀ a ∈ asns, 0 < a ∧ a < 4200000000) (hc : ClassOk t asns) :
    Shape t false ((pre ++ 64500 :: asns).map AsSet.single).toArray :=
  ⟨pre, asns, rfl, hpre, fun a ha => (hasns a ha).2, hc, fun h => by cases h⟩

theorem cons_of {p : Prefix} {t d : Nat} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hp : InDest d p) (ht1 : 1 ≤ t) (ht4 : t ≤ 4)
    {wan : Bool} {c : Configuration} {K : Community → Option Bool} {ctx : Context}
    (hcfg : ctx.config = c) (hu : ctx.useOutputAttributes = false) (hk : ctx.outputKind = .bgp)
    (hnet : ctx.original.network = p) (hs : Shape t wan ctx.original.asPath)
    (hK : ∀ cm b, K cm = some b → ctx.original.communities.contains cm = b) :
    Cons (valOf wan t d c K) c ctx := by
  refine ⟨hcfg, hu, hk, ?_, ?_, hK⟩
  · intro n l b hl hb; rw [hnet]; exact plVal_sound hd1 hd4 hl hb hp
  · intro n l b hl hb; exact aspK_sound ht1 ht4 hl hb hs

end Trial

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy Company K4

theorem bgp_of {r : Route} (h : r.isBgpRoute = true) : ∃ attrs, r.bgp = some attrs ∧ r.generated = false := by
  simp only [Route.isBgpRoute, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h1
  exact ⟨a, ha, h2⟩

theorem commK_noAdv (down : Bool) (s0 : Nat) : commK down s0 Bgp.noAdvertise = some false := by
  unfold commK
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_pos (by decide)]

theorem commK_noExp (down : Bool) (s0 : Nat) : commK down s0 Bgp.noExport = some false := by
  unfold commK
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_pos (by decide)]

theorem export_step {p : Prefix} {t d s0 : Nat} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hp : InDest d p)
    (ht1 : 1 ≤ t) (ht4 : t ≤ 4) {j : Nat} {sess : Bgp.Session}
    (he : sess.isEbgp = true) (hm : sess.remoteEnd.af.capabilities.allowRemoteAsOut = .always)
    (hu : useOutputAttributesFor (cfgOf j) = false)
    (habove : ∀ a ∈ aboveL j, (Rx.dg a)[0]? = some '4')
    {r : Route} (hr : PI p t s0 j r) {outs : List Out} (hexp : exportOuts t d s0 j sess = some outs) :
    ∃ r1 a1, (r1, a1) ∈ outs ∧ ∃ out : Route,
      Bgp.exportRoute (cfgOf j) sess.reverse r =
        .ok (if r1.value then some (Bgp.postExport sess.reverse r.nextHopIp? out) else none) ∧
      out.network = p ∧ out.asPath = r.asPath ∧ out.nextHop = .discard ∧ out.nonRouting = false ∧
      out.generated = false ∧ out.bgp.isSome = true ∧
      (∀ c b, addedKnow (commK (decide (tierOf j < 3)) s0) a1 c = some b → out.communities.contains c = b) := by
  obtain ⟨hnet, hbgp, hnr, hK, pre, asns, hpath, hpreA, hasns, hcls⟩ := hr
  obtain ⟨attrs, hattrs, hgen⟩ := bgp_of hbgp
  have hcomm : r.communities = attrs.communities := by simp [Route.communities, hattrs]
  have hna : attrs.communities.contains Bgp.noAdvertise = false := by
    rw [← hcomm]; exact hK _ false (commK_noAdv _ _)
  have hne : attrs.communities.contains Bgp.noExport = false := by
    rw [← hcomm]; exact hK _ false (commK_noExp _ _)
  obtain ⟨pr, hpr, hpn, hpa, hpnh, hpnr, hpg, hpb, hpc⟩ :=
    preExport_eq (s := sess.reverse) he hm hattrs hna hne
  unfold exportOuts at hexp
  split at hexp
  · cases hexp
  · rename_i pol hpol
    have hc : Cons (valOf false t d (cfgOf j) (commK (decide (tierOf j < 3)) s0)) (cfgOf j)
        (Bgp.policyContext (cfgOf j) sess.reverse .out r) :=
      cons_of hd1 hd4 hp ht1 ht4 rfl hu rfl hnet (hpath ▸ shape_of (fun a ha => habove a (hpreA a ha)) hasns hcls) hK
    obtain ⟨r1, a1, s1, hm1, hproc, hrel⟩ := process_of hexp hc hpb
    obtain ⟨_, hstrip, hcs⟩ := hrel
    obtain ⟨e1, e2, e3, e4, e5, e6, _⟩ := strip_eq hstrip
    refine ⟨r1, a1, hm1, s1.output, ?_, by rw [e1, hpn, hnet], by rw [e2, hpa], by rw [e3, hpnh],
      by rw [e4, hpnr], by rw [e5, hpg, hgen], by rw [e6, hpb],
      comm_after hcs hpc hK⟩
    simp only [Bgp.exportRoute, hpr, hpol, hproc]
    cases r1.value <;> rfl

end Trial

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy Company K4

theorem import_step {p : Prefix} {t d : Nat} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hp : InDest d p)
    (ht1 : 1 ≤ t) (ht4 : t ≤ 4) {wan : Bool} {c : Configuration} {sess : Bgp.Session}
    (hu : useOutputAttributesFor c = false) {e : Route} {ip : Ip}
    (hen : e.network = p) (hebgp : e.bgp.isSome = true) (hgen : e.generated = false)
    (hnr : e.nonRouting = false) (hnh : e.nextHop = .ip ip) (hshape : Shape t wan e.asPath)
    {K1 : Community → Option Bool} (hK1 : ∀ cm b, K1 cm = some b → e.communities.contains cm = b)
    {ipol : RoutingPolicy} (hip : sess.localEnd.af.importPolicy.bind c.routingPolicies.find? = some ipol)
    {outs2 : List Out} (hac : acall (valOf wan t d c K1) c ipol = some outs2)
    (hloop : Bgp.AsPath.containsAs e.asPath sess.localAs = false) :
    ∃ r2 a2, (r2, a2) ∈ outs2 ∧ ∃ z : Route,
      Bgp.importRoute c sess e = .ok (if r2.value then some z else none) ∧
      z.network = p ∧ z.asPath = e.asPath ∧ z.nextHop = .ip ip ∧ z.nonRouting = false ∧
      z.isBgpRoute = true ∧ (∀ cm b, addedKnow K1 a2 cm = some b → z.communities.contains cm = b) := by
  obtain ⟨attrs, hattrs⟩ := Option.isSome_iff_exists.mp hebgp
  have hpath : e.asPath = attrs.asPath := by simp [Route.asPath, hattrs]
  have hnhip : e.nextHopIp? = some ip := by simp [Route.nextHopIp?, hnh]
  let b : Route := { e with
      admin := Bgp.adminCost sess.localEnd.process (if sess.isEbgp then .bgp else .ibgp), nextHop := .ip ip,
      protocol := if sess.isEbgp then .bgp else .ibgp
      bgp := some { attrs with
        receivedFrom := .ip sess.remoteIp, srcProtocol := some (if sess.isEbgp then .bgp else .ibgp),
        originMechanism := .learned,
        receivedFromRouteReflectorClient := !sess.isEbgp && sess.localEnd.af.routeReflectorClient } }
  have hc : Cons (valOf wan t d c K1) c (Bgp.policyContext c sess .in e) :=
    cons_of hd1 hd4 hp ht1 ht4 rfl hu rfl hen hshape hK1
  obtain ⟨r2, a2, s2, hm2, hproc, hrel⟩ := process_of (o0 := b) hac hc rfl
  obtain ⟨_, hstrip, hcs⟩ := hrel
  obtain ⟨e1, e2, e3, e4, e5, e6, _⟩ := strip_eq hstrip
  refine ⟨r2, a2, hm2, s2.output, ?_, by rw [e1]; exact hen, by rw [e2, hpath]; simp [Route.asPath, b],
    by rw [e3], by rw [e4]; exact hnr, ?_, ?_⟩
  · rw [hpath] at hloop
    simp only [Bgp.importRoute, hattrs, hloop, hnhip, hip, Bool.false_eq_true, ite_false]
    simp only [b] at hproc
    rw [hproc]
    cases r2.value <;> rfl
  · simp only [Route.isBgpRoute, e6, e5, Bool.and_eq_true]
    simp [b, hgen]
  · refine comm_after hcs ?_ hK1
    simp [b, Route.communities, hattrs, Bgp.policyContext]

end Trial

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy Company K4

theorem cfgOf_fin (i : Fin N.size) : cfgOf i = N.routers[i].config := cfgOf_eq i.isLt

theorem static_at (i : Fin N.size) :
    useOutputAttributesFor (cfgOf i) = false ∧ (∀ l ∈ N.routers[i].bgpLinks, sessOk l = true) ∧
    (∀ a ∈ aboveL i, (Rx.dg a)[0]? = some '4') ∧
    (∀ e ∈ N.routers[i].externalPeers, e.2.isEbgp = true ∧ 4200000000 ≤ e.2.localAs) := by
  have h := staticChecks_ok
  simp only [staticChecks, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.not_eq_true', Array.all_eq_true', beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨_, h⟩ := h
  have := h i
  exact ⟨this.1.1.1, fun l hl => this.1.1.2 l hl, fun a ha => this.1.2 a ha, fun e he => this.2 e he⟩

theorem checks_at {t d s0 : Nat} (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hs1 : 1 ≤ s0) (hs3 : s0 ≤ 3) :
    (∀ i : Fin N.size, ∀ l ∈ N.routers[i].bgpLinks, linkFits t d s0 i l = true) ∧
    (∀ i : Fin N.size, ∀ e ∈ N.routers[i].externalPeers, rootB i = true ∧ wanOk t d s0 i e.2 = true) ∧
    N.reaches rootB (edgeB t d s0) 6 branchB = true := by
  have h := allChecks_ok
  simp only [allChecks, range1, List.all_eq_true, List.mem_map, List.mem_range, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, Bool.and_eq_true, List.mem_finRange, forall_const,
    Array.all_eq_true'] at h
  have := h (t - 1) (by omega) (d - 1) (by omega) (s0 - 1) (by omega)
  rw [show t - 1 + 1 = t by omega, show d - 1 + 1 = d by omega, show s0 - 1 + 1 = s0 by omega] at this
  exact ⟨fun i l hl => this.1.1 i l hl, fun i e he => this.1.2 i e he, this.2⟩

theorem commK_key {down : Bool} {s0 : Nat} {c : Community} {b : Bool} (h : commK down s0 c = some b) :
    keyComms.contains c = true := by
  unfold commK at h
  repeat (split at h; (rename_i e; simp at e; subst e; decide))
  cases h

theorem key_std' {c : Community} (h : keyComms.contains c = true) : c.isStandard = true ∧ c.isTransitive = true := by
  have : ∀ x ∈ keyComms, x.isStandard = true ∧ x.isTransitive = true := by decide
  exact this c (List.contains_iff_mem.mp h)

theorem restrict_sound {K : Community → Option Bool} {X : CommunitySet}
    (h : ∀ c b, K c = some b → keyComms.contains c = true → X.contains c = b) :
    ∀ c b, restrict K c = some b → X.contains c = b := by
  intro c b hc
  unfold restrict at hc
  split at hc
  · rename_i hk; exact h c b hc hk
  · cases hc

theorem fitsK_sound {down : Bool} {s0 : Nat} {K : Community → Option Bool} (hf : fitsK down s0 K = true)
    {X : CommunitySet} (hX : ∀ c b, K c = some b → X.contains c = b) :
    ∀ c b, commK down s0 c = some b → X.contains c = b := by
  intro c b hc
  have hk := commK_key hc
  simp only [fitsK, List.all_eq_true, beq_iff_eq] at hf
  exact hX c b ((hf c (List.contains_iff_mem.mp hk)).trans hc)

theorem containsAs_singles (xs : List Nat) (a : Nat) :
    Bgp.AsPath.containsAs ((xs.map AsSet.single).toArray) a = xs.contains a := by
  simp only [Bgp.AsPath.containsAs, Bgp.AsSet.contains, AsSet.single, List.any_toArray, List.any_map]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, List.contains_cons, Function.comp, ih]
    by_cases h1 : a = x <;> by_cases h2 : a ∈ xs <;> simp [h1, h2, AsSet.single]

theorem single_cons (x : Nat) (ys : List Nat) :
    #[AsSet.single x] ++ (ys.map AsSet.single).toArray = ((x :: ys).map AsSet.single).toArray := by
  simp

theorem postExport_facts {s : Bgp.Session} (he : s.isEbgp = true) (nh : Option Ip) {out : Route}
    (hb : out.bgp.isSome = true) (hnh : out.nextHop = .discard) :
    (Bgp.postExport s nh out).network = out.network ∧
    (Bgp.postExport s nh out).asPath = #[AsSet.single s.localAs] ++ out.asPath ∧
    (Bgp.postExport s nh out).nextHop = .ip s.localIp ∧
    (Bgp.postExport s nh out).nonRouting = out.nonRouting ∧
    (Bgp.postExport s nh out).generated = out.generated ∧
    (Bgp.postExport s nh out).bgp.isSome = true := by
  obtain ⟨attrs, ha⟩ := Option.isSome_iff_exists.mp hb
  simp [Bgp.postExport, he, ha, hnh, Route.asPath, Route.nextHopIp?]

end Trial

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy Company K4

section
variable {p : Prefix} {t d s0 : Nat} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hp : InDest d p) (ht1 : 1 ≤ t) (ht4 : t ≤ 4)

include hd1 hd4 hp ht1 ht4 in
/-- The export half of a link, with what is known after it. -/
theorem export_link {i : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) (hj : l.sender < N.size)
    {r : Route} (hr : PI p t s0 l.sender r) {outs : List Out} (hexp : exportOuts t d s0 l.sender l.session = some outs) :
    ∃ r1 a1, (r1, a1) ∈ outs ∧ ∃ e : Route,
      Bgp.exportRoute N.routers[l.sender].config l.session.reverse r = .ok (if r1.value then some e else none) ∧
      e.network = p ∧ e.bgp.isSome = true ∧ e.generated = false ∧ e.nonRouting = false ∧
      e.nextHop = .ip l.session.remoteIp ∧
      (∃ pre asns, e.asPath = ((l.session.remoteAs :: pre ++ 64500 :: asns).map AsSet.single).toArray ∧
        (∀ a ∈ pre, a ∈ aboveL l.sender) ∧ (∀ a ∈ asns, 0 < a ∧ a < 4200000000) ∧ ClassOk t asns) ∧
      (∀ c b, restrict (addedKnow (commK (decide (tierOf l.sender < 3)) s0) a1) c = some b →
        e.communities.contains c = b) := by
  obtain ⟨hu, hsess, _, _⟩ := static_at i
  have hso := hsess l hl
  simp only [sessOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hso
  obtain ⟨⟨⟨⟨he, hm⟩, hsc⟩, h4⟩, hu'⟩ := hso
  obtain ⟨_, _, habove, _⟩ := static_at ⟨l.sender, hj⟩
  have hpath := hr.2.2.2.2
  obtain ⟨pre, asns, hpa, hpreA, hasns, hcls⟩ := hpath
  obtain ⟨r1, a1, hm1, out, hexr, hon, hoa, honh, honr, hog, hob, hoc⟩ :=
    export_step hd1 hd4 hp ht1 ht4 (sess := l.session) he hm hu' habove hr hexp
  have hrev : l.session.reverse.isEbgp = true := by simpa [Bgp.Session.reverse] using he
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := postExport_facts hrev r.nextHopIp? hob honh
  refine ⟨r1, a1, hm1, _, by rw [← cfgOf_eq hj]; exact hexr, by rw [f1, hon], f6, by rw [f5, hog],
    by rw [f4, honr], by rw [f3]; rfl, ⟨pre, asns, ?_, hpreA, hasns, hcls⟩, ?_⟩
  · rw [f2, hoa, hpa]
    simp only [Bgp.Session.reverse]
    rw [single_cons]; rfl
  · apply restrict_sound
    intro c b hc hk
    rw [postExport_contains (s := l.session.reverse) (by simpa [Bgp.Session.reverse] using hsc) _ _ (key_std' hk)]
    exact hoc c b hc

end

end Trial

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy Company K4

section
variable {p : Prefix} {t d s0 : Nat} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hp : InDest d p) (ht1 : 1 ≤ t) (ht4 : t ≤ 4)

theorem shape_cons {t : Nat} {x : Nat} {pre asns : List Nat} (hx : (Rx.dg x)[0]? = some '4')
    (hpre : ∀ a ∈ pre, (Rx.dg a)[0]? = some '4') (hasns : ∀ a ∈ asns, 0 < a ∧ a < 4200000000)
    (hc : ClassOk t asns) : Shape t false (((x :: pre) ++ 64500 :: asns).map AsSet.single).toArray :=
  shape_of (fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact hpre a ha) hasns hc

include hd1 hd4 hp ht1 ht4 in
theorem link_fits {i : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) (hj : l.sender < N.size)
    (hfit : linkFits t d s0 i l = true) {r : Route} (hr : PI p t s0 l.sender r) {z : Route}
    (hz : Smt.transfer N.routers[l.sender].config N.routers[i].config l.session r = .ok (some z)) :
    PI p t s0 i z := by
  obtain ⟨e, hexp, himp⟩ := PrefixProof.of_transfer hz
  unfold linkFits at hfit
  split at hfit
  · cases hfit
  · rename_i outs houts
    obtain ⟨r1, a1, hm1, e', hexr, hen, heb, heg, henr, henh, ⟨pre, asns, hepa, hpreA, hasns, hcls⟩, hek⟩ :=
      export_link hd1 hd4 hp ht1 ht4 hl hj hr houts
    rw [hexr] at hexp
    have hv1 : r1.value = true := by cases h : r1.value <;> simp_all
    simp only [hv1, ite_true, Except.ok.injEq, Option.some.injEq] at hexp
    subst hexp
    have hf := List.all_eq_true.mp hfit (r1, a1) hm1
    simp only [hv1, Bool.not_true, Bool.false_or] at hf
    split at hf
    · cases hf
    · rename_i outs2 hio
      unfold importOuts at hio
      split at hio
      · cases hio
      · rename_i ipol hipol
        have houts2 := hio
        obtain ⟨_, hsess, _, _⟩ := static_at i
        obtain ⟨hu, _, _, _⟩ := static_at i
        obtain ⟨_, _, habove, _⟩ := static_at ⟨l.sender, hj⟩
        have hso := hsess l hl
        simp only [sessOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hso
        have h4 := hso.1.2
        by_cases hloop : Bgp.AsPath.containsAs e'.asPath l.session.localAs = true
        · exfalso
          obtain ⟨attrs, ha⟩ := Option.isSome_iff_exists.mp heb
          have hpa : attrs.asPath = e'.asPath := by simp [Route.asPath, ha]
          rw [← cfgOf_fin i] at himp
          simp only [Bgp.importRoute, ha, hpa, hloop, ite_true] at himp
          cases himp
        · simp only [Bool.not_eq_true] at hloop
          have hshape := hepa ▸ shape_cons h4 (fun a ha => habove a (hpreA a ha)) hasns hcls
          rw [← cfgOf_fin i] at himp
          obtain ⟨r2, a2, hm2, z', himr, hzn, hza, hznh, hznr, hzb, hzk⟩ :=
            import_step hd1 hd4 hp ht1 ht4 hu hen heb heg henr henh hshape hek hipol houts2 hloop
          rw [himr] at himp
          have hv2 : r2.value = true := by cases h : r2.value <;> simp_all
          simp only [hv2, ite_true, Except.ok.injEq, Option.some.injEq] at himp
          subst himp
          have hf2 := List.all_eq_true.mp hf (r2, a2) hm2
          simp only [hv2, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hf2
          obtain ⟨hdown, hfk⟩ := hf2
          refine ⟨hzn, hzb, hznr, fitsK_sound hfk hzk, l.session.remoteAs :: pre, asns, ?_, ?_, hasns, hcls⟩
          · rw [hza, hepa]
          · intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact mem_aboveL i.isLt hl hdown
            · exact aboveL_mono hdown (hpreA a ha)

end

end Trial

namespace Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy Company K4

section
variable {p : Prefix} {t d s0 : Nat} (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (hp : InDest d p) (ht1 : 1 ≤ t) (ht4 : t ≤ 4)

include hd1 hd4 hp ht1 ht4 in
theorem link_delivers {i : Fin N.size} {l : BgpLink} (hl : l ∈ N.routers[i].bgpLinks) (hj : l.sender < N.size)
    (hedge : edgeB t d s0 i l = true) {r : Route} (hr : PI p t s0 l.sender r) :
    ∃ z, Smt.transfer N.routers[l.sender].config N.routers[i].config l.session r = .ok (some z) ∧
      z.nextHop = .ip l.session.remoteIp := by
  simp only [edgeB, Bool.and_eq_true] at hedge
  obtain ⟨hdel, hlo⟩ := hedge
  simp only [loopOk, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hlo
  obtain ⟨⟨⟨hab, hne⟩, hge⟩, _⟩ := hlo
  unfold linkDeliv at hdel
  split at hdel
  · cases hdel
  · rename_i outs houts
    obtain ⟨r1, a1, hm1, e, hexr, hen, heb, heg, henr, henh, ⟨pre, asns, hepa, hpreA, hasns, hcls⟩, hek⟩ :=
      export_link hd1 hd4 hp ht1 ht4 hl hj hr houts
    have hf := List.all_eq_true.mp hdel (r1, a1) hm1
    simp only [Bool.and_eq_true] at hf
    obtain ⟨hv1, hf⟩ := hf
    rw [hv1] at hexr
    simp only [ite_true] at hexr
    split at hf
    · cases hf
    · rename_i outs2 hio
      unfold importOuts at hio
      split at hio
      · cases hio
      · rename_i ipol hipol
        obtain ⟨hu, hsess, _, _⟩ := static_at i
        obtain ⟨_, _, habove, _⟩ := static_at ⟨l.sender, hj⟩
        have hso := hsess l hl
        simp only [sessOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hso
        have h4 := hso.1.2
        have hloop : Bgp.AsPath.containsAs e.asPath l.session.localAs = false := by
          rw [hepa, containsAs_singles, Bool.eq_false_iff]
          intro hc
          have hmem := List.contains_iff_mem.mp hc
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hmem
          rcases hmem with h | h | h | h
          · exact hne h
          · have := List.contains_iff_mem.mpr (hpreA _ h); rw [hab] at this; cases this
          · omega
          · have := (hasns _ h).2; omega
        have hshape := hepa ▸ shape_cons h4 (fun a ha => habove a (hpreA a ha)) hasns hcls
        obtain ⟨r2, a2, hm2, z, himr, _, _, hznh, _, _, _⟩ :=
          import_step hd1 hd4 hp ht1 ht4 hu hen heb heg henr henh hshape hek hipol hio hloop
        have hv2 := List.all_eq_true.mp hf (r2, a2) hm2
        simp only at hv2
        rw [hv2] at himr
        simp only [ite_true] at himr
        refine ⟨z, PrefixProof.transfer_eq hexr ?_, hznh⟩
        rw [← cfgOf_fin i]; exact himr

end

end Trial
