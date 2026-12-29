import experiments.fattree.runs.trial.Outcome
import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Comm

/-! # What a core takes from the WAN -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy FatTree

theorem or_mask_and (x a m : UInt32) (h : (x ||| m) = (a ||| m)) :
    (x &&& ~~~m) = (a &&& ~~~m) := by
  apply UInt32.toBitVec_inj.mp
  have h1 := congrArg UInt32.toBitVec h
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_not] at *
  ext i hi
  have e1 := congrArg (·.getLsbD i) h1
  simp only [BitVec.getLsbD_or, BitVec.getElem_and, BitVec.getElem_not] at *
  simp only [BitVec.getLsbD_eq_getElem hi] at e1
  cases hx : x.toBitVec[i] <;> cases ha : a.toBitVec[i] <;> cases hm : m.toBitVec[i] <;> simp_all

/-- A line of a route-filter list that is a fabric block with lengths up to 32. -/
def blockLineB (line : RouteFilterLine) : Bool :=
  fabricBlocks.any fun q => line.lengthRange.lo == q.len.val && line.lengthRange.hi == 32 &&
    netmask q.len.val == ~~~line.ipWildcard.wildcardMask &&
    (line.ipWildcard.ip.bits &&& ~~~line.ipWildcard.wildcardMask) == q.addr.bits

theorem blockLine_sound {line : RouteFilterLine} (h : blockLineB line = true) {n : Prefix}
    (hm : line.ipWildcard.containsIp n.addr = true) (hl : line.lengthRange.contains n.len = true) :
    ∃ q ∈ fabricBlocks, q.containsPrefix n = true := by
  simp only [blockLineB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨q, hq, ⟨⟨⟨hlo, hhi⟩, hnm⟩, hbits⟩⟩ := h
  refine ⟨q, hq, ?_⟩
  simp only [IpWildcard.containsIp, beq_iff_eq] at hm
  simp only [SubRange.contains, Bool.and_eq_true, decide_eq_true_eq] at hl
  simp only [Prefix.containsPrefix, Prefix.containsIp, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  refine ⟨by show q.len.val ≤ n.len.val; omega, ?_⟩
  rw [hnm, or_mask_and _ _ _ hm, hbits]

theorem fabric_permits {l : RouteFilterList} (hl : l.lines.all blockLineB = true) {n : Prefix}
    (hn : External n) : l.permits n = false := by
  cases h : l.permits n with
  | false => rfl
  | true =>
    exfalso
    unfold RouteFilterList.permits at h
    split at h
    · rename_i line hfind
      have hmem := Array.mem_of_find?_eq_some hfind
      have hmatch := Array.find?_some hfind
      simp only [Bool.and_eq_true] at hmatch
      simp only [Array.all_eq_true'] at hl
      obtain ⟨q, hq, hc⟩ := blockLine_sound (hl line hmem) hmatch.1 hmatch.2
      rw [hn q hq] at hc; cases hc
    · cases h


def aclHas : List (LineAction × CommunitySetMatchExpr) → Option (List Community)
  | [] => some []
  | (.permit, .hasCommunity (.is c)) :: rest => (aclHas rest).map (c :: ·)
  | _ => none

theorem eval_has (ctx : CommunityContext) (f : Nat) (c : Community) (s : CommunitySet) :
    CommunitySetMatchExpr.eval ctx (f+2) (.hasCommunity (.is c)) s = .ok (s.contains c) := by
  rw [CommunitySetMatchExpr.eval]
  simp only [CommunityMatchExpr.eval]
  rw [Array.anyM_pure (m := EvalM) (p := fun x => x == c)]
  simp only [CommunitySet.contains, Array.contains, pure, Except.pure]
  congr 2
  funext x
  by_cases hx : x = c
  · simp [hx]
  · have h1 : (x == c) = false := by simpa using hx
    have h2 : (c == x) = false := by simpa using Ne.symm hx
    rw [h1, h2]


theorem aclHas_sound : ∀ (lines : List (LineAction × CommunitySetMatchExpr)) (cs : List Community),
    aclHas lines = some cs → lines = cs.map (fun c => (.permit, .hasCommunity (.is c)))
  := by
  intro lines
  induction lines with
  | nil => intro cs h; simp only [aclHas, Option.some.injEq] at h; subst h; rfl
  | cons x rest ih =>
    intro cs h
    unfold aclHas at h
    split at h
    · rename_i heq; cases heq
    · rename_i c rest' heq
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨cs', h', rfl⟩ := h
      simp [ih cs' h']
    · cases h

theorem eval_acl (ctx : CommunityContext) (f : Nat) (s : CommunitySet) :
    ∀ (cs : List Community), (∀ c ∈ cs, s.contains c = false) →
    (forIn (m := EvalM) (cs.map (fun c => ((LineAction.permit, .hasCommunity (.is c)) :
        LineAction × CommunitySetMatchExpr)))
      (⟨none, PUnit.unit⟩ : MProd (Option Bool) PUnit) fun x r => do
        if (← CommunitySetMatchExpr.eval ctx (f+2) x.2 s) = true then
          pure (ForInStep.done ⟨some (x.1 == .permit), PUnit.unit⟩)
        else pure (ForInStep.yield ⟨none, PUnit.unit⟩)) = .ok ⟨none, PUnit.unit⟩ := by
  intro cs
  induction cs with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro hc
    rw [List.map_cons, List.forIn_cons]
    simp only [eval_has, hc c (List.mem_cons_self ..)]
    simp only [bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false]
    exact ih fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')


def gvWan : Guard → Option Bool
  | .pfx n => if n == "FABRIC" then some false else none
  | .comm n => if n == "INTERNAL" then some false else none
  | .asPath n => if n == "FABRIC-AS" then some false else none

/-- The communities the last community statement writes. -/
def lastComm : List SetSt → Option (Array Community)
  | [] => none
  | s :: ss => match lastComm ss with
    | some cs => some cs
    | none => match s with
      | .comm cs => some cs
      | _ => none

/-- The last community statement adds 65003:1 and neither NO_EXPORT nor NO_ADVERTISE. -/
def extLast (sets : List SetSt) : Bool :=
  match lastComm sets with
  | some cs => cs.contains externalTag && !cs.contains Bgp.noExport && !cs.contains Bgp.noAdvertise
  | none => false

def wanPolB (pol : Option RoutingPolicy) : Bool :=
  match pol with
  | some p => match p.statements.toList with
    | [s] => match toRM 20 s with
      | some rm => decide (rm.depth ≤ 100) && (match rmOutcome gvWan rm with
          | some (some sets) => extLast sets
          | _ => false)
      | none => false
    | _ => false
  | none => false

def internalB (e : Option CommunitySetMatchExpr) : Bool :=
  match e with
  | some (.acl lines) => aclHas lines.toList == some [downTag, externalTag]
  | _ => false

def fabAsB (l : Option AsPathAccessList) : Bool :=
  match l with
  | some l => l.lines.toList.map (fun ln => (ln.action, ln.regex)) == [(.permit, fabRegex)]
  | none => false

def fabricB (l : Option RouteFilterList) : Bool :=
  match l with
  | some l => l.lines.all blockLineB
  | none => false

def wanCheckR (r : Router) : Bool :=
  r.externalPeers.isEmpty || !useOutputAttributesFor r.config && fabricB (r.config.routeFilterLists.find? "FABRIC") &&
  internalB (r.config.communitySetMatchExprs.find? "INTERNAL") &&
  fabAsB (r.config.asPathAccessLists.find? "FABRIC-AS") &&
  r.externalPeers.all fun e => decide (4200000000 ≤ e.2.localAs) &&
    wanPolB (e.2.localEnd.af.importPolicy.bind r.config.routingPolicies.find?)

theorem wanCheck : network.routers.all wanCheckR = true := by native_decide


theorem wan_facts (i : Fin network.size) {e : Ip × Bgp.Session}
    (he : e ∈ network.routers[i].externalPeers) :
    useOutputAttributesFor network.routers[i].config = false ∧
    fabricB (network.routers[i].config.routeFilterLists.find? "FABRIC") = true ∧
    internalB (network.routers[i].config.communitySetMatchExprs.find? "INTERNAL") = true ∧
    fabAsB (network.routers[i].config.asPathAccessLists.find? "FABRIC-AS") = true ∧
    4200000000 ≤ e.2.localAs ∧
    wanPolB (e.2.localEnd.af.importPolicy.bind network.routers[i].config.routingPolicies.find?)
      = true := by
  have h := wanCheck
  simp only [Array.all_eq_true'] at h
  have h := h _ (Array.getElem_mem (i := i.val) i.isLt)
  simp only [wanCheckR, Bool.or_eq_true, Bool.and_eq_true, Array.isEmpty_iff,
    Bool.not_eq_true', Array.all_eq_true', decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd he (by rw [show network.routers[i].externalPeers = #[] from h]; simp)
  · obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨h1, h2, h3, h4, (h5 e he).1, (h5 e he).2⟩

theorem containsAs_single (L : List Nat) (x : Nat) :
    Bgp.AsPath.containsAs (L.map AsSet.single).toArray x = L.contains x := by
  unfold Bgp.AsPath.containsAs
  rw [List.any_toArray]
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.any_cons, ih, List.contains_cons]
    congr 1
    simp [Bgp.AsSet.contains, AsSet.single]
    by_cases h : x = a <;> simp [h]


theorem val_internal (c : Configuration) (r : Route)
    (hc : internalB (c.communitySetMatchExprs.find? "INTERNAL") = true)
    (hd : r.communities.contains downTag = false) (hx : r.communities.contains externalTag = false) :
    (Guard.comm "INTERNAL").Val c r false := by
  unfold internalB at hc
  split at hc
  · rename_i lines he
    refine ⟨_, he, ?_⟩
    have hl := aclHas_sound _ _ (by simpa using hc)
    rw [CommunitySetMatchExpr.eval]
    rw [show lines = (lines.toList).toArray from rfl, hl, List.forIn_toArray]
    simp only [List.map_cons, List.map_nil, List.forIn_cons, List.forIn_nil]
    have e1 := eval_has { config := c, input := r.communities } 252 downTag r.communities
    have e2 := eval_has { config := c, input := r.communities } 252 externalTag r.communities
    simp only [show 252 + 2 = 254 from rfl] at e1 e2
    simp only [e1, e2, hd, hx, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false]
  · cases hc


theorem val_fabas (c : Configuration) (r : Route)
    (hc : fabAsB (c.asPathAccessLists.find? "FABRIC-AS") = true) {asns : List Nat}
    (hw : WanAses asns) (hp : r.asPath = pathOf [] asns) :
    (Guard.asPath "FABRIC-AS").Val c r false := by
  unfold fabAsB at hc
  split at hc
  · rename_i l hl
    refine ⟨l, hl, ?_⟩
    have hlines : ∃ ln, l.lines.toList = [ln] ∧ ln.action = .permit ∧ ln.regex = fabRegex := by
      revert hc
      cases h : l.lines.toList with
      | nil => simp
      | cons ln rest =>
        cases rest with
        | nil => intro hc; simp at hc; exact ⟨ln, rfl, hc.1, hc.2⟩
        | cons _ _ => simp
    obtain ⟨ln, hln, ha, hre⟩ := hlines
    unfold AsPathAccessList.permits
    rw [show l.lines = l.lines.toList.toArray from rfl, hln]
    simp only [show (#[ln] : Array AsPathAccessListLine) = [ln].toArray from rfl, List.forIn_toArray,
      List.forIn_cons, List.forIn_nil, hre, hp, fab_wan hw]
    rfl
  · cases hc

theorem val_fabric (c : Configuration) (r : Route)
    (hc : fabricB (c.routeFilterLists.find? "FABRIC") = true) (hn : External r.network) :
    (Guard.pfx "FABRIC").Val c r false := by
  unfold fabricB at hc
  split at hc
  · rename_i l hl
    exact ⟨l, hl, fabric_permits hc hn⟩
  · cases hc


theorem outR_frame (r : Route) : ∀ (sets : List SetSt) (out : Route),
    (outR r sets out).nextHop = out.nextHop ∧ (outR r sets out).network = out.network ∧
    (outR r sets out).asPath = out.asPath ∧ (outR r sets out).nonRouting = out.nonRouting ∧
    (outR r sets out).generated = out.generated ∧ (outR r sets out).bgp.isSome = out.bgp.isSome
  | [], out => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | s :: ss, out => by
    have ih := outR_frame r ss (s.apply r out)
    simp only [outR, List.foldl_cons] at ih ⊢
    rw [ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2]
    cases s <;> cases h : out.bgp <;>
      simp [SetSt.apply, Route.modifyBgp, Route.asPath, h]

theorem wanPol_sound {pol : Option RoutingPolicy} (h : wanPolB pol = true) :
    ∃ n rm sets, pol = some ⟨n, #[rm.stmt]⟩ ∧ rm.depth ≤ 100 ∧
      rmOutcome gvWan rm = some (some sets) ∧ extLast sets = true := by
  unfold wanPolB at h
  split at h
  · rename_i p
    split at h
    · rename_i s hs
      split at h
      · rename_i rm hrm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hd, h⟩ := h
        split at h
        · rename_i sets hsets
          refine ⟨p.name, rm, sets, ?_, hd, hsets, h⟩
          rw [← toRM_sound 20 hrm, ← arr_of_toList hs]
        · cases h
      · cases h
    · cases h
  · cases h


theorem gvWan_sound {c : Configuration} {r : Route}
    (hf : fabricB (c.routeFilterLists.find? "FABRIC") = true)
    (hi : internalB (c.communitySetMatchExprs.find? "INTERNAL") = true)
    (ha : fabAsB (c.asPathAccessLists.find? "FABRIC-AS") = true)
    (hn : External r.network) (hd : r.communities.contains downTag = false)
    (hx : r.communities.contains externalTag = false) {asns : List Nat} (hw : WanAses asns)
    (hp : r.asPath = pathOf [] asns) : ∀ g b, gvWan g = some b → g.Val c r b := by
  intro g b h
  cases g with
  | pfx n =>
    simp only [gvWan] at h
    split at h
    · rename_i hn'; simp only [beq_iff_eq] at hn'; subst hn'
      simp only [Option.some.injEq] at h; subst h; exact val_fabric c r hf hn
    · cases h
  | comm n =>
    simp only [gvWan] at h
    split at h
    · rename_i hn'; simp only [beq_iff_eq] at hn'; subst hn'
      simp only [Option.some.injEq] at h; subst h; exact val_internal c r hi hd hx
    · cases h
  | asPath n =>
    simp only [gvWan] at h
    split at h
    · rename_i hn'; simp only [beq_iff_eq] at hn'; subst hn'
      simp only [Option.some.injEq] at h; subst h; exact val_fabas c r ha hw hp
    · cases h

theorem wan_accept' {p : Prefix} {t : Nat} (hp : External p) (i : Fin network.size)
    {e : Ip × Bgp.Session} (he : e ∈ network.routers[i].externalPeers) {a : Ip × Route}
    (ha : ∃ network asPath communities med origin,
      a.2 = announcement a.1 network asPath communities med origin)
    (hin : InOrder t a.2) (hap : a.2.network = p) (hea : e.1 = a.1) :
    ∃ z, Bgp.importRoute network.routers[i].config e.2 a.2 = .ok (some z) ∧ z.nextHop = .ip a.1 := by
  obtain ⟨hfmt, hf, hi, hfa, hlas, hpol⟩ := wan_facts i he
  obtain ⟨n, rm, sets, hpol', hd, hout, _⟩ := wanPol_sound hpol
  obtain ⟨net, path, comms, med, og, hann⟩ := ha
  obtain ⟨_, ⟨asns, hpath, hw⟩, hdown, hext, _, _⟩ := hin
  obtain ⟨attrs, hb, hap'⟩ : ∃ attrs, a.2.bgp = some attrs ∧ attrs.asPath = path :=
    ⟨_, by rw [hann]; rfl, rfl⟩
  have hpath' : path = pathOf [] asns := by
    rw [hann] at hpath; simpa [pathOf, Route.asPath, announcement] using hpath
  have hrun := run_of_outcome (c := network.routers[i].config) (r := a.2)
    (gvWan_sound hf hi hfa (hap ▸ hp) hdown hext hw (by rw [hann]; simp [Route.asPath, announcement, hpath'])) hout
  have hloop : Bgp.AsPath.containsAs attrs.asPath e.2.localAs = false := by
    rw [hap', hpath', pathOf, List.nil_append, containsAs_single]
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    refine ⟨by omega, ?_⟩
    simp only [List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq]
    intro x hx hxe
    have := (hw x hx).2
    omega
  have hnh : a.2.nextHopIp? = some a.1 := by rw [hann]; rfl
  rw [import_eq hfmt hb hloop hnh hpol' hrun hd]
  refine ⟨_, rfl, ?_⟩
  simp only [Option.isSome_some, ite_true, outRoute]
  rw [(outR_frame _ _ _).1]
  rfl

end FatTree.Paths.K4.Trial
