import experiments.fattree.runs.trial.Wan

/-! # Links that pass every route of a class -/

namespace FatTree.Paths.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy FatTree

/-- An access list's decision when each line's regex has a known result. -/
theorem permits_eq (l : AsPathAccessList) (p : AsPath) (f : AsPathAccessListLine → Bool)
    (hf : ∀ ln ∈ l.lines, regexFind ln.regex p.render = .ok (f ln)) :
    l.permits p = .ok (match l.lines.toList.find? f with
      | some ln => ln.action == .permit
      | none => false) := by
  unfold AsPathAccessList.permits
  dsimp only
  rw [← Array.forIn_toList]
  have hf' : ∀ ln ∈ l.lines.toList, regexFind ln.regex p.render = .ok (f ln) :=
    fun ln h => hf ln (Array.mem_toList_iff.mp h)
  generalize l.lines.toList = lines at hf' ⊢
  induction lines with
  | nil => rfl
  | cons ln rest ih =>
    rw [List.forIn_cons]
    simp only [hf' ln (List.mem_cons_self ..), bind, Except.bind, pure, Except.pure]
    cases hfl : f ln
    · simp only [Bool.false_eq_true, ite_false, List.find?_cons, hfl]
      exact ih fun x hx => hf' x (List.mem_cons_of_mem _ hx)
    · simp only [ite_true, List.find?_cons, hfl]

/-- A regex of a filter meant for another class than `t`. -/
def safeB (t : Nat) (re : String) : Bool := filterTable.any fun (re', u) => re' == re && u != t

theorem safe_sound {t : Nat} {re : String} (h : safeB t re = true) {r : Route} (hc : OfClass t r)
    {F asns : List Nat} (hF : ∀ b ∈ F, b ∈ fabricAses) (hw : WanAses asns)
    (hp : r.asPath = pathOf F asns) : regexFind re r.asPath.render = .ok false := by
  simp only [safeB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨re', u⟩, hmem, rfl, hu⟩ := h
  obtain ⟨b, hb, himp⟩ := filter_sound hmem hF hw
  rw [hp, hb]
  cases b
  · rfl
  · exfalso
    have hcl := himp rfl
    have hu' : 1 ≤ u ∧ u ≤ 8 := by
      have hall : ∀ x ∈ filterTable, 1 ≤ x.2 ∧ x.2 ≤ 8 := by native_decide
      exact hall _ hmem
    have := (hc u hu'.1 hu'.2).mp (by unfold InClass; rw [hp]; exact hcl)
    exact hu this


def allowB (t : Nat) : List AsPathAccessListLine → Bool
  | [] => false
  | [ln] => ln.action == .permit && ln.regex == ".*"
  | ln :: rest => ln.action == .deny && safeB t ln.regex && allowB t rest

def gvT (c : Configuration) (t : Nat) : Guard → Option Bool
  | .asPath n => match c.asPathAccessLists.find? n with
    | some l => if l.lines.all (fun ln => ln.action == .permit && safeB t ln.regex) then some false
      else if allowB t l.lines.toList then some true else none
    | none => none
  | _ => none

theorem allowB_sound {t : Nat} {s : String} (hs : ∀ re, safeB t re = true → regexFind re s = .ok false) :
    ∀ (lines : List AsPathAccessListLine), allowB t lines = true →
      (∀ ln ∈ lines, regexFind ln.regex s = .ok (ln.action == .permit)) ∧
      ∃ ln ∈ lines, ln.action = .permit
  | [], h => by cases h
  | [ln], h => by
    simp only [allowB, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨fun x hx => ?_, ⟨ln, List.mem_singleton_self _, h.1⟩⟩
    rw [List.mem_singleton.mp hx, h.2, h.1, dotstar]; rfl
  | ln :: ln' :: rest, h => by
    simp only [allowB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hd, hsf⟩, hr⟩ := h
    obtain ⟨h1, ⟨x, hx, hxp⟩⟩ := allowB_sound hs (ln' :: rest) hr
    refine ⟨fun y hy => ?_, ⟨x, List.mem_cons_of_mem _ hx, hxp⟩⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [hs _ hsf, hd]; rfl
    · exact h1 y hy

theorem gvT_sound {c : Configuration} {t : Nat} {r : Route} (hc : OfClass t r)
    {F asns : List Nat} (hF : ∀ b ∈ F, b ∈ fabricAses) (hw : WanAses asns)
    (hp : r.asPath = pathOf F asns) : ∀ g b, gvT c t g = some b → g.Val c r b := by
  have hs : ∀ re, safeB t re = true → regexFind re r.asPath.render = .ok false :=
    fun re h => safe_sound h hc hF hw hp
  intro g b h
  cases g with
  | asPath n =>
    simp only [gvT] at h
    split at h
    · rename_i l hl
      refine ⟨l, hl, ?_⟩
      split at h
      · rename_i hall
        simp only [Option.some.injEq] at h; subst h
        simp only [Array.all_eq_true', Bool.and_eq_true, beq_iff_eq] at hall
        rw [permits_eq l r.asPath (fun _ => false) (fun ln hln => hs _ (hall ln hln).2)]
        have : l.lines.toList.find? (fun _ => false) = none := by simp
        rw [this]
      · split at h
        · rename_i hal
          simp only [Option.some.injEq] at h; subst h
          obtain ⟨h1, x, hx, hxp⟩ := allowB_sound hs _ hal
          rw [permits_eq l r.asPath (fun ln => ln.action == .permit)
            (fun ln hln => h1 ln (Array.mem_toList_iff.mpr hln))]
          cases hf : l.lines.toList.find? (fun ln => ln.action == .permit) with
          | none =>
            exfalso
            have := List.find?_eq_none.mp hf x hx
            simp [hxp] at this
          | some y =>
            have := List.find?_some hf
            simpa using this
        · cases h
    · cases h
  | comm n => simp [gvT] at h
  | pfx n => simp [gvT] at h


theorem preExport_some {s : Bgp.Session} {r : Route} {attrs : BgpAttrs} (hb : r.bgp = some attrs)
    (hna : attrs.communities.contains Bgp.noAdvertise = false)
    (hne : attrs.communities.contains Bgp.noExport = false) (he : s.isEbgp = true)
    (hm : s.localEnd.af.capabilities.allowRemoteAsOut = .always) :
    ∃ pre, Bgp.preExport s r = some pre ∧ pre.nextHop = .discard ∧ pre.asPath = r.asPath ∧
      pre.communities = r.communities ∧ pre.nonRouting = false ∧ pre.generated = r.generated ∧
      pre.bgp.isSome = true := by
  unfold Bgp.preExport
  simp [hb, hna, hne, he, hm, Bgp.allowAsPathOut, guard, Route.asPath, Route.communities]
  have hcl : Bgp.preExport.reflectedClusterList s r attrs (attrs.receivedFrom == ReceivedFrom.self)
      = some #[] := by
    simp [Bgp.preExport.reflectedClusterList, he, pure]
  rw [hcl]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What an export wrapper's route map does for class `t`. -/
def exportPolB (c : Configuration) (t : Nat) (pol : Option RoutingPolicy) : Bool :=
  match pol with
  | some p => match p.statements.toList with
    | [.ifThen (.conjunction cs) ts fs] =>
      match cs.toList, ts.toList, fs.toList with
      | [.call cn, .call xn], [.static .exitAccept], [.static .exitReject] =>
        (match c.routingPolicies.find? cn with
          | some cp => (match cp.statements.toList with | [.static .returnTrue] => true | _ => false)
          | none => false) &&
        (match c.routingPolicies.find? xn with
          | some xp => match xp.statements.toList with
            | [s] => match toRM 20 s with
              | some rm => decide (rm.depth ≤ 100) &&
                  (match rmOutcome (gvT c t) rm with | some (some _) => true | _ => false)
              | none => false
            | _ => false
          | none => false)
      | _, _, _ => false
    | _ => false
  | none => false


theorem exportPol_sound {c : Configuration} {t : Nat} {pol : Option RoutingPolicy}
    (h : exportPolB c t pol = true) :
    ∃ wn cn xn cn' xn' rm sets, pol = some ⟨wn, #[wrapStmt cn xn]⟩ ∧
      c.routingPolicies.find? cn = some ⟨cn', #[.static .returnTrue]⟩ ∧
      c.routingPolicies.find? xn = some ⟨xn', #[rm.stmt]⟩ ∧ rm.depth ≤ 100 ∧
      rmOutcome (gvT c t) rm = some (some sets) := by
  unfold exportPolB at h
  split at h
  · rename_i p
    split at h
    · rename_i cs ts fs hst
      split at h
      · rename_i cn xn hcs hts hfs
        simp only [Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        split at h1
        · rename_i cp hcp
          split at h1
          · rename_i hcps
            split at h2
            · rename_i xp hxp
              split at h2
              · rename_i s hs
                split at h2
                · rename_i rm hrm
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
                  obtain ⟨hd, h2⟩ := h2
                  split at h2
                  · rename_i sets hsets
                    refine ⟨p.name, cn, xn, cp.name, xp.name, rm, sets, ?_, ?_, ?_, hd, hsets⟩
                    · rw [show p = ⟨p.name, p.statements⟩ from rfl, arr_of_toList hst,
                        arr_of_toList hcs, arr_of_toList hts, arr_of_toList hfs]; rfl
                    · rw [hcp, show cp = ⟨cp.name, cp.statements⟩ from rfl, arr_of_toList hcps]
                    · rw [hxp, show xp = ⟨xp.name, xp.statements⟩ from rfl, arr_of_toList hs,
                        toRM_sound 20 hrm]
                  · cases h2
                · cases h2
              · cases h2
            · cases h2
          · cases h1
        · cases h1
      · cases h
    · cases h
  · cases h


theorem postExport_facts (s : Bgp.Session) (nh : Option Ip) (x : Route) (hx : x.nextHopIp? = none)
    (he : s.isEbgp = true) :
    (Bgp.postExport s nh x).nextHop = .ip s.localIp ∧
    (Bgp.postExport s nh x).asPath = #[AsSet.single s.localAs] ++ x.asPath ∧
    (Bgp.postExport s nh x).bgp.isSome = true ∧
    (Bgp.postExport s nh x).nonRouting = x.nonRouting ∧
    (Bgp.postExport s nh x).generated = x.generated ∧
    (Bgp.postExport s nh x).network = x.network := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · simp [Bgp.postExport, hx, he]
  · simp [Bgp.postExport, he, Route.asPath]
    cases x.bgp <;> rfl

theorem upAses_fabric (i : Fin network.size) : ∀ a ∈ upAses i, a ∈ fabricAses := by
  intro a ha
  unfold upAses at ha
  unfold fabricAses
  split at ha
  · exact List.mem_append_left _ ha
  · split at ha
    · cases ha
    · exact ha

theorem pathOf_cons (a : Nat) (F asns : List Nat) :
    #[AsSet.single a] ++ pathOf F asns = pathOf (a :: F) asns := by
  simp [pathOf]

def importB (c : Configuration) (t : Nat) (pol : Option RoutingPolicy) : Bool :=
  match pol with
  | some p => match p.statements.toList with
    | [s] => match toRM 20 s with
      | some rm => decide (rm.depth ≤ 100) &&
          (match rmOutcome (gvT c t) rm with | some (some _) => true | _ => false)
      | none => false
    | _ => false
  | none => false

theorem importB_sound {c : Configuration} {t : Nat} {pol : Option RoutingPolicy}
    (h : importB c t pol = true) :
    ∃ n rm sets, pol = some ⟨n, #[rm.stmt]⟩ ∧ rm.depth ≤ 100 ∧
      rmOutcome (gvT c t) rm = some (some sets) := by
  unfold importB at h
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
          refine ⟨p.name, rm, sets, ?_, hd, hsets⟩
          rw [← toRM_sound 20 hrm, ← arr_of_toList hs]
        · cases h
      · cases h
    · cases h
  · cases h

end FatTree.Paths.K4.Trial
