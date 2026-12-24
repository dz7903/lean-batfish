import LeanBatfishLib

/-!
# A policy whose first clause rejects a prefix list

The cores' import policy from the WAN (`FROM-WAN`) starts with a clause that rejects the
fabric's prefixes. `wanShape` recognizes such a policy, and `process_rejected` says that it
accepts no route whose network the prefix list permits.
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Policy

/-- The name of the prefix list of the policy's only statement, if it is
`if (match prefix list) then [return false] else ...`. -/
def wanShape (P : RoutingPolicy) : Option String :=
  match P.statements.toList with
  | [.ifThen (.matchPrefixSet (.named nm)) ts _] =>
    match ts.toList with
    | [.traceable inner] =>
      match inner.toList with
      | [.static .returnFalse] => some nm
      | _ => none
    | _ => none
  | _ => none

theorem wanShape_eq {P : RoutingPolicy} {nm : String} (h : wanShape P = some nm) :
    ∃ fs, P.statements = #[.ifThen (.matchPrefixSet (.named nm))
      #[.traceable #[.static .returnFalse]] fs] := by
  unfold wanShape at h
  split at h
  · rename_i nm' ts fs hP
    split at h
    · rename_i inner hts
      split at h
      · rename_i hin
        cases h
        refine ⟨fs, ?_⟩
        have e1 : P.statements = ⟨P.statements.toList⟩ := rfl
        have e2 : ts = ⟨ts.toList⟩ := rfl
        have e3 : inner = ⟨inner.toList⟩ := rfl
        rw [e1, hP, e2, hts, e3, hin]
      · cases h
    · cases h
  · cases h

theorem callPolicy_rej (n : Nat) (P : RoutingPolicy) (nm : String) (fs : Array Statement)
    (hP : P.statements = #[.ifThen (.matchPrefixSet (.named nm)) #[.traceable #[.static .returnFalse]] fs])
    (ctx : Context) (st : State) (l : RouteFilterList)
    (hl : ctx.config.routeFilterLists.find? nm = some l)
    (hp : l.permits ctx.original.network = true) (r : Result) (st' : State)
    (h : ((callPolicy (n + 10) P).run ctx).run st = .ok (r, st')) : r.value = false := by
  simp only [callPolicy, hP] at h
  simp only [List.forIn_toArray] at h
  simp only [exec, eval, execAll, staticStatement] at h
  simp [hl, hp, ReaderT.run, StateT.run, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, read, get, MonadReader.read, MonadState.get, ReaderT.read, getThe, MonadStateOf.get, readThe, MonadReaderOf.read] at h
  obtain ⟨rfl, -⟩ := h
  rfl

theorem process_rejected {ctx : Context} {P : RoutingPolicy} {nm : String} {out : Route}
    {o : Outcome} (hs : wanShape P = some nm) {l : RouteFilterList}
    (hl : ctx.config.routeFilterLists.find? nm = some l)
    (hp : l.permits ctx.original.network = true)
    (h : Policy.process ctx P out = .ok o) : o.accepted = false := by
  obtain ⟨fs, hP⟩ := wanShape_eq hs
  unfold Policy.process at h
  obtain ⟨⟨r, st⟩, hr, h⟩ := LeanBatfish.Model.bind_ok h
  have := callPolicy_rej 246 P nm fs hP ctx _ l hl hp r st hr
  simp only [pure, Except.pure, Except.ok.injEq] at h
  rw [← h]
  simp [this]

end FatTree.Open.K4.Sol
