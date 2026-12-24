import LeanBatfishLib

/-!
# Policies whose first statement rejects a prefix list

A routing policy whose statements are `if (match prefix-list L) then return false else ...`
rejects every route whose network `L` permits, whatever its other attributes; so does an
import over a session with such an import policy.
-/

set_option linter.unusedSimpArgs false

namespace FatTreeTrial

open LeanBatfish LeanBatfish.Policy

theorem exec_first {ctx : Context} {rest : Array Statement}
    {name : String} {l : RouteFilterList}
    (hl : ctx.config.routeFilterLists.find? name = some l)
    (hp : l.permits ctx.original.network = true) (n : Nat) (s : State) :
    exec (n + 8) (.ifThen (.matchPrefixSet (.named name)) #[.traceable #[.static .returnFalse]] rest)
      ctx s = .ok ({ ret := true, value := false }, s) := by
  simp only [exec, eval, execAll, staticStatement]
  simp [readThe, MonadReaderOf.read, ← Array.forIn_toList, hl, hp, bind, StateT.bind,
    ReaderT.bind, pure, StateT.pure, ReaderT.pure, Except.bind, Except.pure, read,
    MonadReader.read, ReaderT.read]

theorem process_rejects {ctx : Context} {pol : RoutingPolicy} {rest : Array Statement}
    {name : String} {l : RouteFilterList}
    (hpol : pol.statements =
      #[.ifThen (.matchPrefixSet (.named name)) #[.traceable #[.static .returnFalse]] rest])
    (hl : ctx.config.routeFilterLists.find? name = some l)
    (hp : l.permits ctx.original.network = true) {out : Route} {o : Outcome}
    (h : process ctx pol out = .ok o) : o.accepted = false := by
  unfold process at h
  rw [show policyFuel = 255 + 1 from rfl] at h
  simp only [callPolicy, hpol] at h
  simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil] at h
  rw [show (255 : Nat) = 247 + 8 from rfl] at h
  simp [exec_first hl hp, bind, StateT.bind, ReaderT.bind, pure, StateT.pure, ReaderT.pure,
    Except.bind, Except.pure, StateT.run, ReaderT.run] at h
  subst h; rfl

/-- The shape of a policy that first rejects the networks of prefix list `name`. -/
def firstRejects (pol : RoutingPolicy) (name : String) : Bool :=
  match pol.statements.toList with
  | [.ifThen (.matchPrefixSet (.named n)) ts _] =>
    n == name && (match ts.toList with
      | [.traceable inner] => (match inner.toList with
        | [.static .returnFalse] => true
        | _ => false)
      | _ => false)
  | _ => false

theorem firstRejects_shape {pol : RoutingPolicy} {name : String}
    (h : firstRejects pol name = true) : ∃ rest, pol.statements =
      #[.ifThen (.matchPrefixSet (.named name)) #[.traceable #[.static .returnFalse]] rest] := by
  unfold firstRejects at h
  generalize pol.statements = S at h ⊢
  rcases S with ⟨L⟩
  split at h
  · rename_i n ts rest heq
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    rcases ts with ⟨T⟩
    split at h
    · rename_i inner hT
      rcases inner with ⟨I⟩
      split at h
      · rename_i hI
        refine ⟨rest, ?_⟩
        simp only [] at heq hT hI
        subst heq hT hI
        rfl
      · cases h
    · cases h
  · cases h


/-- An import over a session whose import policy first rejects the networks of a prefix list
`name` that permits `x.network` gives no route. -/
theorem importRoute_rejects {c : Configuration} {s : Bgp.Session} {x z : Route}
    {pn name : String} {pol : RoutingPolicy} {l : RouteFilterList}
    (hpn : s.localEnd.af.importPolicy = some pn) (hpol : c.routingPolicies.find? pn = some pol)
    (hshape : firstRejects pol name = true) (hl : c.routeFilterLists.find? name = some l)
    (hp : l.permits x.network = true) (h : Bgp.importRoute c s x = .ok (some z)) : False := by
  obtain ⟨rest, hst⟩ := firstRejects_shape hshape
  unfold Bgp.importRoute at h
  cases hb : x.bgp with
  | none => simp [hb, pure, Except.pure, bind, Except.bind] at h
  | some attrs =>
    cases hc : Bgp.AsPath.containsAs attrs.asPath s.localAs with
    | true => simp [hb, hc, pure, Except.pure, bind, Except.bind] at h
    | false =>
      cases hn : x.nextHopIp? with
      | none => simp [hb, hc, hn, pure, Except.pure, bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw] at h
      | some nh =>
        simp only [hb, hc, hn, hpn, Option.bind_some, hpol, pure, Except.pure, bind, Except.bind,
          Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · cases h
        · rename_i o ho
          have := process_rejects (ctx := Bgp.policyContext c s .in x) hst hl hp ho
          rw [this] at h
          simp at h

end FatTreeTrial
