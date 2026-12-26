import LeanBatfish
import experiments.fattree.spec.Spec

/-!
# A model of the route maps of the fat trees

Batfish turns a Cisco route map into nested `If`s whose guards match community lists, whose
branches set the local preference, the MED or (additively) communities, and return. The
interpreter (`LeanBatfish.Policy.exec` and friends) runs such a policy on a route; here
`mExec` and friends compute the same outcome from much less: which of the communities that
policies test (`kSet`: the tenants' tags, `downTag`, `externalTag`) the route carries, and an
answer for every prefix-list match. The outcome is a `Result` and an `EffD`, the attributes the
policy writes.

`model_sound` proves that when the model gives an answer, the interpreter gives the same, on
every route with those communities, from every state with the default flags.
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Policy FatTree

/-- The communities the fat trees' policies test. -/
def kSet : List Community :=
  Bgp.noExport :: Bgp.noAdvertise :: downTag :: externalTag :: (List.range 8).map (tenantTag ∘ (· + 1))

/-- What a policy writes: the local preference, the MED, and communities added to those the
route arrived with. -/
structure EffD where
  lp : Option Nat := none
  metric : Option Nat := none
  lit : Option CommunitySet := none

def EffD.then (e1 e2 : EffD) : EffD :=
  ⟨e2.lp <|> e1.lp, e2.metric <|> e1.metric, e2.lit <|> e1.lit⟩

/-- The output route `o` after the writes `e`, for a route that arrived with communities
`C`. -/
def EffD.apply (C : CommunitySet) (e : EffD) (o : Route) : Route :=
  { o with
    metric := e.metric.getD o.metric
    bgp := o.bgp.map fun b => { b with
      localPreference := e.lp.getD b.localPreference
      communities := match e.lit with
        | some L => CommunitySet.ofArray ((#[] ++ C.toArray) ++ L.toArray)
        | none => b.communities } }

theorem EffD.apply_none (C : CommunitySet) (o : Route) : EffD.apply C {} o = o := by
  cases o with
  | mk n nh pr ad me tg nr nf rc sp bgp omt os gen ia =>
    cases bgp <;> simp [EffD.apply]

theorem EffD.apply_then (C : CommunitySet) (e1 e2 : EffD) (o : Route) :
    (e1.then e2).apply C o = e2.apply C (e1.apply C o) := by
  obtain ⟨lp1, m1, l1⟩ := e1
  obtain ⟨lp2, m2, l2⟩ := e2
  cases o with
  | mk n nh pr ad me tg nr nf rc sp bgp omt os gen ia =>
    cases bgp <;> cases lp1 <;> cases lp2 <;> cases m1 <;> cases m2 <;> cases l1 <;> cases l2 <;>
      simp [EffD.apply, EffD.then]

/-- The flags of a state the model assumes: no intermediate attributes, default actions
*reject*. -/
def Flags (s : State) : Prop :=
  s.writeToIntermediate = false ∧ s.readFromIntermediate = false ∧
  s.localDefaultAction = false ∧ s.defaultAction = false

/-- `m` returns `a` and writes `e`, from every state with the default flags. -/
def Det {α : Type} (m : PolicyM α) (ctx : Context) (a : α) (e : EffD) : Prop :=
  ∀ s : State, Flags s →
    m ctx s = .ok (a, { s with output := e.apply ctx.original.communities s.output })

theorem det_pure {α : Type} (ctx : Context) (a : α) : Det (pure a : PolicyM α) ctx a {} := by
  intro s _
  rw [EffD.apply_none]
  rfl

theorem det_bind {α β : Type} {m : PolicyM α} {k : α → PolicyM β} {ctx : Context} {a : α}
    {b : β} {e1 e2 : EffD} (hm : Det m ctx a e1) (hk : Det (k a) ctx b e2) :
    Det (m >>= k) ctx b (e1.then e2) := by
  intro s hs
  have h1 := hm s hs
  have hs' : Flags { s with output := e1.apply ctx.original.communities s.output } := hs
  have h2 := hk _ hs'
  show (m ctx s >>= fun (p : α × State) => k p.1 ctx p.2) = _
  rw [h1]
  show k a ctx _ = _
  rw [h2, EffD.apply_then]

/-! ## The model -/

/-- A community set match expression the policies use: a reference to a community list, which
is either one community or an ACL of communities. -/
def mCommunity : CommunityMatchExpr → Option Community
  | .is c => if kSet.contains c then some c else none
  | _ => none

def mCsmBody (bits : List Community) : CommunitySetMatchExpr → Option Bool
  | .hasCommunity m => (mCommunity m).map bits.contains
  | .acl lines => lines.toList.foldr (init := some false) fun (action, e) rest =>
    match e with
    | .hasCommunity m => (mCommunity m).bind fun c =>
      if bits.contains c then some (action == .permit) else rest
    | _ => none
  | _ => none

def mCsm (c : Configuration) (bits : List Community) : CommunitySetMatchExpr → Option Bool
  | .reference name => (c.communitySetMatchExprs.find? name).bind (mCsmBody bits)
  | _ => none

def mStatic : StaticStatementType → Option Result
  | .returnTrue => some { ret := true, value := true }
  | .returnFalse => some { ret := true, value := false }
  | .exitAccept => some { exit := true, value := true }
  | .exitReject => some { exit := true, value := false }
  | .returnLocalDefaultAction => some { ret := true, value := false }
  | _ => none

/-- The answers the model needs about the route: its communities among `kSet`, and the
value of every prefix-list match. -/
structure MCtx where
  config : Configuration
  bits : List Community
  pfx : Bool

mutual

def mExecAll (m : MCtx) : Nat → List Statement → Option (Option Result × EffD)
  | _, [] => some (none, {})
  | fuel, st :: rest => do
    let (r, e1) ← mExec m fuel st
    if r.exit || r.ret then return (some r, e1)
    let (o, e2) ← mExecAll m fuel rest
    return (o, e1.then e2)

def mCallL (m : MCtx) : Nat → List Statement → Option (Result × EffD)
  | _, [] => some ({ fallThrough := true, value := false }, {})
  | fuel, st :: rest => do
    let (r, e1) ← mExec m fuel st
    if r.exit then return (r, e1)
    if r.ret then return ({ r with ret := false }, e1)
    let (o, e2) ← mCallL m fuel rest
    return (o, e1.then e2)

def mExec (m : MCtx) : Nat → Statement → Option (Result × EffD)
  | 0, _ => none
  | fuel + 1, st => match st with
    | .static t => (mStatic t).map (·, {})
    | .ifThen g ts fs => do
      let (gr, e1) ← mEval m fuel g
      if gr.exit then return (gr, e1)
      let (o, e2) ← mExecAll m (fuel - 1) (if gr.value then ts else fs).toList
      if fuel = 0 then none
      return (o.getD { fallThrough := true }, e1.then e2)
    | .comment => some ({}, {})
    | .setLocalPreference (.literal v) => some ({}, { lp := some (toU32 v) })
    | .setMetric (.literal v) => some ({}, { metric := some v.toNat })
    | .setCommunities (.union es) =>
      match es.toList with
      | [.input, .literal L] => some ({}, { lit := some (.ofArray L) })
      | _ => none
    | .traceable inner => do
      if fuel = 0 then none
      let (o, e) ← mExecAll m (fuel - 1) inner.toList
      return (o.getD { fallThrough := true }, e)
    | _ => none

def mConj (m : MCtx) : Nat → List BooleanExpr → Option (Result × EffD)
  | _, [] => some ({ value := true }, {})
  | fuel, c :: rest => do
    let (r, e1) ← mEval m fuel c
    if r.exit then return (r, e1)
    if !r.value then return ({ r with ret := false }, e1)
    let (o, e2) ← mConj m fuel rest
    return (o, e1.then e2)

def mEval (m : MCtx) : Nat → BooleanExpr → Option (Result × EffD)
  | 0, _ => none
  | fuel + 1, e => match e with
    | .static .true => some ({ value := true }, {})
    | .static .false => some ({ value := false }, {})
    | .call name => do
      let p ← m.config.routingPolicies.find? name
      if fuel = 0 then none
      let (r, e) ← mCallL m (fuel - 1) p.statements.toList
      return ({ r with ret := false }, e)
    | .conjunction es => mConj m fuel es.toList
    | .matchCommunities .input me => (mCsm m.config m.bits me).map fun v => ({ value := v }, {})
    | .matchPrefixSet (.named name) => do
      let _ ← m.config.routeFilterLists.find? name
      return ({ value := m.pfx }, {})
    | _ => none

end

def mCall (m : MCtx) (fuel : Nat) (p : RoutingPolicy) : Option (Result × EffD) :=
  match fuel with
  | 0 => none
  | fuel + 1 => mCallL m fuel p.statements.toList

end FatTreeProof
