import LeanBatfish

/-!
# Residual programs of routing policies

Running a routing policy on a route depends on the configuration, the session and the policy's
text, which are literals, and on the route, which is a variable in a verification condition. A
*residual program* is what is left of a run once everything that depends only on the literals
has been computed: a decision tree (`Tree`) whose tests (`Cond`) read attributes of the route
and whose actions (`Act`) write them. Tests, actions and trees are first-order data, so that a
residual program computed by compiled code can be written out as a literal term and compared
(`DecidableEq`); their meanings (`Cond.holds`, `Act.apply`, `Tree.den`) are plain functions of
the route that unfold by definition.

`LeanBatfishLib.Smt.Staged.Resolve` computes residual programs, `Sound` proves them equal to
the interpreter's runs.
-/

namespace LeanBatfish.Staged

open LeanBatfish LeanBatfish.Policy Lean

/-! ## Communities -/

/-- A community set computed from the input set: the residual of a `CommunitySetExpr`. `nil`
and `cons` list the parts of a `union`. -/
inductive CSet where
  | input
  | lit (cs : Array Community)
  | nil
  | cons (hd tl : CSet)
  | union (parts : CSet)
  deriving DecidableEq, Inhabited, Repr, ToExpr

/-- The community set of a residual set expression on input `i`. `nil` and `cons` give the
communities of the parts, in order, as a set that is not normalized; `union` normalizes it. -/
def CSet.eval : CSet → CommunitySet → CommunitySet
  | .input, i => i
  | .lit cs, _ => .ofArray cs
  | .nil, _ => ⟨#[]⟩
  | .cons h t, i => ⟨(h.eval i).toArray ++ (t.eval i).toArray⟩
  | .union p, i => .ofArray (p.eval i).toArray

/-- A test of a community set: the residual of a `CommunitySetMatchExpr`. -/
inductive CTest where
  | has (c : Community)
  | tt
  | ff
  | and (a b : CTest)
  | or (a b : CTest)
  | not (a : CTest)
  | ite (c t f : CTest)
  deriving DecidableEq, Inhabited, Repr, ToExpr

def CTest.holds : CTest → CommunitySet → Bool
  | .has c, s => s.contains c
  | .tt, _ => true
  | .ff, _ => false
  | .and a b, s => a.holds s && b.holds s
  | .or a b, s => a.holds s || b.holds s
  | .not a, s => !a.holds s
  | .ite c t f, s => if c.holds s then t.holds s else f.holds s

/-! ## AS paths -/

/-- `regexFind` when the regex parses (the resolver checks that it does). -/
def regexFound (regex : String) (input : String) : Bool :=
  match Regex.parse regex with
  | .ok r => r.find input
  | .error _ => false

/-- A test of an AS path: the residual of an AS-path access list or of an `AsPathMatchExpr`.
`acl` is a line of an access list: if the regex is found the line decides, otherwise the rest
does. -/
inductive PTest where
  | regex (re : String)
  | ff
  | or (a b : PTest)
  | acl (re : String) (permit : Bool) (rest : PTest)
  deriving DecidableEq, Inhabited, Repr, ToExpr

def PTest.holds : PTest → AsPath → Bool
  | .regex re, p => regexFound re p.render
  | .ff, _ => false
  | .or a b, p => a.holds p || b.holds p
  | .acl re permit rest, p => if regexFound re p.render then permit else rest.holds p

/-! ## Tests and actions -/

deriving instance DecidableEq for RouteFilterLine
deriving instance DecidableEq for RouteFilterList

/-- A test of the route a policy runs on (`orig`) or of the route it writes (`out`): the
residual of a boolean expression that reads route attributes. `useOut` says that the attribute
is read from the output route (Juniper), otherwise from the original. -/
inductive Cond where
  | prefixIn (space : PrefixSpace)
  | filterPermits (l : RouteFilterList)
  | protocolIn (ps : Array RoutingProtocol)
  | srcProtocolIn (ps : Array RoutingProtocol)
  | tagCmp (useOut : Bool) (c : IntComparator) (v : Int)
  | metricBig (useOut : Bool)
  | metricCmp (useOut : Bool) (c : IntComparator) (v : Int)
  | lpCmp (useOut : Bool) (c : IntComparator) (v : Int)
  | comm (useOut : Bool) (cs : CSet) (t : CTest)
  /-- An AS-path test of `MatchAsPath`: false on a route without BGP attributes. -/
  | path (useOut : Bool) (t : PTest)
  /-- An AS-path test of `LegacyMatchAsPath`: `useOut = some b` reads the output route's path
  when `b`, the empty path otherwise; `none` reads the original route's. -/
  | legacyPath (useOut : Option Bool) (t : PTest)
  | ifaceIn (useOut : Bool) (names : Array String)
  | clusterLen (useOut : Bool) (c : IntComparator) (n : Int)
  | classful
  deriving DecidableEq, Inhabited, Repr, ToExpr

def Cond.holds : Cond → Route → Route → Bool
  | .prefixIn space, orig, _ => space.containsPrefix orig.network
  | .filterPermits l, orig, _ => l.permits orig.network
  | .protocolIn ps, orig, _ => ps.contains orig.protocol
  | .srcProtocolIn ps, orig, _ =>
    match orig.bgp.bind (·.srcProtocol) with
    | some p => ps.contains p
    | none => false
  | .tagCmp useOut c v, orig, out => c.apply (if useOut then out.tag else orig.tag) v
  | .metricBig useOut, orig, out => decide ((if useOut then out.metric else orig.metric) ≥ 2 ^ 31)
  | .metricCmp useOut c v, orig, out => c.apply (if useOut then out.metric else orig.metric) v
  | .lpCmp useOut c v, orig, out =>
    if useOut then c.apply out.localPreference v
    else if orig.isBgpRoute then
      match orig.bgp.map (·.localPreference) with
      | some lp => c.apply lp v
      | none => false
    else false
  | .comm useOut cs t, orig, out =>
    t.holds (cs.eval (if useOut then out.communities else orig.communities))
  | .path useOut t, orig, out =>
    if useOut then t.holds out.asPath
    else match orig.bgp.map (·.asPath) with
      | some p => t.holds p
      | none => false
  | .legacyPath useOut t, orig, out =>
    match useOut with
    | some true => t.holds out.asPath
    | some false => t.holds #[]
    | none => t.holds orig.asPath
  | .ifaceIn useOut names, orig, out =>
    let iface := if useOut then out.nextHopInterface else orig.nextHopInterface
    iface != NextHop.unsetInterfaceName && names.contains iface
  | .clusterLen useOut c n, orig, out =>
    c.apply (if useOut then (out.bgp.map (·.clusterList.size)).getD 0
      else (orig.bgp.map (·.clusterList.size)).getD 0) n
  | .classful, orig, _ => decide ((orig.network.len.val : Int) ≤ classSize orig.network.addr)

/-- A write to the output route: the residual of a statement that sets an attribute, with the
value it sets already computed. -/
inductive Act where
  | setLocalPref (v : Nat)
  | setMetric (v : Nat)
  | setTag (v : Int)
  | setWeight (v : Nat)
  | setOrigin (o : OriginType)
  | setNextHop (nh : NextHop)
  | setAdmin (v : Nat)
  | setComm (useOut : Bool) (cs : CSet)
  | prepend (asns : Array Nat)
  | setOspfType (t : OspfMetricType)
  deriving DecidableEq, Inhabited, Repr, ToExpr

def Act.apply : Act → Route → Route → Route
  | .setLocalPref v, _, out => out.modifyBgp ({ · with localPreference := v })
  | .setMetric v, _, out => { out with metric := v }
  | .setTag v, _, out => { out with tag := v }
  | .setWeight v, _, out => out.modifyBgp ({ · with weight := v })
  | .setOrigin o, _, out => out.modifyBgp ({ · with originType := o })
  | .setNextHop nh, _, out => { out with nextHop := nh }
  | .setAdmin v, _, out => { out with admin := v }
  | .setComm useOut cs, orig, out =>
    out.modifyBgp ({ · with
      communities := cs.eval (if useOut then out.communities else orig.communities) })
  | .prepend asns, _, out =>
    out.modifyBgp ({ · with asPath := asns.map AsSet.single ++ out.asPath })
  | .setOspfType t, _, out => { out with ospfMetricType := some t }

/-! ## Decision trees -/

/-- A residual program with results in `α`: tests of the route, writes to the output route,
failures, and `unsupported` where the resolver met a construct it does not handle (the tree
then says nothing about the run). -/
inductive Tree (α : Type) where
  | ret (a : α)
  | fail (msg : String)
  | ite (c : Cond) (t f : Tree α)
  | act (a : Act) (k : Tree α)
  | unsupported (why : String)
  deriving DecidableEq, Inhabited, Repr, ToExpr

namespace Tree

variable {α β : Type}

def bind : Tree α → (α → Tree β) → Tree β
  | .ret a, k => k a
  | .fail m, _ => .fail m
  | .ite c t f, k => .ite c (t.bind k) (f.bind k)
  | .act a t, k => .act a (t.bind k)
  | .unsupported w, _ => .unsupported w

instance : Monad Tree where
  pure := .ret
  bind := bind

def map (g : α → β) (t : Tree α) : Tree β := t.bind fun a => .ret (g a)

/-- Whether the resolver handled every construct. -/
def supported : Tree α → Bool
  | .ret _ | .fail _ => true
  | .ite _ t f => t.supported && f.supported
  | .act _ k => k.supported
  | .unsupported _ => false

/-- The run of a residual program on the original route `orig`, starting from the output
route `out`: the result and the output route, an error, or `none` as error where the tree is
`unsupported`. -/
def den : Tree α → Route → Route → Except (Option String) (α × Route)
  | .ret a, _, out => .ok (a, out)
  | .fail m, _, _ => .error (some m)
  | .ite c t f, orig, out => if c.holds orig out then t.den orig out else f.den orig out
  | .act a k, orig, out => k.den orig (a.apply orig out)
  | .unsupported _, _, _ => .error none

/-- The verification condition of a residual program: `Q` holds of every result, `E` of every
failure. -/
def vc : Tree α → Route → Route → (α → Route → Prop) → (String → Prop) → Prop
  | .ret a, _, out, Q, _ => Q a out
  | .fail m, _, _, _, E => E m
  | .ite c t f, orig, out, Q, E =>
    (c.holds orig out = true → t.vc orig out Q E) ∧ (c.holds orig out = false → f.vc orig out Q E)
  | .act a k, orig, out, Q, E => k.vc orig (a.apply orig out) Q E
  | .unsupported _, _, _, _, _ => False

theorem den_bind (t : Tree α) (k : α → Tree β) (orig out : Route) :
    (t.bind k).den orig out = (t.den orig out >>= fun p => (k p.1).den orig p.2) := by
  induction t generalizing out with
  | ret a => rfl
  | fail m => rfl
  | ite c t f iht ihf =>
    simp only [bind, den]
    split
    · exact iht out
    · exact ihf out
  | act a t ih => exact ih _
  | unsupported w => rfl

theorem vc_den {t : Tree α} {orig out : Route} {Q : α → Route → Prop} {E : String → Prop}
    (h : t.vc orig out Q E) :
    match t.den orig out with
    | .ok p => Q p.1 p.2
    | .error (some m) => E m
    | .error none => False := by
  induction t generalizing out with
  | ret a => exact h
  | fail m => exact h
  | ite c t f iht ihf =>
    simp only [den]
    cases hc : c.holds orig out
    · simpa using ihf (h.2 hc)
    · simpa using iht (h.1 hc)
  | act a t ih => exact ih h
  | unsupported w => exact h

end Tree

end LeanBatfish.Staged
