import experiments.fattree.spec.exits.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.SymExec
import experiments.fattree.runs.trial.StepOk2

/-!
# The fat tree with 4 pods: roles, knowledge of routes, and checks by evaluation
-/

namespace FatTreeProof

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy FatTree

abbrev N : Network := FatTree.Exits.K4.network

/-- The tier of router `i`: 0 edge, 1 aggregation, 2 core. -/
def roleOf (i : Nat) : Nat := if i < 8 then 1 else if i < 12 then 2 else 0

/-- What is known of the tenants of a route, from the mask of the tenants `S`. -/
def tenantKnow (ms : List Bool) : List (Community × Bool) :=
  (List.range 8).map fun t => (tenantTag (t + 1), ms.getD t false)

/-- What is known of the communities of a route for `p` at a router of tier `role`. -/
def Kc (ms : List Bool) (role : Nat) : List (Community × Bool) :=
  tenantKnow ms ++ [(Bgp.noExport, false), (Bgp.noAdvertise, false), (externalTag, true),
    (downTag, decide (role ≠ 2))]

/-- What is known of the communities of an announcement of `p` by the WAN. -/
def Kwan (ms : List Bool) : List (Community × Bool) :=
  tenantKnow ms ++ [(Bgp.noExport, false), (Bgp.noAdvertise, false), (externalTag, false),
    (downTag, false)]

def lastComm : List W → Option (Array Community)
  | [] => none
  | .comm cs :: rest => (lastComm rest).getD cs |> some
  | _ :: rest => lastComm rest

/-- Knowledge after writes, for a policy whose output starts with the input's communities. -/
def afterK (K : List (Community × Bool)) (ws : List W) : List (Community × Bool) :=
  match lastComm ws with
  | none => K
  | some cs => K.map fun (c, b) => (c, b || cs.contains c)

/-- `K'` knows at least what `K` says. -/
def entails (K' K : List (Community × Bool)) : Bool :=
  K.all fun (c, b) => (K'.find? (·.1 == c)).map (·.2) == some b

def coreAS : List Nat := [4200100000, 4200100001, 4200100002, 4200100003]

/-- The ASes a route for `p` may carry at a router of tier `role`. -/
def asOk (role : Nat) (a : Nat) : Bool :=
  if role = 2 then decide (a < 4200000000)
  else if role = 1 then decide (a < 4200000000) || coreAS.contains a
  else true

/-- The AS that a sender of tier `rk` adds keeps the receiver of tier `ri` within `asOk`. -/
def asStep (rk ri : Nat) (localAs : Nat) : Bool :=
  (rk == 2 && ri == 1 && coreAS.contains localAs) || ri == 0

/-- What router `i` keeps of a route for `p` sent over link `l`, for the tenant mask `ms`: if the
sender's export and `i`'s import accept it, the result is known as a route of `i`'s tier. -/
def sessCheck (ms : List Bool) (i : Nat) (l : BgpLink) : Bool :=
  let k := l.sender
  let kr := N.routers[k]!
  let ir := N.routers[i]!
  let s := l.session.reverse
  let Kx : Know := ⟨kr.config, Kc ms (roleOf k), []⟩
  match kr.config.routingPolicies.find? s.localEnd.af.exportPolicy with
  | none => false
  | some pol =>
    match symCall Kx policyFuel pol with
    | none => false
    | some (r, ws) => !r.value || (
        let Ky : Know := ⟨ir.config, afterK Kx.comms ws, []⟩
        match l.session.localEnd.af.importPolicy.bind ir.config.routingPolicies.find? with
        | none => false
        | some ipol =>
          match symCall Ky policyFuel ipol with
          | none => false
          | some (r2, ws2) => !r2.value ||
              (entails (afterK Ky.comms ws2) (Kc ms (roleOf i)) && asStep (roleOf k) (roleOf i) s.localAs))

/-- The import of an announcement of `p` from the WAN at core `i`. -/
def wanCheck (ms : List Bool) (i : Nat) (e : Ip × Bgp.Session) : Bool :=
  let ir := N.routers[i]!
  let K : Know := ⟨ir.config, Kwan ms, ["FABRIC"]⟩
  match e.2.localEnd.af.importPolicy.bind ir.config.routingPolicies.find? with
  | none => false
  | some ipol =>
    match symCall K policyFuel ipol with
    | none => false
    | some (r, ws) => r.value && entails (afterK K.comms ws) (Kc ms 2)

/-- All lists of `n` booleans. -/
def allBL : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBL n).flatMap fun l => [false :: l, true :: l]

theorem mem_allBL : ∀ (n : Nat) (l : List Bool), l.length = n → l ∈ allBL n := by
  intro n
  induction n with
  | zero => intro l h; simp at h; subst h; simp [allBL]
  | succ n ih =>
    intro l h
    cases l with
    | nil => simp at h
    | cons b l =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [allBL, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨l, ih l h, by cases b <;> simp⟩

/-- The nonempty tenant masks. -/
def masks : List (List Bool) := (allBL 8).filter (·.any id)


/-- Over link `l` into router `i`, the sender's export and `i`'s import accept a route for `p` of
the sender's tier, and `i`'s AS is not on its path. -/
def liveCheck (ms : List Bool) (i : Nat) (l : BgpLink) : Bool :=
  let k := l.sender
  let kr := N.routers[k]!
  let ir := N.routers[i]!
  let s := l.session.reverse
  let Kx : Know := ⟨kr.config, Kc ms (roleOf k), []⟩
  match kr.config.routingPolicies.find? s.localEnd.af.exportPolicy with
  | none => false
  | some pol =>
    match symCall Kx policyFuel pol with
    | none => false
    | some (r, ws) => r.value && (
        let Ky : Know := ⟨ir.config, afterK Kx.comms ws, []⟩
        match l.session.localEnd.af.importPolicy.bind ir.config.routingPolicies.find? with
        | none => false
        | some ipol =>
          match symCall Ky policyFuel ipol with
          | none => false
          | some (r2, _) => r2.value &&
              decide (4200000000 ≤ l.session.localAs) && !coreAS.contains l.session.localAs &&
              l.session.localAs != s.localAs && (roleOf k == 2 || roleOf k == 1))

/-- The links into `i` that carry a route for `p` whatever the tenants. -/
def liveLinks (i : Nat) : List Nat :=
  (N.routers[i]!.bgpLinks.toList.filter fun l => masks.all fun ms => liveCheck ms i l).map (·.sender)

end FatTreeProof
