import experiments.fattree.runs.trial.Defs

/-!
# What the cores import from the WAN, by the SMT solver

The cores' import policy `FROM-WAN` matches community lists of several entries, which the
staged resolver does not handle, and on which `route_vc` is slow. The policy interpreter is
unfolded on the literal configuration with the policy rewriting set, community acls of literal
communities become membership tests (`acl_cons`), and the program left, a tree of conditionals,
is split into branches (`tri_ite`), each a condition on the route's attributes for the solver.
-/

namespace FatTree.Exits.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Policy Std.WP

theorem acl_cons (ctx : CommunityContext) (f : Nat) (s : CommunitySet) (c : Community)
    (rest : List (LineAction × CommunitySetMatchExpr)) :
    CommunitySetMatchExpr.eval ctx (f + 3)
      (.acl (List.toArray ((LineAction.permit, CommunitySetMatchExpr.hasCommunity (.is c)) :: rest))) s =
      if s.contains c = true then pure true
      else CommunitySetMatchExpr.eval ctx (f + 3) (.acl rest.toArray) s := by
  rw [CommunitySetMatchExpr.eval.eq_9, CommunitySetMatchExpr.eval.eq_9, ← Array.forIn_toList,
    ← Array.forIn_toList, List.toList_toArray, List.toList_toArray]
  simp only [List.forIn_cons, CommunitySetMatchExpr.eval.eq_2,
      CommunityMatchExpr.eval.eq_2, anyM_is, toArray_contains, pure_bind]
  by_cases h : s.contains c = true
  · simp only [h, ↓reduceIte, pure_bind]; rfl
  · simp only [h, Bool.false_eq_true, ↓reduceIte, pure_bind]

theorem acl_nil (ctx : CommunityContext) (f : Nat) (s : CommunitySet) :
    CommunitySetMatchExpr.eval ctx (f + 1) (.acl (List.toArray [])) s = pure false := rfl

theorem tri_pure {α : Type} {a : α} {Q : α → Prop} {E : String → Prop} (h : Q a) :
    Triple (pure a : EvalM α) True Q E := by
  apply Triple.iff.mpr; intro _; exact h

theorem tri_ite {α : Type} {c : Prop} [Decidable c] {t e : EvalM α} {Q : α → Prop}
    {E : String → Prop} (ht : c → Triple t True Q E) (he : ¬ c → Triple e True Q E) :
    Triple (if c then t else e) True Q E := by
  by_cases h : c
  · rw [if_pos h]; exact ht h
  · rw [if_neg h]; exact he h

/-- The AS numbers of the cores. -/
def coreAses : List Nat := [4200100000, 4200100001, 4200100002, 4200100003]

/-- What a core may import from the WAN for the prefix, apart from tenants: an announcement
from the peer at `ip`, in order, for a prefix outside the fabric. -/
def Menu (c : Nat) (ip : Ip) (x : Route) : Prop :=
  x.nonRouting = false ∧ x.generated = false ∧ x.nextHop = .ip ip ∧
  (communitiesOf x).contains downTag = false ∧ (communitiesOf x).contains externalTag = false ∧
  (communitiesOf x).contains Bgp.noExport = false ∧
  (communitiesOf x).contains Bgp.noAdvertise = false ∧
  NoAs lowAses x ∧ NoAs coreAses x ∧
  (∀ l, snapshot.configs[c]!.routeFilterLists.find? "FABRIC" = some l → l.permits x.network = false)

/-- The tenants of a route. -/
def SameTenants (x z : Route) : Prop :=
  ∀ t ∈ [1, 2, 3, 4, 5, 6, 7, 8],
    (communitiesOf z).contains (tenantTag t) = (communitiesOf x).contains (tenantTag t)

/-- Some tenant. -/
def SomeTenant (x : Route) : Prop :=
  [1, 2, 3, 4, 5, 6, 7, 8].any (fun t => (communitiesOf x).contains (tenantTag t)) = true

/-- What a core's session with the WAN looks like. -/
structure WanSession (s : Bgp.Session) (asn : Nat) (lip rip : Ip) : Prop where
  localAs : s.localAs = asn
  isEbgp : s.isEbgp = true
  importPolicy : s.localEnd.af.importPolicy = some "FROM-WAN"
  rrClient : s.localEnd.af.routeReflectorClient = false
  admin : s.localEnd.process.ebgpAdminCost = 20
  remoteIp : s.remoteIp = rip
  forPolicy : s.forPolicy = { localAs := asn, remoteAs := 64500, localIp := lip, remoteIp := rip, isEbgp := true }

macro "wan_vc" c:num h:ident : tactic => `(tactic| (
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := $h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := x
  rcases bgp with _ | ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩
  all_goals simp only [Menu, SomeTenant, communitiesOf, Option.map_some, Option.getD_some,
    Option.map_none, Option.getD_none, NoAs, lowAses, coreAses, edgeAses, tenantTag,
    LeanBatfish.CommunitySet.contains_empty, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.append_nil, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
    implies_true, Nat.reduceMul, Nat.reduceAdd, and_true, downTag, externalTag,
    UInt32.reduceOfNat, Bool.true_eq_false, false_and, and_false, List.exists_mem_cons,
    List.exists_mem_nil, or_false, Bool.false_eq_true, exists_false, LeanBatfish.Smt.reduceClosed,
    Option.some.injEq, forall_eq', List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hx
  all_goals split_ands_at_hyps
  all_goals subst_vars
  all_goals simp only [Bgp.importRoute, Bgp.policyContext, h1, h2, h3, h4, h5, h6, h7,
    Option.bind_some, Bgp.adminCost, Route.nextHopIp?, map_pure, transfer_simp, policy_unfold,
    ↓reduceIte, LeanBatfish.Smt.reduceClosed, LeanBatfish.Smt.reduceClosedExtra, acl_cons, acl_nil,
    Bool.false_eq_true, *]
  all_goals generalize snapshot.configs[$c]! = cfg
  all_goals repeat' (first | (apply tri_ite <;> intro _) | apply tri_pure)
  all_goals simp only [pure, Except.pure, Option.some.injEq, forall_eq', reduceCtorEq,
    false_implies, implies_true, C, Base, NoAs, lowAses, edgeAses, communitiesOf, downTag,
    externalTag, tenantTag, SameTenants, UInt32.reduceOfNat, Nat.reduceLT, ↓reduceIte,
    List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
    List.forall_mem_cons, List.not_mem_nil, false_imp_iff, Nat.reduceMul, Nat.reduceAdd, and_true,
    Option.map_some, Option.getD_some, transfer_simp, LeanBatfish.Smt.reduceClosed, Bool.or_false,
    Bool.or_true, Bool.false_or, Bool.true_or, true_and, exists_eq_left', exists_false,
    not_true_eq_false, not_false_eq_true, false_and, and_false] at *
  all_goals crush))

theorem wan_keeps8 {s : Bgp.Session} (hs : WanSession s 4200100000 ⟨3323068416⟩ ⟨3323068417⟩) :
    ∀ x, Menu 8 ⟨3323068417⟩ x → Triple (Bgp.importRoute snapshot.configs[8]! s x) True
      (fun o => ∀ z, o = some z → C 8 z ∧ SameTenants x z) (fun _ => True) := by
  wan_vc 8 hs

theorem wan_delivers8 {s : Bgp.Session} (hs : WanSession s 4200100000 ⟨3323068416⟩ ⟨3323068417⟩) :
    ∀ x, Menu 8 ⟨3323068417⟩ x ∧ SomeTenant x → Triple (Bgp.importRoute snapshot.configs[8]! s x)
      True (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨3323068417⟩) (fun _ => False) := by
  wan_vc 8 hs


theorem wan_keeps9 {s : Bgp.Session} (hs : WanSession s 4200100001 ⟨3323068418⟩ ⟨3323068419⟩) :
    ∀ x, Menu 9 ⟨3323068419⟩ x → Triple (Bgp.importRoute snapshot.configs[9]! s x) True
      (fun o => ∀ z, o = some z → C 9 z ∧ SameTenants x z) (fun _ => True) := by
  wan_vc 9 hs

theorem wan_delivers9 {s : Bgp.Session} (hs : WanSession s 4200100001 ⟨3323068418⟩ ⟨3323068419⟩) :
    ∀ x, Menu 9 ⟨3323068419⟩ x ∧ SomeTenant x → Triple (Bgp.importRoute snapshot.configs[9]! s x)
      True (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨3323068419⟩) (fun _ => False) := by
  wan_vc 9 hs

theorem wan_keeps10 {s : Bgp.Session} (hs : WanSession s 4200100002 ⟨3323068420⟩ ⟨3323068421⟩) :
    ∀ x, Menu 10 ⟨3323068421⟩ x → Triple (Bgp.importRoute snapshot.configs[10]! s x) True
      (fun o => ∀ z, o = some z → C 10 z ∧ SameTenants x z) (fun _ => True) := by
  wan_vc 10 hs

theorem wan_delivers10 {s : Bgp.Session} (hs : WanSession s 4200100002 ⟨3323068420⟩ ⟨3323068421⟩) :
    ∀ x, Menu 10 ⟨3323068421⟩ x ∧ SomeTenant x → Triple (Bgp.importRoute snapshot.configs[10]! s x)
      True (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨3323068421⟩) (fun _ => False) := by
  wan_vc 10 hs

theorem wan_keeps11 {s : Bgp.Session} (hs : WanSession s 4200100003 ⟨3323068422⟩ ⟨3323068423⟩) :
    ∀ x, Menu 11 ⟨3323068423⟩ x → Triple (Bgp.importRoute snapshot.configs[11]! s x) True
      (fun o => ∀ z, o = some z → C 11 z ∧ SameTenants x z) (fun _ => True) := by
  wan_vc 11 hs

theorem wan_delivers11 {s : Bgp.Session} (hs : WanSession s 4200100003 ⟨3323068422⟩ ⟨3323068423⟩) :
    ∀ x, Menu 11 ⟨3323068423⟩ x ∧ SomeTenant x → Triple (Bgp.importRoute snapshot.configs[11]! s x)
      True (fun o => ∃ z, o = some z ∧ z.nextHop = .ip ⟨3323068423⟩) (fun _ => False) := by
  wan_vc 11 hs

end FatTree.Exits.K4.Sol
