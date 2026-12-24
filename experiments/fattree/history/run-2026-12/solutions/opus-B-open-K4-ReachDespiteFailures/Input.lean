import experiments.fattree.runs.trial.Wan

/-!
# Announcements that the import policy rejects change nothing

A router's update with an input is its update with the input's routes for `n` left out, when
every session with a peer outside the network imports through a policy that rejects `n`
(`wanShape`).
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Policy

theorem importRoute_rejected {c : Configuration} {s : Bgp.Session} {x z : Route}
    {P : RoutingPolicy} {nm : String} {l : RouteFilterList}
    (hpol : s.localEnd.af.importPolicy.bind c.routingPolicies.find? = some P)
    (hs : wanShape P = some nm) (hl : c.routeFilterLists.find? nm = some l)
    (hp : l.permits x.network = true) (h : Bgp.importRoute c s x = .ok (some z)) : False := by
  unfold Bgp.importRoute at h
  repeat' split at h
  all_goals try (simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h; done)
  all_goals try (rename_i hnone; rw [hpol] at hnone; cases hnone; done)
  all_goals
    rename_i P' hP'
    rw [hpol] at hP'
    cases hP'
    simp only [] at h
    obtain ⟨o, ho, h⟩ := bind_ok h
    have := process_rejected (ctx := Bgp.policyContext c s .in x) hs hl hp ho
    simp [this, pure, Except.pure] at h


theorem collect_filter {α β : Type} (q : α → Bool) (f : α → EvalM (Array β)) :
    ∀ (l : List α), (∀ a ∈ l, q a = false → f a = pure #[]) →
      Router.collect l f = Router.collect (l.filter q) f
  | [], _ => rfl
  | a :: as, h => by
    have ih := collect_filter q f as fun b hb => h b (List.mem_cons_of_mem _ hb)
    by_cases ha : q a = true
    · simp only [Router.collect, List.filter_cons, ha, ↓reduceIte, ih]
    · have hf := h a List.mem_cons_self (by simpa using ha)
      simp only [Router.collect, List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte, hf, ih]
      simp [bind, Except.bind, pure, Except.pure]
      split <;> simp_all

/-- The check on a router: every session with a peer outside the network imports through a
policy that rejects `n`. -/
def wanRejectsB (r : Router) (n : Prefix) : Bool :=
  r.externalPeers.all fun (_, s) =>
    match s.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
    | some P => match wanShape P with
      | some nm => match r.config.routeFilterLists.find? nm with
        | some l => l.permits n
        | none => false
      | none => false
    | none => false

theorem bgpStep_filter {net : Array Router} {r : Router} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {n : Prefix}
    (hc : wanRejectsB r n = true) {D : Array String} (hok : PoliciesOk r.config D)
    (hin : ∀ a ∈ input, a.2.nextHopIp?.isSome = true) :
    r.bgpStep net X old oldMain input =
      r.bgpStep net X old oldMain (input.filter fun a => a.2.network != n) := by
  unfold Router.bgpStep
  rw [Array.toList_filter]
  cases hbgp : r.bgp with
  | none => rfl
  | some p =>
  simp only []
  rw [collect_filter (fun a : Ip × Route => a.2.network != n) _ input.toList]
  intro a ha hq
  simp only [bne_eq_false_iff_eq] at hq
  obtain ⟨ip, x⟩ := a
  simp only at hq ⊢
  split
  · rfl
  · rename_i ip' s hfind
    have hmem := Array.mem_of_find?_eq_some hfind
    simp only [wanRejectsB, Array.all_eq_true'] at hc
    have hs := hc _ hmem
    simp only at hs
    split at hs
    · rename_i P hP
      split at hs
      · rename_i nm hnm
        split at hs
        · rename_i l hl
          cases him : Bgp.importRoute r.config s x with
          | error e =>
            obtain ⟨_, hv⟩ := importRoute_ok (s := s) hok (hin _ (Array.mem_toList_iff.mp ha))
            rw [him] at hv; cases hv
          | ok o =>
            cases o with
            | none => rfl
            | some z => exact (importRoute_rejected hP hnm hl (hq ▸ hs) him).elim
        · cases hs
      · cases hs
    · cases hs

end FatTree.Open.K4.Sol
