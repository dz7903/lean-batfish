import LeanBatfishLib.Lemmas.Forwarding.Usable

/-!
# Routes stay usable for forwarding

A method for invariants: if every router passes `fwdRouterB` and peers outside the network
announce only routes usable for forwarding, no router ever holds a route marked
`nonForwarding` (`allFwd_always`).
-/

namespace LeanBatfish.Model

/-- Every router passes `fwdRouterB`, and is at its index. -/
def Network.forwardingCheck (N : Network) : Bool :=
  (List.range N.size).all fun i =>
    match N.routers[i]? with
    | some r => r.index == i && fwdRouterB r
    | none => true

/-- **Routes stay usable for forwarding.** If the check passes and peers outside the network
announce only routes not marked `nonForwarding`, then whatever the schedule, no router ever
holds a route marked `nonForwarding`. -/
theorem allFwd_always (N : Network) (hc : N.forwardingCheck = true)
    (ψ : Theory.Schedule N.size) (env : N.system.Env)
    (henv : ∀ t (i : Fin N.size), ∀ a ∈ (show Input from env t i), Fwd a.2)
    (t : Nat) (i : Fin N.size) : AllFwd (N.system.run ψ env N.init t i) := by
  refine N.system.run_invariant_adm (fun _ (x : Input) => ∀ a ∈ x, Fwd a.2)
    (fun _ x => AllFwd x) N.init (fun _ => by simp [AllFwd, Every, RouterState.routes, Network.init])
    ?_ ψ env henv t i
  intro j Y x hx hY
  have hstates : ∀ k, AllFwd (N.states Y k) := by
    intro k
    by_cases hks : k < N.size
    · have e : N.states Y k = Y ⟨k, hks⟩ := dite_eq_left_of_eq_true (eq_true hks)
      rw [e]; exact hY _
    · have e : N.states Y k = {} := dite_eq_right_of_eq_false (eq_false hks)
      rw [e]; simp [AllFwd, Every, RouterState.routes]
  have hcj : N.routers[j].index = j ∧ fwdRouterB N.routers[j] = true := by
    have hc' : ∀ x, x < N.size → (match N.routers[x]? with
        | some r => r.index == x && fwdRouterB r
        | none => true) = true := by simpa [Network.forwardingCheck] using hc
    have := hc' j j.isLt
    simp only [Array.getElem?_eq_getElem j.isLt, Bool.and_eq_true, beq_iff_eq] at this
    exact this
  -- IPsec sessions do not hold routes: what counts is the routing update.
  show AllFwd (N.routers[j].updateRoutes N.routers (N.states Y) x)
  unfold Router.updateRoutes
  split
  · rename_i st hst
    exact step_fwd hst hcj.2 hstates hx
  · rw [hcj.1]; exact hstates j

end LeanBatfish.Model
