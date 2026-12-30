import LeanBatfishLib.Lemmas.Model.Blocks

/-!
# Block sets: the routes each router can ever hold for a block

A method for invariants: given a block of networks and what peers outside the network may
announce in it (*menus*), compute for each router a finite set of routes (`Network.blockSets`,
by saturation), check it (`Network.blockCheck`: every router passes `blockRouterCheck`), and
conclude that, whatever the schedule, every router keeps the block in its set at every time
(`keepsBlock_always`). Together with `exports_inBlock`, this makes what a router can ever hold
or send in the block computable.
-/

namespace LeanBatfish.Model

open Reasoning Policy

/-- The checks on the network: every router passes `blockRouterCheck`, and is at its index.
-/
def Network.blockCheck (N : Network) (block : Prefix → Bool) (U : Nat → Array Route)
    (menu : Nat → Ip → Array Route) : Bool :=
  (List.range N.size).all fun i =>
    match N.routers[i]? with
    | some r => r.index == i && N.blockRouterCheck block U menu r
    | none => true

/-- **Routes for the block, at any time.** If the check passes and peers outside the network
announce in the block only routes of their menus, then whatever the schedule, every router `i`
keeps the block in `U i` at every time. -/
theorem keepsBlock_always (N : Network) (block : Prefix → Bool) (U : Nat → Array Route)
    (menu : Nat → Ip → Array Route) (hc : N.blockCheck block U menu = true)
    (ψ : Theory.Schedule N.size) (env : N.system.Env)
    (henv : ∀ t (i : Fin N.size), ∀ a ∈ (show Input from env t i), InBlock block a.2 → a.2 ∈ menu i a.1)
    (t : Nat) (i : Fin N.size) : KeepsBlock block (U i) (N.system.run ψ env N.init t i) := by
  refine N.system.run_invariant_adm
    (fun i (x : Input) => ∀ a ∈ x, InBlock block a.2 → a.2 ∈ menu i a.1)
    (fun i x => KeepsBlock block (U i) x) N.init (fun _ => keepsBlock_empty) ?_ ψ env henv t i
  intro j Y x hx hY
  have hstates : ∀ k, KeepsBlock block (U k) (N.states Y k) := by
    intro k
    by_cases hks : k < N.size
    · have e : N.states Y k = Y ⟨k, hks⟩ := dite_eq_left_of_eq_true (eq_true hks)
      rw [e]; exact hY _
    · have e : N.states Y k = {} := dite_eq_right_of_eq_false (eq_false hks)
      rw [e]; exact keepsBlock_empty
  have hcj : N.routers[j].index = j ∧ N.blockRouterCheck block U menu N.routers[j] = true := by
    have hc' : ∀ x, x < N.size → (match N.routers[x]? with
        | some r => r.index == x && N.blockRouterCheck block U menu r
        | none => true) = true := by simpa [Network.blockCheck] using hc
    have := hc' j j.isLt
    simp only [Array.getElem?_eq_getElem j.isLt, Bool.and_eq_true, beq_iff_eq] at this
    exact this
  obtain ⟨hidx, hcheck⟩ := hcj
  -- IPsec sessions do not hold routes: what counts is the routing update.
  show KeepsBlock block (U j) (N.routers[j].updateRoutes N.routers (N.states Y) x)
  unfold Router.updateRoutes
  split
  · rename_i st hst
    have := step_block hst hcheck (hidx ▸ hstates _) (by rw [hidx]; exact hx)
      (fun l _ => hstates _) (fun l _ => hstates _) (fun l _ => hstates _)
    rwa [hidx] at this
  · have := hstates j
    rwa [hidx, show N.states Y j = Y j from dite_eq_left_of_eq_true (eq_true j.isLt)] at *

/-! ## Computing the sets -/

/-- One round of saturation: what each router may hold in the block, given the sets `U`
(indexed by router): `U` itself, its base routes in the block, the menus imported, the block's routes of `U` redistributed
into BGP, and what each router's BGP neighbors send of theirs, imported. -/
def Network.blockRound (N : Network) (block : Prefix → Bool) (menu : Nat → Ip → Array Route)
    (U : Array (Array Route)) : Array (Array Route) :=
  N.routers.map fun r =>
    let own := U[r.index]?.getD #[]
    let inside (y : Route) : Bool := block y.network
    let take (e : EvalM (Option Route)) : Array Route := match e with
      | .ok (some y) => if inside y then #[y] else #[]
      | _ => #[]
    let fromMenus := r.externalPeers.flatMap fun (ip, s) =>
      (menu r.index ip).flatMap fun x => take (Bgp.importRoute r.config s x)
    let fromRedistribution := match r.bgp with
      | some p => (bgpOrigination r.config p).toArray.flatMap fun (name, mech) =>
        match name.bind r.config.routingPolicies.find? with
        | some pol => own.flatMap fun x =>
            if inside x then take (Bgp.redistribute r.config p pol mech x) else #[]
        | none => #[]
      | none => #[]
    let fromLinks := r.bgpLinks.flatMap fun l =>
      match N.routers[l.sender]? with
      | some k =>
        let imp (e : EvalM (Option Route)) : Array Route := match e with
          | .ok (some y) => take (Bgp.importRoute r.config l.session y)
          | _ => #[]
        (U[l.sender]?.getD #[]).flatMap fun x =>
          if !inside x then #[] else
          imp (Bgp.exportRoute k.config l.session.reverse x) ++
            (if x.isBgpRoute then #[] else imp (Bgp.exportMainRibRoute k.config
              l.session.reverse x fun g =>
                (Array.find? (fun x => x.network == g.network) k.vrf.generatedRoutes).bind fun gr =>
                  gr.attributePolicy.bind k.config.routingPolicies.find?))
      | none => #[]
    let fromBase := r.base.filter inside
    dedup (own ++ fromBase ++ fromMenus ++ fromRedistribution ++ fromLinks)

/-- Saturate `U` for at most `fuel` rounds, stopping when no set grows. A candidate for the sets
of `keepsBlock_always`; `blockCheck` verifies it. -/
def Network.blockClosure (N : Network) (block : Prefix → Bool) (menu : Nat → Ip → Array Route) :
    Nat → Array (Array Route) → Array (Array Route)
  | 0, U => U
  | fuel + 1, U =>
    let U' := N.blockRound block menu U
    if U'.map (·.size) == U.map (·.size) then U' else N.blockClosure block menu fuel U'

/-- The sets of `blockClosure`, from empty sets, as a function of the router index. -/
def Network.blockSets (N : Network) (block : Prefix → Bool) (menu : Nat → Ip → Array Route)
    (fuel : Nat) : Array (Array Route) :=
  N.blockClosure block menu fuel (Array.replicate N.size #[])

end LeanBatfish.Model
