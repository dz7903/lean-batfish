import LeanBatfishLib

/-!
# Generic facts for a CB-graph proof on a Batfish network

Network-independent pieces of the intended proof (see `NOTES.md`):

* `inv_update_of`: the invariant `KeepsBlockP` with per-router predicates is kept by every
  update of the system, when every router meets `BlockRouterP` (the `inv_update` field of a
  `SystemCBGraph`);
* `selects_of_received`: a router whose update succeeds, and to which a neighbor sends a route
  for `d` that it imports with a resolvable next hop, selects a BGP route for `d` (the core of
  the `edge_update` field for the `route` predicates).
-/

namespace FatTree.Trial

open LeanBatfish LeanBatfish.Model

/-- The routers of a network know their own index. -/
def IndexOk (N : Network) : Prop := ∀ i : Fin N.size, N.routers[i].index = i.val

/-- `N.states` of states that keep the block keep it, also outside the network. -/
theorem states_keeps {N : Network} {block : Prefix → Bool} {P : Nat → Route → Prop}
    {Y : Fin N.size → RouterState} (hY : ∀ w : Fin N.size, KeepsBlockP block (P w.val) (Y w))
    (k : Nat) : KeepsBlockP block (P k) (N.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact keepsBlockP_empty

/-- **Updates keep the invariant**: when every router meets the conditions of `step_blockP`
and the input has no route in the block, an update of the system keeps `KeepsBlockP`. -/
theorem inv_update_of {N : Network} {block : Prefix → Bool} {P : Nat → Route → Prop}
    {M : Nat → Ip → Route → Prop} (hidx : IndexOk N)
    (hc : ∀ i : Fin N.size, BlockRouterP N block P M N.routers[i])
    (v : Fin N.size) (Y : Fin N.size → RouterState) (x : Input)
    (hx : ∀ a ∈ x, InBlock block a.2 → M N.routers[v].index a.1 a.2)
    (hY : ∀ w : Fin N.size, KeepsBlockP block (P w.val) (Y w)) :
    KeepsBlockP block (P v.val) (N.system.update v Y x) := by
  show KeepsBlockP block (P v.val) (N.routers[v].update N.routers (N.states Y) x)
  unfold Router.update
  have hi := hidx v
  split
  · rename_i st hst
    have := step_blockP hst (hc v) (by rw [hi]; exact states_keeps hY _) hx
      (fun l _ => states_keeps hY _) (fun l _ => states_keeps hY _)
      (fun l _ => states_keeps hY _)
    rw [hi] at this
    exact this
  · rw [hi]
    exact states_keeps hY _

/-- **A delivered route is selected**: if router `r`'s update succeeds, `r` has a BGP process,
and over one of its sessions the neighbor exports a route that `r` imports as `z`, for the
prefix `d`, with a next hop that resolves in `r`'s old main RIB, then the new state selects a
best path for `d`. -/
theorem selects_of_received {net : Array Router} {r : Router} {X : Nat → RouterState}
    {input : Input} {st : RouterState} (h : r.step net X input = .ok st) {p : BgpProcess}
    (hp : r.bgp = some p) {l : BgpLink} (hl : l ∈ r.bgpLinks) {k : Router}
    (hk : net[l.sender]? = some k) {xs : Array Route}
    (hxs : k.exports (X l.sender) l.session.reverse = .ok xs) {x : Route} (hx : x ∈ xs)
    {z : Route} (hz : Bgp.importRoute r.config l.session x = .ok (some z)) {d : Prefix}
    (hzd : z.network = d)
    (hres : resolvedIn (Rib.ofRoutes (X r.index).main) z = true) :
    ∃ b ∈ st.bgpBest, b.network = d := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hc, heq⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨y, hy, hyz⟩ := (bgpCandidates_mem hc).2 l hl k hk xs hxs x hx z hz hres
  have hyn : y.network = d := by
    have := congrArg (·.1) hyz
    simp only [sourceKey] at this
    rw [this, hzd]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (X r.index).main) (old := (X r.index).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main)
      (X r.index).bgp cands).2 := by
    have := congrArg Prod.snd heq
    simpa using this
  exact ⟨b, hbest ▸ hb, hbn.trans hyn⟩

end FatTree.Trial
