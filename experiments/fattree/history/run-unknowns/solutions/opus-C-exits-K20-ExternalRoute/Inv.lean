import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Fabric
import experiments.fattree.runs.trial.Graph

/-!
# The invariant: every router keeps the prefix within its interface
-/

namespace FatTree.Exits.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt FatTree

set_option maxRecDepth 100000

attribute [local irreducible] FatTree.Exits.K20.network FatTree.Exits.K20.snapshot

/-- What the peers outside the network may announce: anything a neighbor can announce, and for
the prefix only what is in order for the tenants. -/
def menu (p : Prefix) (S : List Nat) (_ : Nat) (ip : Ip) (y : Route) : Prop :=
  (∃ net path comms med origin, y = announcement ip net path comms med origin) ∧
    (y.network = p → InOrder S y)

/-- **To do**: the link tables' verification conditions (`link_classes` in `LinksInv.lean`,
`LinksTen.lean`). -/
theorem tables_inv : ∀ l ∈ tInv.links, tInv.Vc l := sorry
theorem tables_ten : ∀ t, 1 ≤ t → t ≤ 8 → ∀ l ∈ (tTen t).links, (tTen t).Vc l := sorry

/-- **To do**: the cores' import from the WAN (`FROM-WAN`). -/
theorem wan_ok (p : Prefix) (hp : External p) (S : List Nat) {i : Nat} {r : Router}
    (hr : network.routers[i]? = some r) (htier : tierIn network i = 2) :
    ∀ ip s, (ip, s) ∈ r.externalPeers → ∀ x, menu p S r.index ip x → InBlock (blk p) x →
      FitsOptP (blk p) (PI S r.index) (Bgp.importRoute r.config s x) := sorry

theorem AOfIn_cases {N : Network} {i : Nat} {x : Route} (h : AOfIn N i x) :
    ACore x ∨ AAggr x ∨ AEdge x := by
  unfold AOfIn at h
  generalize tierIn N i = t at h
  rcases t with _ | _ | _ | t
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem isBgp_of_PI {S : List Nat} {i : Nat} {x : Route} (h : PI S i x) : x.isBgpRoute = true := by
  rcases AOfIn_cases h.1 with h1 | h1 | h1 <;> obtain ⟨hg, a, ha, -⟩ := h1 <;>
    simp [Route.isBgpRoute, ha, hg]

theorem router_ok (p : Prefix) (hp : External p) (S : List Nat) (i : Nat) (r : Router)
    (hr : network.routers[i]? = some r) :
    BlockRouterP network (blk p) (fun j => PI S j) (menu p S) r := by
  obtain ⟨hidx, -, -, hs, hlinks, hext⟩ := net_router hr
  refine router_generic hp r (fun x hx => isBgp_of_PI hx) hs ?_ ?_
  · rcases hext with ht | he
    · exact wan_ok p hp S hr ht
    · intro ip s hs'
      rw [Array.isEmpty_iff] at he
      rw [he] at hs'
      simp at hs'
  · intro l hl k hk x hx hin
    rw [hidx]
    exact send_ok tables_inv tables_ten net_cfg hr hl (hlinks l hl).1 hk x hx hin

theorem announced_in (p : Prefix) (S : List Nat) (v : Fin network.size) (x : Input)
    (h : Announced network p S [] v x) :
    (∀ a ∈ x, a.2.nextHopIp?.isSome = true) ∧
      ∀ a ∈ x, InBlock (blk p) a.2 → menu p S v.val a.1 a.2 := by
  refine ⟨fun a ha => ?_, fun a ha hin => ⟨h.1 a ha, fun hn => h.2.1 a ha hn⟩⟩
  obtain ⟨net, path, comms, med, origin, he⟩ := h.1 a ha
  rw [he]
  rfl

/-- **Updates keep the invariant.** -/
theorem upd_ok (p : Prefix) (hp : External p) (S : List Nat) :
    ∀ v Y x, Announced network p S [] v x →
      (∀ w, KeepsBlockP (blk p) (PI S w.val) (Y w)) →
      KeepsBlockP (blk p) (PI S v.val) (network.system.update v Y x) :=
  upd_generic (P := fun j => PI S j) (M := menu p S)
    (fun i r hr => (net_router hr).1)
    (fun i r hr => by
      have hs := (net_router hr).2.2.2.1
      simp only [routerStructB, Bool.and_eq_true, Array.isEmpty_iff] at hs
      exact ⟨hs.1.1.1.1.1.1.1.1.1.1.2, hs.1.1.1.1.1.1.1.1.1.2⟩)
    (fun i r hr => router_ok p hp S i r hr)
    (fun v x hx => (announced_in p S v x hx).2)

end FatTree.Exits.K20.Sol
