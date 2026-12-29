import experiments.fattree.spec.policies.k4.Model
import experiments.fattree.spec.Spec
import LeanBatfishLib

/-!
# Updates succeed, keep routes usable, and resolve the sessions' next hops

* every update of a router of the network succeeds (`update_ok` with the library's check);
* every update keeps all routes usable for forwarding (`AllFwd`);
* after every update, the next hop of each of the router's BGP sessions, and the address of
  each peer outside the network, resolve in its main RIB (`MainOk`), because each is in the
  subnet of one of the router's connected routes.
-/

namespace Company.Policies.K4.Trial

open LeanBatfish LeanBatfish.Model Company

/-- The next hops of router `i`'s sessions resolve in its main RIB. -/
def MainOk (i : Fin network.size) (x : RouterState) : Prop :=
  (∀ l ∈ network.routers[i].bgpLinks,
    Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
  ∀ e ∈ network.routers[i].externalPeers, Bgp.resolvable (Rib.ofRoutes x.main) e.1 = true

/-- Some base route of `r` is a routing route for a subnet containing `ip`. -/
def coveredB (r : Router) (ip : Ip) : Bool :=
  r.base.any fun c => !c.nonRouting && c.network == Prefix.make ip c.network.len

def linkCheck : Bool := network.routers.all fun r =>
  r.bgpLinks.all (fun l => coveredB r l.session.remoteIp) &&
    r.externalPeers.all (fun e => coveredB r e.1)

theorem linkCheck_ok : linkCheck = true := by native_decide
theorem stepCheck_ok : network.stepCheck = true := by native_decide
theorem fwdCheck_ok : network.routers.all fwdRouterB = true := by native_decide

theorem resolvable_of_covered {rs : Array Route} {r : Router} {ip : Ip}
    (hbase : ∀ c ∈ r.base, c ∈ rs) (hfwd : Every Fwd (mainRib rs)) (hc : coveredB r ip = true) :
    Bgp.resolvable (Rib.ofRoutes (mainRib rs)) ip = true := by
  simp only [coveredB, Array.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq] at hc
  obtain ⟨j, hj, hnr, hnet⟩ := hc
  have hmem : r.base[j] ∈ rs.filter (!·.nonRouting) :=
    Array.mem_filter.mpr ⟨hbase _ (Array.getElem_mem hj), by simp [hnr]⟩
  obtain ⟨y, hy, hyn, _⟩ := bestBy_least (key := Rib.mainPreference) hmem
  have hy' : y ∈ mainRib rs := hy
  exact resolvable_mainRib hy' (hfwd y hy') r.base[j].network.len.isLt
    (by rw [hyn]; exact hnet)

/-- An update with announcements that have next-hop addresses and are usable for forwarding,
reading states whose routes are all usable, succeeds, keeps all routes usable and resolves
the router's sessions. -/
theorem update_main (i : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : ∀ a ∈ x, a.2.nextHopIp?.isSome = true) (hfx : ∀ a ∈ x, Fwd a.2)
    (hY : ∀ k, AllFwd (Y k)) :
    AllFwd (network.system.update i Y x) ∧ MainOk i (network.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok i Y x hx
  rw [heq]
  have hfr : fwdRouterB network.routers[i] = true := by
    have h := fwdCheck_ok
    simp only [Array.all_eq_true'] at h
    exact h _ (Array.getElem_mem _)
  have hlinks : ∀ k, AllFwd (network.states Y k) := by
    intro k
    unfold Network.states
    split
    · exact hY _
    · intro y hy; simp [RouterState.routes] at hy
  have hall := step_fwd hst hfr hlinks hfx
  refine ⟨hall, ?_⟩
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hmf : Every Fwd st.main := hall.tables.1
  unfold MainOk
  rw [hmain] at hmf ⊢
  have hlc : network.routers[i].bgpLinks.all (fun l => coveredB network.routers[i] l.session.remoteIp) &&
      network.routers[i].externalPeers.all (fun e => coveredB network.routers[i] e.1) := by
    have h := linkCheck_ok
    simp only [linkCheck, Array.all_eq_true'] at h
    exact h _ (Array.getElem_mem _)
  simp only [Bool.and_eq_true, Array.all_eq_true'] at hlc
  exact ⟨fun l hl => resolvable_of_covered (fun c hc => by simp only [Array.mem_append]; exact .inl (.inl (.inl (.inl (.inl hc))))) hmf (hlc.1 l hl),
    fun e he => resolvable_of_covered (fun c hc => by simp only [Array.mem_append]; exact .inl (.inl (.inl (.inl (.inl hc))))) hmf (hlc.2 e he)⟩

/-- What a neighbor announces has a next-hop address and is usable for forwarding. -/
theorem announcement_ok (peer : Ip) (network : Prefix) (asPath : AsPath)
    (communities : CommunitySet) (med : Nat) (origin : OriginType) :
    (announcement peer network asPath communities med origin).nextHopIp?.isSome = true ∧
      Fwd (announcement peer network asPath communities med origin) := by
  simp [announcement, Route.nextHopIp?, Fwd]

end Company.Policies.K4.Trial
