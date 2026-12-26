import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Links

/-!
# Updates keep the invariant

`inv_update_of`: an update keeps `Inv p S`, from the link conditions (the `keep` and `up`
tables, hypotheses `hkeep` and `hup` here, proved in `Vc*.lean`) and the condition on the WAN
import at the cores (`hwan`, NOT PROVED: see `NOTES.md`).
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Theory Std.WP

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

/-- What the WAN neighbor at `ip` may announce in the block: an announcement in good order. -/
def Menu (S : List Nat) (ip : Ip) (x : Route) : Prop :=
  (∃ network asPath communities med origin, x = announcement ip network asPath communities med origin) ∧
    InOrder S x

/-! ## Checks by computation (no routes) -/

theorem idx_ok : ∀ i : Fin n, (R i).index = i.val := by native_decide
theorem cfg_check : ∀ i : Fin n, i.val < snapshot.configs.size ∧
    uniqueHost snapshot (snapshot.configs[i.val]!).hostname = true ∧
    (R i).config.hostname = (snapshot.configs[i.val]!).hostname := by native_decide

theorem cfg_ok (i : Fin n) : (R i).config = cfgOf i.val := by
  obtain ⟨hlt, hu, hname⟩ := cfg_check i
  have hmem : (R i).config ∈ snapshot.configs := config_mem_of_ofSnapshot (s := snapshot) i
  rw [getElem!_pos snapshot.configs i.val hlt] at hu hname
  rw [config_eq_of_hostname snapshot hmem hlt hu hname, cfgOf, configAt_eq,
    getElem!_pos snapshot.configs i.val hlt]
theorem step_ok' : network.stepCheck = true := by native_decide
theorem fwd_ok : ∀ i : Fin n, fwdRouterB (R i) = true := by native_decide
theorem empties_ok : ∀ i : Fin n, (R i).conditionalStatics = #[] ∧ (R i).vrf.generatedRoutes = #[] ∧
    (R i).ospfLocal = #[] ∧ (R i).isisLocal1 = #[] ∧ (R i).isisLocal2 = #[] ∧ (R i).ospf = none ∧
    (R i).isis = none ∧ (R i).announcements = #[] ∧ (R i).ospfLinks = #[] ∧ (R i).isisLinks = #[] ∧
    ((R i).bgp.map (·.aggregates.isEmpty)).getD true = true := by native_decide
theorem links_ok : ∀ i : Fin n, ∀ l ∈ (R i).bgpLinks, l.sender < n ∧
    l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes = #[] ∧
    (isDown l.sender i.val = true ∨ tierN l.sender = 1 ∨ tierN l.sender = 0) := by native_decide
theorem base_ok : ∀ i : Fin n, ∀ y ∈ (R i).base,
    FatTree.fabricBlocks.any (·.containsPrefix y.network) = true := by native_decide
theorem peers_ok : ∀ i : Fin n, tierN i.val ≠ 2 → (R i).externalPeers = #[] := by native_decide

theorem tenC_eq : ∀ t, 1 ≤ t → t ≤ 8 → tenantTag t = tenC t := by
  intro t h1 h8
  match t, h1, h8 with
  | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ | 8, _, _ => decide

/-! ## Single routes -/

theorem triple_ok {α : Type} {x : EvalM α} {Q : α → Prop} {E : String → Prop}
    (ht : Triple x True Q E) {a : α} (h : x = .ok a) : Q a := by
  have := (Triple.iff.mp ht) trivial
  subst h
  exact this

theorem tenantIs_of {S : List Nat} {r : Route} (h : ForTenants S r) (hb : ∃ a, r.bgp = some a)
    {t : Nat} (h1 : 1 ≤ t) (h8 : t ≤ 8) : TenantIs t (decide (t ∈ S)) r := by
  obtain ⟨a, ha⟩ := hb
  refine ⟨a, ha, ?_⟩
  have := h t h1 h8
  simp only [communitiesOf, ha, Option.map_some, Option.getD_some, tenC_eq t h1 h8] at this
  by_cases hs : t ∈ S
  · simp [hs, this.mpr hs]
  · simp only [hs, decide_false]
    cases hc : a.communities.contains (tenC t)
    · rfl
    · exact absurd (this.mp hc) hs

theorem forTenants_of {S : List Nat} {z : Route}
    (h : ∀ t, 1 ≤ t → t ≤ 8 → TenantIs t (decide (t ∈ S)) z) : ForTenants S z := by
  intro t h1 h8
  obtain ⟨a, ha, hc⟩ := h t h1 h8
  simp only [communitiesOf, ha, Option.map_some, Option.getD_some, tenC_eq t h1 h8, hc,
    decide_eq_true_eq]

theorem isBgp_of_base {k : Nat} {r : Route} (h : Base k r) : r.isBgpRoute = true := by
  obtain ⟨-, hg, a, ha, -⟩ := h
  simp [Route.isBgpRoute, ha, hg]

theorem mem_allLinks {v : Fin n} {l : BgpLink} (hl : l ∈ (R v).bgpLinks) :
    (l.sender, v.val, l.session) ∈ allLinks := by
  simp only [allLinks, List.mem_flatMap, List.mem_map]
  exact ⟨R v, by simp [R], l, Array.mem_toList_iff.mpr hl, by rw [idx_ok v]⟩

/-- **What a neighbor sends fits.** -/
theorem send_fits {p : Prefix} {S : List Nat}
    (hkeep : ∀ t b, 1 ≤ t → t ≤ 8 → ∀ l ∈ (table (keepLinks t b)).links, (table (keepLinks t b)).Vc l)
    (hup : ∀ l ∈ (table upSpecs).links, (table upSpecs).Vc l)
    {v : Fin n} {l : BgpLink} (hl : l ∈ (R v).bgpLinks) {k : Router}
    (hk : network.routers[l.sender]? = some k) {x : Route} (hx : P S l.sender x) :
    SendFitsP (block p) (P S (R v).index) k l.session.reverse (R v).config l.session x := by
  obtain ⟨hlt, -, -, hdir⟩ := links_ok v l hl
  have hkR : k = R ⟨l.sender, hlt⟩ := by
    simp only [R]
    rw [Array.getElem?_eq_getElem hlt] at hk
    exact (Option.some.inj hk).symm
  have hcu : k.config = cfgOf l.sender := by rw [hkR, cfg_ok]
  rw [idx_ok v, cfg_ok v]
  refine Smt.sendFitsP_of_bgp hcu (isBgp_of_base hx.1) ?_
  have hmem := mem_allLinks hl
  apply Triple.iff.mpr
  intro _
  cases hres : Smt.transfer (cfgOf l.sender) (cfgOf v.val) l.session x with
  | error e => trivial
  | ok o =>
    show ∀ z, o = some z → P S v.val z
    intro z hz
    subst hz
    by_cases hd : isDown l.sender v.val = true
    · -- A down link: the keep tables, one tenant at a time.
      have hspec : ∀ t, 1 ≤ t → t ≤ 8 → Base (tierN l.sender - 1) z ∧ TenantIs t (decide (t ∈ S)) z := by
        intro t h1 h8
        have hin : (LinkSpec.mk l.sender v.val l.session false (.keep (tierN l.sender) t (decide (t ∈ S))) : LinkSpec Lbl) ∈
            (table (keepLinks t (decide (t ∈ S)))).links := by
          simp only [table, keepLinks, downLinks, List.mem_map, List.mem_filter]
          exact ⟨(l.sender, v.val, l.session), ⟨hmem, hd⟩, rfl⟩
        have hvc := hkeep t _ h1 h8 _ hin x (by simp [table]) ⟨hx.1, tenantIs_of hx.2
          (by obtain ⟨-, -, a, ha, -⟩ := hx.1; exact ⟨a, ha⟩) h1 h8⟩
        exact triple_ok hvc hres z rfl
      have htier : tierN v.val = tierN l.sender - 1 := by
        simp only [isDown, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
        omega
      refine ⟨htier ▸ (hspec 1 (by omega) (by omega)).1, forTenants_of fun t h1 h8 => (hspec t h1 h8).2⟩
    · -- An up link: routes marked down are not sent.
      have hin : (LinkSpec.mk l.sender v.val l.session false .up : LinkSpec Lbl) ∈ (table upSpecs).links := by
        simp only [table, upSpecs, upLinks, List.mem_map, List.mem_filter]
        exact ⟨(l.sender, v.val, l.session), ⟨hmem, by simpa using hd⟩, rfl⟩
      have hdown : ∃ a, x.bgp = some a ∧ a.communities.contains downC = true := by
        obtain ⟨-, -, a, ha, hattrs⟩ := hx.1
        refine ⟨a, ha, ?_⟩
        rcases hdir with hdir | hdir | hdir
        · exact absurd hdir hd
        · rw [hdir] at hattrs; exact hattrs.2.2.2.1
        · rw [hdir] at hattrs; exact hattrs.2.2.2
      have hvc := hup _ hin x (by simp [table]) hdown
      exact absurd (triple_ok hvc hres) (by simp [table, Post])

theorem states_inv {p : Prefix} {S : List Nat} {Y : Fin n → RouterState} (hY : ∀ w, Inv p S w (Y w))
    (k : Nat) : KeepsBlockP (block p) (P S k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · rename_i h
    exact hY ⟨k, h⟩
  · exact ⟨keepsBlockP_empty, by simp [AllFwd, RouterState.routes, Every]⟩

/-- The router's conditions for the block (`BlockRouterP`). -/
theorem blockRouter {p : Prefix} (hp : External p) {S : List Nat}
    (hkeep : ∀ t b, 1 ≤ t → t ≤ 8 → ∀ l ∈ (table (keepLinks t b)).links, (table (keepLinks t b)).Vc l)
    (hup : ∀ l ∈ (table upSpecs).links, (table upSpecs).Vc l)
    (hwan : ∀ v : Fin n, ∀ ip s, (ip, s) ∈ (R v).externalPeers → ∀ x, Menu S ip x →
      InBlock (block p) x → FitsOptP (block p) (P S v.val) (Bgp.importRoute (R v).config s x))
    (v : Fin n) : BlockRouterP network (block p) (P S) (fun _ ip x => Menu S ip x) (R v) := by
  obtain ⟨hst, hgen, hol, hi1, hi2, hospf, hisis, hann, -, -, hagg⟩ := empties_ok v
  refine ⟨?_, by simp [hst], by simp [hgen], by simp [hol], by simp [hi1], by simp [hi2],
    by simp [OspfOwnP, hospf], by simp [IsisOwnP, hisis], ?_⟩
  · intro y hy hin
    exfalso
    have hb := base_ok v y hy
    have hyp : y.network = p := by simpa [InBlock, block] using hin
    simp only [List.any_eq_true] at hb
    obtain ⟨q, hq, hc⟩ := hb
    rw [hyp, hp q hq] at hc
    cases hc
  · refine ⟨by simp [hann], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro pp hpp
      rw [hpp] at hagg
      simp only [Option.map_some, Option.getD_some, Array.isEmpty_iff] at hagg
      simp [hagg]
    · intro pp _ name mech _ pol _ x hx _ y hy
      rw [Smt.redistribute_bgp (isBgp_of_base hx.1)] at hy
      cases hy
    · intro ip s hs x hm hin
      rw [idx_ok v]
      exact hwan v ip s hs x hm hin
    · intro l hl k _
      exact (links_ok v l hl).2.1
    · intro l hl k _
      simp [(links_ok v l hl).2.2.1]
    · intro l hl k hk x hx _
      exact send_fits hkeep hup hl hk hx

/-- **Updates keep the invariant.** -/
theorem inv_update_of {p : Prefix} (hp : External p) {S : List Nat} {W : List (Fin n)}
    (hkeep : ∀ t b, 1 ≤ t → t ≤ 8 → ∀ l ∈ (table (keepLinks t b)).links, (table (keepLinks t b)).Vc l)
    (hup : ∀ l ∈ (table upSpecs).links, (table upSpecs).Vc l)
    (hwan : ∀ v : Fin n, ∀ ip s, (ip, s) ∈ (R v).externalPeers → ∀ x, Menu S ip x →
      InBlock (block p) x → FitsOptP (block p) (P S v.val) (Bgp.importRoute (R v).config s x))
    (v : Fin n) (Y : Fin n → RouterState) (x : Input) (hadm : Announced network p S W v x)
    (hY : ∀ w, Inv p S w (Y w)) : Inv p S v (network.system.update v Y x) := by
  have hshape : ∀ a ∈ x, a.2.nextHop = .ip a.1 ∧ a.2.nonForwarding = false := by
    intro a ha
    obtain ⟨net, path, cs, med, origin, h⟩ := hadm.1 a ha
    rw [h]
    exact ⟨rfl, rfl⟩
  have hnh : ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
    intro a ha
    simp [Route.nextHopIp?, (hshape a ha).1]
  obtain ⟨st, hst, hupd⟩ := update_ok network step_ok' v Y x hnh
  rw [hupd]
  simp only [Fin.getElem_fin] at hst
  refine ⟨?_, step_fwd hst (fwd_ok v) (fun k => (states_inv hY k).2) (fun a ha => (hshape a ha).2)⟩
  have h := step_blockP (N := network) (r := R v) hst (blockRouter hp hkeep hup hwan v)
    (states_inv hY _).1
    (fun a ha hin => ⟨hadm.1 a ha, hadm.2.1 a ha (by simpa [InBlock, block] using hin)⟩)
    (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
  rw [idx_ok v] at h
  exact h

end FatTree.Exits.K40.Trial
