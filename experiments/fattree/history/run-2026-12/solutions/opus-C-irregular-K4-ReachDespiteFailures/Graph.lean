import experiments.fattree.runs.trial.Invariant

/-!
# The CB-graph

Predicates of a router (`Ix`): `conn`, its connected routes are in its main RIB (so the next
hops of its neighbors resolve), and `sel`, it selects a BGP route for `dst`.

* CB-roots: `conn` at every router (from nothing); `sel` at edge0_0 (from its own `conn`: it
  redistributes its connected route for `dst`).
* CB-edges: `sel` over each link that must deliver (`delivers`), from the sender's `sel` and
  the receiver's own `conn`.
-/

namespace FatTree.Irregular.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged LeanBatfish.Theory
open IndexedCBGraph Std.WP Reasoning

inductive Ix
  | conn
  | sel
  deriving DecidableEq, Repr, Hashable

def Inv (v : Fin network.size) (X : RouterState) : Prop := KeepsBlockP block (P v.val) X

/-- The router's main RIB resolves the addresses of the neighbors that must deliver to it,
and edge0_0's has its connected route for `dst`. -/
def Conn (v : Fin network.size) (X : RouterState) : Prop :=
  (∀ l ∈ network.routers[v].bgpLinks, delivers l.sender v.val = true →
    Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
  (v.val = 12 → ∃ c ∈ X.main, c.network = dst ∧ c.bgp = none ∧ c.generated = false ∧
    c.protocol = .connected)

/-- The router selects a BGP route for `dst`. -/
def Sel (X : RouterState) : Prop := ∃ r ∈ X.bgpBest, r.network = dst ∧ r.bgp.isSome = true

def Q (v : Fin network.size) : Ix → RouterState → Prop
  | .conn => Conn v
  | .sel => Sel

def rootsL : List (Root network.size Ix) :=
  (List.finRange network.size).map (fun v => ({ router := v, concl := .conn } : Root _ _)) ++
  ((List.finRange network.size).filter (·.val == 12)).map
    (fun v => ({ router := v, own := [.conn], concl := .sel } : Root _ _))

def edgesL : List (Edge network.size Ix) :=
  (List.finRange network.size).flatMap fun v =>
    (network.routers[v].bgpLinks.toList.filterMap fun l =>
      if h : l.sender < network.size then
        if delivers l.sender v.val then
          some ({ src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel } :
            Edge _ _)
        else none
      else none)

theorem states_self (Y : network.system.States) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  simp [Network.states, v.isLt]; rfl

theorem states_of (Y : network.system.States) {k : Nat} (h : k < network.size) :
    network.states Y k = Y ⟨k, h⟩ := by
  simp [Network.states, h]; rfl

theorem upd (v : Fin network.size) (Y : network.system.States) (x : network.system.Input)
    (hx : Quiet network v x) :
    ∃ st, network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network stepCheck_ok v Y x (by rw [hx]; simp)

theorem step_inv {v : Fin network.size} {Y : network.system.States} {x : network.system.Input}
    (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) x = .ok st) : Inv v st := by
  have h := step_blockP hst (blockRouter v) (by rw [index_eq]; exact keeps_states hY _)
    (by rw [hx]; simp) (fun l _ => keeps_states hY _) (fun l _ => keeps_states hY _)
    (fun l _ => keeps_states hY _)
  rw [index_eq] at h
  exact h

theorem bgp_some (v : Fin network.size) : ∃ p, network.routers[v].bgp = some p := by
  have h := aggs_ok v
  revert h
  cases network.routers[v].bgp with
  | some p => exact fun _ => ⟨p, rfl⟩
  | none => simp

theorem delivers_ne {u v : Nat} (h : delivers u v = true) : roleOf v ≠ .origin := by
  intro hv
  unfold delivers at h
  rw [hv] at h
  cases roleOf u <;> simp at h

/-- The parts of an update that the CB-graph's conditions use. -/
theorem update_parts {v : Fin network.size} {Y : network.system.States} {x : network.system.Input}
    (hx : Quiet network v x) :
    ∃ (st : RouterState) (cands : Array Route) (p : BgpProcess), network.system.update v Y x = st ∧
      network.routers[v].step network.routers (network.states Y) x = .ok st ∧
      network.routers[v].bgp = some p ∧
      network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) x = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 ∧
      ∃ rs, st.main = mainRib rs ∧ ∀ c ∈ network.routers[v].base, c ∈ rs := by
  obtain ⟨st, hst, heq⟩ := upd v Y x hx
  obtain ⟨p, hp⟩ := bgp_some v
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, hmain⟩ := step_parts hst
  rw [index_eq, states_self] at hbgp
  obtain ⟨cands, hc, heq2⟩ := Router.bgpStep_cands hp hbgp
  refine ⟨st, cands, p, heq, hst, hp, hc, congrArg Prod.snd heq2, _, hmain, fun c hc => ?_⟩
  simp only [Array.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hc))))

theorem base_main {v : Fin network.size} {rs : Array Route}
    (hbase : ∀ c ∈ network.routers[v].base, c ∈ rs) {c : Route}
    (hc : c ∈ network.routers[v].base) : c ∈ mainRib rs := by
  have h := Array.all_eq_true'.mp (base_zero v) c hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  exact mem_mainRib_zero (hbase c hc) h.1.1 (by simp [Rib.mainPreference, h.1.2, h.2])

/-- **CB-root `conn`**: an update puts the router's connected routes in its main RIB, so the
addresses of its neighbors resolve, and edge0_0 has its connected route for `dst`. -/
theorem root_conn {v : Fin network.size} {Y : network.system.States}
    {x : network.system.Input} (hx : Quiet network v x) :
    Conn v (network.system.update v Y x) := by
  obtain ⟨st, _, _, heq, _, _, _, _, rs, hmain, hbase⟩ := update_parts (Y := Y) hx
  refine heq ▸ ⟨fun l hl hdel => ?_, fun h12 => ?_⟩
  · have hchk := link_chk hl
    simp only [linkChk, Bool.and_eq_true, hdel, Bool.not_true, Bool.false_or,
      Array.any_eq_true', beq_iff_eq] at hchk
    obtain ⟨_, c, hcb, hcf, hcn⟩ := hchk
    rw [hmain]
    exact resolvable_mainRib (base_main hbase hcb) (by simpa using hcf) (by decide) hcn
  · have ho := originChk_ok v h12
    simp only [originChk, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
      Array.any_eq_true', Bool.not_eq_true'] at ho
    obtain ⟨_, cd, hcd, ⟨⟨⟨hcdn, hcdb⟩, hcdg⟩, hcdp⟩⟩ := ho
    exact ⟨cd, hmain ▸ base_main hbase hcd, hcdn, hcdb, hcdg, hcdp⟩

/-- Every candidate of a router's BGP RIB for `dst` is a BGP route, when what it receives is
within its interface... and edge0_0 receives nothing and originates BGP routes. -/
theorem cands_bgp {v : Fin network.size} {Y : network.system.States} {x : network.system.Input}
    (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w)) {p : BgpProcess}
    (hp : network.routers[v].bgp = some p) {cands : Array Route}
    (hc : network.routers[v].bgpCandidates network.routers p (network.states Y) (Y v)
        (Rib.ofRoutes (Y v).main) x = .ok cands) :
    Every (FitsP block (fun y => y.bgp.isSome = true)) cands := by
  have hidx := index_eq v
  refine bgpCandidates_fits (Pold := P network.routers[v].index) (Pk := P)
    (M := fun _ _ => False) hc (ann_ok v) (by have h := aggs_ok v; rw [hp] at h; exact h)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro name mech hnm pol hpol y hy hin z hz _
    rw [hidx] at hy
    exact (origination v p hp name mech hnm pol hpol y hy hin z hz).2.1.1
  · intro ip s hs
    have h := ext_empty v
    simp only [Array.isEmpty_iff, Fin.getElem_fin] at h hs
    rw [h] at hs
    simp at hs
  · intro l hl k _
    have h := link_chk hl
    simp only [linkChk, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1.1.2
  · intro l hl k _
    have h := link_chk hl
    simp only [linkChk, Bool.and_eq_true] at h
    exact h.1.2
  · intro l hl k hk y hy hin
    refine (send v l hl k hk y hy hin).mono fun z hz => ?_
    by_cases ho : roleOf v.val = .origin
    · rw [ho] at hz; exact hz.elim
    · exact (iface_ne_origin (recv_iface hz) ho).1
  · rw [hidx, ← states_self Y v]
    exact (Every.ofKeepsP (keeps_states hY v.val)).1
  · rw [hx]; simp
  · intro l _; exact (Every.ofKeepsP (keeps_states hY l.sender)).1
  · intro l _; exact (Every.ofKeepsP (keeps_states hY l.sender)).2.2.1

/-- **CB-root `sel` at edge0_0**: with its connected routes in its main RIB, it redistributes
its route for `dst` and selects a BGP route for it. -/
theorem root_sel {v : Fin network.size} (h12 : v.val = 12) {Y : network.system.States}
    {x : network.system.Input} (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w)) (hown : Conn v (Y v)) :
    Sel (network.system.update v Y x) := by
  obtain ⟨st, cands, p, heq, _, hp, hc, hbest, _⟩ := update_parts (Y := Y) hx
  have ho := originChk_ok v h12
  simp only [originChk, hp, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
    Array.any_eq_true'] at ho
  obtain ⟨⟨⟨_, hexp⟩, hred, _⟩, _⟩ := ho
  obtain ⟨cd, hcd, hcdn, hcdb, hcdg, hcdp⟩ := hown.2 h12
  have hcfg := config_12 v h12
  obtain ⟨o, ho, y, rfl⟩ := of_triple_ok (redist_delivers network.routers[v].config
    (by rw [hcfg]; exact fmt_12) p cd hcdn hcdb hcdg hcdp)
  have hpol : p.redistributionPolicy.bind network.routers[v].config.routingPolicies.find? =
      some redistPol := by
    rw [hred, hcfg]; exact find_12
  obtain ⟨z, hz, hzn⟩ := originated_cands hc (by simp only [Fin.getElem_fin] at hexp; simp [hexp]) hpol hcd ho
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hz
  have hbd : b.network = dst := by rw [hbn, hzn, redistribute_network ho, hcdn]
  refine heq ▸ ⟨b, hbest ▸ hb, hbd, ?_⟩
  exact cands_bgp hx hY hp hc b (mem_selectBgp (Or.inr hb)) (by simp [InBlock, block, hbd])

/-- **CB-edge `sel`**: over a link that must deliver, a router whose neighbor selects a BGP
route for `dst`, and whose connected routes are in its main RIB, selects one. -/
theorem edge_sel {v : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hdel : delivers l.sender v.val = true) (hs : l.sender < network.size)
    {Y : network.system.States} {x : network.system.Input} (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w))
    (hsrc : Sel (Y ⟨l.sender, hs⟩)) (hown : Conn v (Y v)) :
    Sel (network.system.update v Y x) := by
  obtain ⟨st, cands, p, heq, hst, hp, hc, hbest, _⟩ := update_parts (Y := Y) hx
  obtain ⟨r, hr, hrn, hrb⟩ := hsrc
  have hrP : P l.sender r :=
    (Every.ofKeepsP (hY ⟨l.sender, hs⟩)).2.2.1 r hr (by simp [InBlock, block, hrn])
  have hrB : IsBgp r := iface_bgp hrP (by simp [Option.isSome_iff_ne_none.mp hrb])
  -- The link delivers a route, whose next hop is the sender's address.
  have ht := triple_congr (vc v hl r hrn ⟨hrP, fun _ => hrB⟩)
    (Q' := fun o => ∃ z, o = some z ∧ z.nextHop = .ip l.session.remoteIp)
    (E' := fun _ => False)
    (fun o h => by
      simp only [post, hdel, ↓reduceIte] at h
      obtain ⟨z, hz, _, hzn⟩ := h
      exact ⟨z, hz, hzn⟩)
    (fun e h => by simp [err, hdel] at h)
  obtain ⟨e, he, z, hz, hzh⟩ := through_of_triple ht
  -- The sender exports it.
  have hk : network.routers[l.sender]? = some network.routers[l.sender]! := by
    simp [hs]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  obtain ⟨pk, hpk⟩ := bgp_some ⟨l.sender, hs⟩
  have hchk := link_chk hl
  simp only [linkChk, Bool.and_eq_true, Bool.not_eq_true', hdel, Bool.not_true,
    Bool.false_or, Array.any_eq_true', beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨_, hap⟩, hadv⟩, _⟩, _⟩ := hchk
  have hex : e ∈ xs := by
    refine exports_mem_adv hxs (p := pk) (by rw [getElem!_pos network.routers l.sender hs]; exact hpk)
      hap hadv (r := r) ?_ he
    rw [states_of Y hs]; exact hr
  -- The receiver imports it: its next hop resolves.
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    rw [hzh]
    simp only [Bool.or_eq_true]
    right
    exact hown.1 l hl hdel
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl _ hk xs hxs e hex z hz hres
  have hzd : z.network = dst := by
    rw [(importRoute_network hz).1, (exportRoute_network he).1, hrn]
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hyz : y.network = z.network := congrArg Prod.fst hyk
  have hbd : b.network = dst := by rw [hbn, hyz, hzd]
  refine heq ▸ ⟨b, hbest ▸ hb, hbd, ?_⟩
  have hinv := step_inv hx hY hst
  have hbP : P v.val b := (Every.ofKeepsP hinv).2.2.1 b (by rw [hbest]; exact hb)
    (by simp [InBlock, block, hbd])
  exact (iface_ne_origin hbP (delivers_ne hdel)).1

end FatTree.Irregular.K4.Sol
