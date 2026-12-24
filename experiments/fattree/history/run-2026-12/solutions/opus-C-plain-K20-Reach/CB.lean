import experiments.fattree.runs.trial.Proof
import experiments.fattree.runs.trial.Helpers

/-!
# The converges-before graph

Two predicates per router:
* `conn`: the next hops of its BGP sessions resolve in its main RIB (and `edge0_0`'s main RIB
  has its connected route to the destination);
* `sel`: it selects a route to the destination along a shortest path (`Conv` of its role),
  every route it holds for the destination is one (except at `edge0_0`), and the one it selects
  is one it advertises.

Roots: `conn` of every router; `sel` of `edge0_0`, from its own `conn`. Edges: `sel` of a
router from `sel` of its parent, a neighbor one hop closer to `edge0_0`, and its own `conn`.
-/

namespace FatTree.PlainSol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Staged LeanBatfish.Smt Std.WP
open LeanBatfish.Theory.IndexedCBGraph

inductive Pr
  | conn | sel
  deriving DecidableEq, Repr

/-- `edge0_0`'s connected route to the destination. -/
def Origin0 (c : Route) : Prop :=
  c.network = dst ∧ c.bgp = none ∧ c.generated = false ∧ c.metric = 0 ∧ c.admin = 0 ∧
    c.nonRouting = false ∧ c.protocol = .connected

section
variable (N : Network)

def Q (v : Fin N.size) : Pr → RouterState → Prop
  | .conn, x => (∀ l ∈ N.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true) ∧
      (role N v = .e00 → ∃ c ∈ x.main, Origin0 c)
  | .sel, x => (∃ b ∈ x.bgpBest, b.network = dst ∧ Conv (role N v) b ∧
      (role N v = .e00 ∨ (Rib.ofRoutes x.main).isActive b = true)) ∧
      (role N v ≠ .e00 → ∀ r ∈ x.main ++ x.bgpBest, r.network = dst → Conv (role N v) r)

/-- The structural facts the predicates need, by computation: each session's next hop is in a
connected subnet, `edge0_0` has its connected route, and a router's sessions have distinct
addresses. -/
def connStructOk : Bool :=
  (List.finRange N.size).all fun i =>
    let r := N.routers[i]
    (r.bgpLinks.all fun l => r.base.any fun c =>
      !c.nonRouting && c.network == Prefix.make l.session.remoteIp c.network.len) &&
    (role N i != .e00 || r.base.any fun c => c.network == dst && c.bgp.isNone && !c.generated &&
      c.metric == 0 && c.admin == 0 && !c.nonRouting && c.protocol == .connected) &&
    (r.bgpLinks.all fun l1 => r.bgpLinks.all fun l2 =>
      l1.session.remoteIp != l2.session.remoteIp || l1.sender == l2.sender)

structure ConnFacts (v : Fin N.size) : Prop where
  links : ∀ l ∈ N.routers[v].bgpLinks, ∃ c ∈ N.routers[v].base, c.nonRouting = false ∧
    c.network = Prefix.make l.session.remoteIp c.network.len
  origin : role N v = .e00 → ∃ c ∈ N.routers[v].base, Origin0 c
  distinct : ∀ l1 ∈ N.routers[v].bgpLinks, ∀ l2 ∈ N.routers[v].bgpLinks,
    l1.session.remoteIp = l2.session.remoteIp → l1.sender = l2.sender

theorem connFacts (h : connStructOk N = true) (v : Fin N.size) : ConnFacts N v := by
  simp only [connStructOk, List.all_eq_true] at h
  have h := h v (List.mem_finRange v)
  simp only [Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true', Bool.or_eq_true,
    bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun l hl => ?_, fun he => ?_, fun l1 hl1 l2 hl2 heq => ?_⟩
  · obtain ⟨c, hc, h⟩ := h1 l hl
    exact ⟨c, hc, h.1, h.2⟩
  · rcases h2 with h2 | h2
    · exact absurd he h2
    · obtain ⟨c, hc, ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩⟩ := h2
      exact ⟨c, hc, h1, h2, h3, h4, h5, h6, h7⟩
  · rcases h3 l1 hl1 l2 hl2 with h | h
    · exact absurd heq h
    · exact h

/-! ## The graph -/

def roots : List (Root N.size Pr) :=
  (List.finRange N.size).map (fun v => { router := v, concl := .conn }) ++
  ((List.finRange N.size).filter (fun v : Fin N.size => role N v.val == .e00)).map
    (fun v => { router := v, own := [.conn], concl := .sel })

/-- The session over which a router hears its parent. -/
def parentLink (v : Fin N.size) : Option BgpLink :=
  N.routers[v].bgpLinks.find? fun l => (role N l.sender).d + 1 == (role N v).d

def edges : List (Edge N.size Pr) :=
  (List.finRange N.size).filterMap fun v => (parentLink N v).bind fun l =>
    if h : l.sender < N.size then
      some { src := ⟨l.sender, h⟩, prem := .sel, dst := v, own := [.conn], concl := .sel }
    else none

theorem mem_edges {e : Edge N.size Pr} (he : e ∈ edges N) :
    ∃ l ∈ N.routers[e.dst].bgpLinks, l.sender = e.src.val ∧
      (role N l.sender).d + 1 = (role N e.dst).d ∧ e.prem = .sel ∧ e.own = [.conn] ∧
      e.concl = .sel := by
  simp only [edges, List.mem_filterMap, List.mem_finRange, true_and] at he
  obtain ⟨v, hv⟩ := he
  cases hp : parentLink N v with
  | none => rw [hp] at hv; cases hv
  | some l =>
    rw [hp] at hv
    simp only [Option.bind_some] at hv
    split at hv
    · rename_i hlt
      simp only [Option.some.injEq] at hv
      subst hv
      simp only [parentLink] at hp
      have hm := Array.mem_of_find?_eq_some hp
      have hpr := Array.find?_some hp
      simp only [beq_iff_eq] at hpr
      exact ⟨l, hm, rfl, hpr, rfl, rfl, rfl⟩
    · cases hv

theorem edge_ne (e : Edge N.size Pr) (he : e ∈ edges N) : e.src ≠ e.dst := by
  obtain ⟨l, _, hs, hd, _⟩ := mem_edges N he
  intro heq
  rw [heq] at hs
  rw [hs] at hd
  omega

end

/-! ## The roots -/

section
variable {N : Network} (s : Snapshot)

theorem update_eq (hst : structOk N = true) (v : Fin N.size) (Y : N.system.States)
    (x : N.system.Input) (hx : FatTree.Quiet N v x) :
    ∃ st, N.routers[v].step N.routers (N.states Y) x = .ok st ∧ N.system.update v Y x = st :=
  update_ok N (stepCheck_of N hst) v Y x (by
    intro a ha; rw [show x = #[] from hx] at ha; simp at ha)

theorem mem_offered {a b c d e f : Array Route} {y : Route} (h : y ∈ a) :
    y ∈ a ++ b ++ c ++ d ++ e ++ f :=
  Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ h))))

theorem conn_update (hst : structOk N = true) (hco : connStructOk N = true)
    (hcfg : ConfigsAt N s) (hvc : VCs N s) (horig : OrigOk N s) (v : Fin N.size)
    (Y : N.system.States) (x : N.system.Input) (hx : FatTree.Quiet N v x)
    (hY : ∀ w, Inv N w (Y w)) : Q N v .conn (N.system.update v Y x) := by
  have hinv := inv_update s hst hcfg hvc horig v Y x hx hY
  obtain ⟨st, hstep, heq⟩ := update_eq hst v Y x hx
  rw [heq] at hinv ⊢
  obtain ⟨ospfRes, isisRes, stat, gens, -, -, -, -, -, -, -, hmain⟩ := step_parts hstep
  have C := connFacts N hco v
  refine ⟨fun l hl => ?_, fun he => ?_⟩
  · obtain ⟨c, hc, hnr, hnet⟩ := C.links l hl
    obtain ⟨y, hy, hyn⟩ := mainRib_nonempty ⟨c, mem_offered hc, rfl, hnr⟩
    rw [← hmain] at hy
    have hf : y.nonForwarding = false := (AllFwd.tables hinv.2).1 y hy
    rw [hmain] at hy ⊢
    exact resolvable_mainRib hy hf c.network.len.isLt (by rw [hyn]; exact hnet)
  · obtain ⟨c, hc, ho⟩ := C.origin he
    refine ⟨c, ?_, ho⟩
    rw [hmain]
    refine mem_mainRib_of_min (mem_offered hc) ho.2.2.2.2.2.1 fun y _ _ _ => ?_
    simp [Rib.morePreferred, Rib.mainPreference, ho.2.2.2.1, ho.2.2.2.2.1]

end

/-! ## `edge0_0` selects its own route -/

section
variable (N : Network) (s : Snapshot)

/-- `edge0_0` redistributes its connected route to the destination. -/
def OrigLive : Prop :=
  ∀ v : Fin N.size, role N v = .e00 → ∀ p, N.routers[v].bgp = some p →
    ∃ pol, p.redistributionPolicy.bind (configAt s v).routingPolicies.find? = some pol ∧
    ∀ x : Route, Origin0 x →
    Triple (Bgp.redistribute (configAt s v) p pol .redistribute x) True
      (fun o => ∃ z, o = some z ∧ z.network = dst) (fun _ => False)

variable {N}

theorem states_self (Y : N.system.States) (v : Fin N.size) : N.states Y v = Y v := by
  simp only [Network.states, v.isLt, ↓reduceDIte]; rfl

theorem nbr_keeps (hst : structOk N = true) {Y : N.system.States} (hY : ∀ w, Inv N w (Y w))
    (v : Fin N.size) {l : BgpLink} (hl : l ∈ N.routers[v].bgpLinks) :
    KeepsBlockP block (PI N l.sender) (N.states Y l.sender) :=
  states_inv (Q := fun w y => KeepsBlockP block (PI N w) y) (fun w => (hY w).1)
    ((facts N hst v).links l hl).1

theorem origin_conv {b : Route} (h : POrigin b) {a : BgpAttrs} (ha : b.bgp = some a) :
    Conv .e00 b := by
  obtain ⟨hg, hm, h⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h a ha
  exact ⟨a, ha, hg, h1, h2, h3, h4, hm, h5, h6⟩

theorem sel_root (hst : structOk N = true) (hcfg : ConfigsAt N s) (hvc : VCs N s)
    (horig : OrigOk N s) (hlive : OrigLive N s) (v : Fin N.size) (he : role N v = .e00)
    (Y : N.system.States) (x : N.system.Input) (hx : FatTree.Quiet N v x)
    (hY : ∀ w, Inv N w (Y w)) (hown : Q N v .conn (Y v)) : Q N v .sel (N.system.update v Y x) := by
  have F := facts N hst v
  obtain ⟨p, hp, hagg, _⟩ := F.bgp
  obtain ⟨st, hstep, heq⟩ := update_eq hst v Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hstep
  rw [F.index, states_self] at hbgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hcfgv : N.routers[v].config = configAt s v := hcfg v v.isLt
  -- A candidate for the destination: the redistributed connected route.
  obtain ⟨c0, hc0, ho⟩ := hown.2 he
  obtain ⟨pol, hpol, hlv⟩ := hlive v he p hp
  obtain ⟨o, hred, L, rfl, hL⟩ := of_triple_ok (hlv c0 ho)
  have hmem : (p.redistributionPolicy, OriginMechanism.redistribute) ∈
      bgpOrigination N.routers[v].config p := by
    unfold bgpOrigination; split <;> simp
  obtain ⟨y, hy, hyn⟩ := cands_of_redistribute hc hmem (by rw [hcfgv]; exact hpol) hc0
    (by rw [hcfgv]; exact hred)
  -- Every candidate for the destination is `edge0_0`'s own.
  have hPv : ∀ z, PI N v z → POrigin z := fun z h => by unfold PI at h; rw [he] at h; exact h
  have hfit : Every (FitsP block (fun r => POrigin r ∧ ∃ a, r.bgp = some a)) cands := by
    refine bgpCandidates_fits (Pold := PI N v) (Pk := PI N) (M := fun _ _ => False) hc
      F.announcements hagg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro name mech hm pol' hpol' z hz hin
      by_cases hzb : z.isBgpRoute = true
      · intro w hw; rw [redistribute_bgpRoute hzb] at hw; cases hw
      · have hz' := hPv z hz
        have hbn : z.bgp = none := by
          cases hb : z.bgp with
          | none => rfl
          | some a => simp [Route.isBgpRoute, hb, hz'.1] at hzb
        rw [hcfgv] at hm hpol' ⊢
        have ht := horig v he p hp name mech hm pol' hpol' z (inBlock_iff.mp hin) hbn hz'.1
          hz'.2.1
        intro w hw _
        exact of_triple ht hw w rfl
    · intro ip s' hm; rw [F.external] at hm; simp at hm
    · intro l hl k _; exact (F.links l hl).2.1
    · intro l hl k _; exact (F.links l hl).2.2
    · intro l hl k hk z hz hin
      exact (send_keep s hcfg hvc hl hk hz hin).mono fun w h =>
        ⟨hPv w h.1, let ⟨a, ha, _⟩ := h.2.2; ⟨a, ha⟩⟩
    · exact (Every.ofKeepsP (hY v).1).1
    · intro a ha; rw [show x = #[] from hx] at ha; simp at ha
    · intro l hl; exact (Every.ofKeepsP (nbr_keeps hst hY v hl)).1
    · intro l hl; exact (Every.ofKeepsP (nbr_keeps hst hY v hl)).2.2.1
  -- So the best path for the destination is `edge0_0`'s own.
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
      cands).2 := congrArg Prod.snd hsel
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  have hbd : b.network = dst := hbn.trans (hyn.trans hL)
  obtain ⟨hbo, a, ha⟩ := hfit b hbc (inBlock_iff.mpr hbd)
  refine ⟨⟨b, by rw [hbest]; exact hb, hbd, ?_, Or.inl he⟩, fun hne => absurd he hne⟩
  rw [he]
  exact origin_conv hbo ha

end

/-! ## A router selects a route from its parent -/

section
variable {N : Network} (s : Snapshot)

theorem conv_learned {ρ : Role} (hρ : ρ ≠ .e00) {r : Route} (h : Conv ρ r) :
    ∃ a, r.bgp = some a ∧ Learned r a := by
  cases ρ with
  | e00 => exact absurd rfl hρ
  | _ => obtain ⟨a, ha, hl, _⟩ := h; exact ⟨a, ha, hl⟩

/-- Received from address `ip`. -/
def RF (ip : Ip) (z : Route) : Prop := ∃ a, z.bgp = some a ∧ a.receivedFrom = .ip ip

theorem exposed_best {st : Bgp.RibSettings} (h : st.multipath = false) (kept best : Array Route) :
    exposed st kept best = best := by
  simp [exposed, h]

theorem sel_edge (hst : structOk N = true) (hco : connStructOk N = true)
    (hcfg : ConfigsAt N s) (hvc : VCs N s) (horig : OrigOk N s)
    (hdom : ∀ ρ, ρ ≠ .e00 → Smt.Dominates (P ρ) (Conv ρ))
    (e : Edge N.size Pr) (hE : e ∈ edges N) (Y : N.system.States) (x : N.system.Input)
    (hx : FatTree.Quiet N e.dst x) (hY : ∀ w, Inv N w (Y w))
    (hsrc : Q N e.src .sel (Y e.src)) (hown : Q N e.dst .conn (Y e.dst)) :
    Q N e.dst .sel (N.system.update e.dst Y x) := by
  obtain ⟨lu, hlu, hsu, hd, -, -, -⟩ := mem_edges N hE
  generalize e.src = u at hsu hsrc
  generalize e.dst = v at hlu hd hx hown ⊢
  have hv : role N v ≠ .e00 := fun h => by rw [h] at hd; simp [Role.d] at hd
  have F := facts N hst v
  have C := connFacts N hco v
  obtain ⟨p, hp, hagg, hmp⟩ := F.bgp
  have hinv := inv_update s hst hcfg hvc horig v Y x hx hY
  obtain ⟨st, hstep, heq⟩ := update_eq hst v Y x hx
  rw [heq] at hinv ⊢
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hstep
  rw [F.index, states_self] at hbgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hcfgv : N.routers[v].config = configAt s v := hcfg v v.isLt
  have hPv : ∀ z, PI N v z → P (role N v) z := fun _ h => h
  -- The candidates: in the interface, and of the converged shape if they come from the parent.
  let ipu := lu.session.remoteIp
  let Pk : Nat → Route → Prop := fun w r => PI N w r ∧ (w = u.val → role N w ≠ .e00 → Conv (role N w) r)
  have hsu' : lu.sender = u.val := hsu
  have hYu : N.states Y lu.sender = Y u := by
    rw [hsu']; exact states_self Y u
  have hfit : Every (FitsP block (fun z => PI N v z ∧ (RF ipu z → Conv (role N v) z))) cands := by
    refine bgpCandidates_fits (Pold := PI N v) (Pk := Pk) (M := fun _ _ => False) hc
      F.announcements hagg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro name mech _ pol' _ z hz _ w hw
      rw [redistribute_bgpRoute (P_isBgp hv hz)] at hw; cases hw
    · intro ip s' hm; rw [F.external] at hm; simp at hm
    · intro l hl k _; exact (F.links l hl).2.1
    · intro l hl k _; exact (F.links l hl).2.2
    · intro l hl k hk z hz hin
      have hk1 := send_keep s hcfg hvc hl hk hz.1 hin
      by_cases hlu' : l.sender = u.val
      · -- The parent's routes arrive in the converged shape.
        obtain ⟨hlt, rfl⟩ := getElem?_router hk
        have hnet : z.network = dst := inBlock_iff.mp hin
        have hd' : (role N l.sender).d + 1 = (role N v).d := by rw [hlu', ← hsu']; exact hd
        have hcu : N.routers[l.sender].config = configAt s l.sender := hcfg _ hlt
        refine ⟨fun y hy w hw hin' => ⟨(hk1.1 y hy w hw hin').1, fun _ => ?_⟩,
          fun hb y hy w hw hin' => ⟨(hk1.2 hb y hy w hw hin').1, fun _ => ?_⟩⟩
        · rw [hcu] at hy
          rw [hcfgv] at hw
          have htr := transfer_of_ok hy hw
          have hconv : Conv (role N l.sender) z := by
            by_cases hue : role N l.sender = .e00
            · cases hb : z.bgp with
              | none => rw [transfer_bgp_none hb] at htr; cases htr
              | some a =>
                have hz' : POrigin z := by have := hz.1; unfold PI at this; rw [hue] at this; exact this
                rw [hue]; exact origin_conv hz' hb
            · exact hz.2 hlu' hue
          have ht := vc_of s hl hvc (deliver_mem v l hd') hnet hconv
          obtain ⟨o, ho, w', rfl, hw', _⟩ := of_triple_ok ht
          change transfer _ _ _ _ = _ at ho
          rw [htr] at ho
          cases ho
          exact hw'
        · have hue : role N l.sender = .e00 := by
            by_cases h : role N l.sender = .e00
            · exact h
            · rw [P_isBgp h hz.1] at hb; cases hb
          have hz' : POrigin z := by have := hz.1; unfold PI at this; rw [hue] at this; exact this
          have hbn : z.bgp = none := by
            cases hb' : z.bgp with
            | none => rfl
            | some a => simp [Route.isBgpRoute, hb', hz'.1] at hb
          rw [hcu, exportMainRibRoute_not_generated hz'.1] at hy
          rw [hcfgv] at hw
          have htr := transferMain_of_ok hy hw
          have ht := vc_of s hl hvc (keepMain_mem v l hue) hnet
            (show Pre ⟨role N v, role N l.sender, .keepMain, 0⟩ z from ⟨hz.1, hbn, hz'.1⟩)
          exact (of_triple ht htr w rfl).2.1
      · -- Other neighbors' routes are not received from the parent.
        refine hk1.mono fun w h => ⟨h.1, fun hrf => ?_⟩
        obtain ⟨a, ha, hra⟩ := h.2.2
        obtain ⟨a', ha', hra'⟩ := hrf
        rw [ha] at ha'; cases ha'
        rw [hra] at hra'
        have hip : l.session.remoteIp = lu.session.remoteIp := by injection hra'
        exact absurd ((C.distinct l hl lu hlu hip).trans hsu') hlu'
    · exact (Every.ofKeepsP (hY v).1).1
    · intro a ha; rw [show x = #[] from hx] at ha; simp at ha
    · intro l hl r hr hin
      refine ⟨(Every.ofKeepsP (nbr_keeps hst hY v hl)).1 r hr hin, fun hlu' hne => ?_⟩
      have hr' : r ∈ (Y u).main := by
        have : N.states Y l.sender = Y u := by rw [hlu']; exact states_self Y u
        rw [this] at hr; exact hr
      rw [hlu'] at hne ⊢
      exact hsrc.2 hne r (Array.mem_append_left _ hr') (inBlock_iff.mp hin)
    · intro l hl r hr hin
      refine ⟨(Every.ofKeepsP (nbr_keeps hst hY v hl)).2.2.1 r hr hin, fun hlu' hne => ?_⟩
      have hr' : r ∈ (Y u).bgpBest := by
        have : N.states Y l.sender = Y u := by rw [hlu']; exact states_self Y u
        rw [this] at hr; exact hr
      rw [hlu'] at hne ⊢
      exact hsrc.2 hne r (Array.mem_append_right _ hr') (inBlock_iff.mp hin)
  -- A candidate from the parent, of the converged shape.
  have Fu := facts N hst u
  obtain ⟨pu, hpu, _, _⟩ := Fu.bgp
  obtain ⟨b0, hb0, hb0n, hb0c, hb0a⟩ := hsrc.1
  have hk : N.routers[lu.sender]? = some N.routers[u] := by
    rw [hsu']; exact Array.getElem?_eq_getElem u.isLt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hlu hk
  have hcu : N.routers[u].config = configAt s lu.sender := by rw [hsu']; exact hcfg u u.isLt
  have hd' : (role N lu.sender).d + 1 = (role N v).d := hd
  have ht := vc_of s hlu hvc (deliver_mem v lu hd') hb0n (by rw [hsu']; exact hb0c)
  obtain ⟨e0, he0, z, hz, hzc, hzf⟩ := through_of_triple ht
  have he0' : Bgp.exportRoute N.routers[u].config lu.session.reverse b0 = .ok (some e0) := by
    rw [hcu]; exact he0
  have hrxs : e0 ∈ xs := by
    rw [hYu] at hxs
    refine exports_mem' hxs hpu (F.links lu hlu).2.1 hb0 ?_ he0'
    rcases hb0a with hue | hact
    · left
      rw [hue] at hb0c
      obtain ⟨a, ha, _, hself, _⟩ := hb0c
      simp [ha, hself]; exact Fu.fromRib
    · exact Or.inr hact
  have hz' : Bgp.importRoute N.routers[v].config lu.session e0 = .ok (some z) := by
    rw [hcfgv]; exact hz
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    rw [hzf.1]
    simp [hown.1 lu hlu]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 lu hlu _ hk xs hxs e0 hrxs z hz' hres
  have hzn : z.network = dst := by
    rw [(Reasoning.importRoute_network hz).1, (Reasoning.exportRoute_network he0).1, hb0n]
  have hyn : y.network = dst := (congrArg Prod.fst hyk).trans hzn
  have hyrf : RF ipu y := by
    obtain ⟨a, ha, hra⟩ := hzf.2
    have h2 : y.bgp.map (·.receivedFrom) = z.bgp.map (·.receivedFrom) :=
      congrArg (fun k => k.2.1) hyk
    rw [ha] at h2
    cases hyb : y.bgp with
    | none => rw [hyb] at h2; cases h2
    | some a' =>
      rw [hyb] at h2
      simp only [Option.map_some, Option.some.injEq] at h2
      exact ⟨a', hyb, h2.trans hra⟩
  have hyc : Conv (role N v) y := (hfit y hy (inBlock_iff.mpr hyn)).2 hyrf
  -- The best paths are of the converged shape.
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
      cands).2 := congrArg Prod.snd hsel
  have hdomv := selectBgp_dominant_of (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main)
    (old := (Y v).bgp) (p := dst) (C := P (role N v)) (S := Conv (role N v))
    (fun c hc' hcn => (hfit c hc' (inBlock_iff.mpr hcn)).1)
    (fun c hcP => by
      obtain ⟨a, ha, hl⟩ := P_bgp hv hcP
      simp [ha, BgpAttrs.isTrackableLocal, hl.2.2.2.2.2.2.2.1])
    ⟨y, hy, hyn, hyc⟩ (hdom _ hv)
  rw [← hbest] at hdomv
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  rw [← hbest] at hb
  have hbd : b.network = dst := hbn.trans hyn
  have hbc : Conv (role N v) b := hdomv b hb hbd
  -- The main RIB: the best paths are the only routes for the destination.
  have hbase : N.routers[v].base.all (outsideB block ·.network) = true := by
    rw [Array.all_eq_true']
    intro y hy
    rcases F.base y hy with h | ⟨he, _⟩
    · exact h
    · exact absurd he hv
  obtain ⟨others, hothers, hmain⟩ := step_main_blockP hstep
    (blockRouter s hst hcfg hvc horig v) hbase
    (by rw [F.index, states_self]; exact (hY v).1)
    (by intro l hl; rw [F.ospfLinks] at hl; simp at hl)
    (by intro l hl; rw [F.isisLinks] at hl; simp at hl)
  rw [hp] at hmain
  dsimp only at hmain
  rw [exposed_best hmp] at hmain
  have hmainC : ∀ r ∈ st.main, r.network = dst → Conv (role N v) r := by
    intro r hr hrn
    rw [hmain] at hr
    have hr := mem_mainRib hr
    rcases Array.mem_append.mp hr with h | h
    · exact absurd (inBlock_iff.mpr hrn) (hothers r h)
    · exact hdomv r (Array.mem_filter.mp h).1 hrn
  refine ⟨⟨b, hb, hbd, hbc, Or.inr ?_⟩, fun _ r hr hrn => ?_⟩
  · obtain ⟨a, ha, hl⟩ := conv_learned hv hbc
    have hbm : b ∈ st.main := by
      rw [hmain]
      refine mem_mainRib_of_min (Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by
        simp [hl.2.2.2.1]⟩)) hl.2.2.2.1 fun y hy hyn' _ => ?_
      rcases Array.mem_append.mp hy with h | h
      · exact absurd (inBlock_iff.mpr (hyn'.trans hbd)) (hothers y h)
      · obtain ⟨a', ha', hl'⟩ := conv_learned hv (hdomv y (Array.mem_filter.mp h).1 (hyn'.trans hbd))
        simp [Rib.morePreferred, Rib.mainPreference, hl.2.1, hl.2.2.1, hl'.2.1, hl'.2.2.1]
    rw [hmain] at hbm ⊢
    exact isActive_mainRib hbm
  · rcases Array.mem_append.mp hr with h | h
    · exact hmainC r h hrn
    · exact hdomv r h hrn

end

end FatTree.PlainSol
