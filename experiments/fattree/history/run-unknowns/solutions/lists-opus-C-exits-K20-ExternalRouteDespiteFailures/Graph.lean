import experiments.fattree.runs.trial.Main
import experiments.fattree.runs.trial.Fabric

/-!
# The converges-before graph

Indices: `base` (the router's own connected routes resolve its neighbors' addresses) and
`route` (the router selects a route for the prefix, active in its main RIB).
CB-roots: `base` at every router; `route` at every core whose announcement is not missing.
CB-edges: `route` over every downward link open to the tenants.
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Theory LeanBatfish.Smt Std.WP
open IndexedCBGraph

set_option maxRecDepth 100000
attribute [local irreducible] FatTree.Exits.K20.network FatTree.Exits.K20.snapshot

inductive Idx where
  | base
  | route
  deriving DecidableEq

def rootsOf (W : List (Fin network.size)) : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, own := [], concl := .base }) ++
  ((List.finRange network.size).filter (fun c => role c.val == 2 && !(W.contains c))).map
    (fun c => { router := c, own := [.base], concl := .route })

def openFor (S : List Nat) (u v : Nat) : Bool := (closedOf u v).all fun t => !(S.contains t)

def edgesOf (S : List Nat) : List (Edge network.size Idx) :=
  (List.finRange network.size).flatMap fun v => network.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < network.size then
      if isDown l.sender v.val && openFor S l.sender v.val then
        some { src := ⟨l.sender, h⟩, prem := .route, dst := v, own := [.base], concl := .route }
      else none
    else none

def Qof (p : Prefix) (v : Fin network.size) : Idx → RouterState → Prop
  | .base, X => (∀ l ∈ network.routers[v].bgpLinks,
      Bgp.resolvable (Rib.ofRoutes X.main) l.session.remoteIp = true) ∧
      ∀ e ∈ network.routers[v].externalPeers, Bgp.resolvable (Rib.ofRoutes X.main) e.1 = true
  | .route, X => ∃ r ∈ X.bgpBest, r.network = p ∧ (Rib.ofRoutes X.main).isActive r = true

def Inv (p : Prefix) (bs : Nat → Bool) (v : Fin network.size) (X : RouterState) : Prop :=
  KeepsBlockP (· == p) (Intf bs v.val) X ∧ AllFwd X

theorem ne_of_external {p q : Prefix} (hp : External p) (hq : fabricBlocks.any (·.containsPrefix q) = true) :
    q ≠ p := by
  intro h; subst h
  obtain ⟨b, hb, hc⟩ := List.any_eq_true.mp hq
  rw [hp b hb] at hc; cases hc

theorem all_empty {α : Type} {f : α → Bool} {a : Array α} (h : a.isEmpty = true) : a.all f = true := by
  rw [Array.isEmpty_iff.mp h]; simp

theorem isBgp_of_Rt {Q : BgpAttrs → Prop} {r : Route} (h : Rt Q r) : r.isBgpRoute = true :=
  isBgp_of h.1 (h.2.2.elim fun a ha => ⟨a, ha.1, ha.2⟩)

theorem states_keeps {p : Prefix} {bs : Nat → Bool} {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv p bs w (Y w)) (k : Nat) :
    KeepsBlockP (· == p) (Intf bs k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  by_cases h : k < network.size
  · rw [dif_pos h]; exact hY ⟨k, h⟩
  · rw [dif_neg h]; exact ⟨keepsBlockP_empty, fun y hy => by simp [RouterState.routes] at hy⟩

theorem wanAs_ok : allR (fun i r => role i != 2 || r.externalPeers.all fun e =>
    decide (4200000000 ≤ e.2.localAs)) = true := by native_decide

/-- The block conditions of router `v`. -/
theorem blockRouter (hL : LinksOk) (hW : WanOk) {p : Prefix} (hp : External p) {bs : Nat → Bool}
    (hbs : (bs 1 || bs 2 || bs 3 || bs 4 || bs 5 || bs 6 || bs 7 || bs 8) = true)
    (v : Fin network.size) :
    BlockRouterP network (· == p) (Intf bs) (Menu bs) network.routers[v] := by
  have he := of_allR empties_ok v
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hst, hgen⟩, hol⟩, hi1⟩, hi2⟩, hospf⟩, hisis⟩, hann⟩, hoL⟩, hiL⟩, hap⟩, hfwd⟩ := he
  have hb := of_allR bgp_ok v
  have hbase := of_allR base_ok v
  have hlk := of_allR links_ok v
  simp only [Array.all_eq_true', Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hlk
  have hidx := index_eq v
  refine ⟨?_, all_empty hst, all_empty hgen, all_empty hol, all_empty hi1, all_empty hi2, ?_, ?_, ?_⟩
  · intro y hy hin
    exact absurd (by simpa using hin) (ne_of_external hp (Array.all_eq_true'.mp hbase y hy))
  · unfold OspfOwnP; rw [hospf]; trivial
  · unfold IsisOwnP; rw [hisis]; trivial
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Array.all_eq_true'.mpr fun a ha => by rw [Array.isEmpty_iff.mp hann] at ha; simp at ha
    · intro q hq
      rw [hq] at hb
      simp only [Bool.and_eq_true] at hb
      exact all_empty hb.1
    · intro q _ name mech _ pol _ x hx _ y hy
      rw [redistribute_bgp (isBgp_of_Rt hx)] at hy
      cases hy
    · intro ip s hs x hx _ y hy _
      have hcore : role v.val = 2 := by
        have := of_allR peers_ok v
        simp only [Bool.or_eq_true, beq_iff_eq] at this
        rcases this with h | h
        · exact h
        · rw [Array.isEmpty_iff.mp h] at hs; simp at hs
      have hlas := of_allR wanAs_ok v
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Array.all_eq_true', decide_eq_true_eq] at hlas
      have hlas := (hlas.resolve_left (by simp [hcore])) _ hs
      obtain ⟨hrt, hnh, hf⟩ := hx
      have hmenu : Rt (MenuA bs s.localAs) x := Rt_mono hrt fun a ha =>
        ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1,
          fun e he => ha.2.2.2.2.1 e (edgeASes_ge e he),
          fun e he => ha.2.2.2.2.1 e (aggrASes_ge e he),
          ha.2.2.2.2.1 _ hlas, ha.2.2.2.2.2⟩
      have ht := hW.wan v ip s hs bs x hmenu hnh hbs hf
      rw [config_eq v] at hy
      have hz := (of_tripleE ht hy).1 y rfl
      rw [hidx]
      have h2 := role2.mp hcore
      simp only [Intf, show ¬ v.val < 200 by omega, show v.val < 300 by omega, ↓reduceIte]
      exact hz
    · intro l hl k hk
      exact (hlk l hl).1.1.2 |> fun h => by simpa using h
    · intro l hl k hk
      have := (hlk l hl).1.2
      exact all_empty (by simpa using this)
    · intro l hl k hk x hx hin
      have hs : l.sender < network.size := by rw [size_eq]; exact (hlk l hl).1.1.1.1
      have hkk : k = network.routers[(⟨l.sender, hs⟩ : Fin network.size)] := by
        have : network.routers[l.sender]? = some network.routers[(⟨l.sender, hs⟩ : Fin network.size)] :=
          Array.getElem?_eq_getElem hs
        rw [this] at hk; cases hk; rfl
      have hcu : k.config = configAt snapshot l.sender := by rw [hkk, config_eq]
      refine sendFitsP_of_bgp (cu := configAt snapshot l.sender) hcu (isBgp_of_Rt hx) ?_
      rw [config_eq v, hidx]
      exact triple_intro fun o ho z hz => send_vc hL bs v hl x hx o ho z hz

theorem cTen_eq : ∀ t, 1 ≤ t → t ≤ 8 → FatTree.tenantTag t = cTen t := by
  intro t h1 h8
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | t
  all_goals first | omega | decide

theorem tenL_of {S : List Nat} {cs : CommunitySet}
    (h : ∀ t, 1 ≤ t → t ≤ 8 → (cs.contains (FatTree.tenantTag t) = true ↔ t ∈ S)) {a : BgpAttrs}
    (ha : a.communities = cs) : TenL (fun t => decide (t ∈ S)) a := by
  have g : ∀ t, 1 ≤ t → t ≤ 8 → a.communities.contains (cTen t) = decide (t ∈ S) := by
    intro t h1 h8
    rw [ha, ← cTen_eq t h1 h8]
    by_cases hm : t ∈ S
    · simp [hm, (h t h1 h8).mpr hm]
    · simp only [hm, decide_false]
      cases hc : cs.contains (FatTree.tenantTag t)
      · rfl
      · exact absurd ((h t h1 h8).mp hc) hm
  exact ⟨g 1 (by omega) (by omega), g 2 (by omega) (by omega), g 3 (by omega) (by omega),
    g 4 (by omega) (by omega), g 5 (by omega) (by omega), g 6 (by omega) (by omega),
    g 7 (by omega) (by omega), g 8 (by omega) (by omega)⟩

/-- An announcement of the prefix in order is on the menu. -/
theorem menu_of {p : Prefix} (hp : FatTree.External p) {S : List Nat} (i : Nat) {ip : Ip} {net : Prefix}
    {path : AsPath} {cs : CommunitySet} {med : Nat} {origin : OriginType} (hnet : net = p)
    (hio : FatTree.InOrder S (FatTree.announcement ip net path cs med origin)) :
    Menu (fun t => decide (t ∈ S)) i ip (FatTree.announcement ip net path cs med origin) := by
  obtain ⟨hten, hdown, hext, hnoexp, hnoadv, has⟩ := hio
  refine ⟨⟨rfl, rfl, _, rfl, ?_, ?_, ?_, ?_, ?_, tenL_of hten rfl⟩, rfl, ?_⟩
  · exact hext
  · exact hdown
  · exact hnoadv
  · exact hnoexp
  · intro y hy
    cases hc : Bgp.AsPath.containsAs path y
    · rfl
    · exfalso
      simp only [Bgp.AsPath.containsAs, Bgp.AsSet.contains, Array.any_eq_true, Array.contains_iff_mem] at hc
      obtain ⟨k, hk, hm⟩ := hc
      have := has path[k] (by simp [Route.asPath, FatTree.announcement]) y hm
      exact absurd hy (Nat.not_le.mpr this)
  · show fabricList.permits net = false
    rw [hnet]; exact fabric_of_external hp

theorem bits_some {S : List Nat} (hne : S ≠ []) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) :
    ((fun t => decide (t ∈ S)) 1 || (fun t => decide (t ∈ S)) 2 || (fun t => decide (t ∈ S)) 3 ||
      (fun t => decide (t ∈ S)) 4 || (fun t => decide (t ∈ S)) 5 || (fun t => decide (t ∈ S)) 6 ||
      (fun t => decide (t ∈ S)) 7 || (fun t => decide (t ∈ S)) 8) = true := by
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil S hne
  have := hS t ht
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | t
  all_goals first | omega | simp [ht]

/-- **Updates keep the invariant.** -/
theorem inv_update (hL : LinksOk) (hW : WanOk) {p : Prefix} (hp : FatTree.External p) {S : List Nat}
    (hne : S ≠ []) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) {W : List (Fin network.size)} (v : Fin network.size)
    (Y : Fin network.size → RouterState) (x : Input) (hx : FatTree.Announced network p S W v x)
    (hY : ∀ w, Inv p (fun t => decide (t ∈ S)) w (Y w)) :
    Inv p (fun t => decide (t ∈ S)) v (network.system.update v Y x) := by
  have hnh : ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
    intro a ha
    obtain ⟨net, path, cs, med, origin, heq⟩ := hx.1 a ha
    rw [heq]; rfl
  obtain ⟨st, hst, hup⟩ := update_ok network stepCheck_ok v Y x hnh
  rw [hup]
  refine ⟨?_, ?_⟩
  · rw [← index_eq v]
    refine step_blockP hst (blockRouter hL hW hp (bits_some hne hS) v) ?_ ?_
      (fun l _ => (states_keeps hY l.sender).1) (fun l _ => (states_keeps hY l.sender).1)
      (fun l _ => (states_keeps hY l.sender).1)
    · rw [index_eq]; exact (states_keeps hY v.val).1
    · intro a ha hin
      obtain ⟨net, path, cs, med, origin, heq⟩ := hx.1 a ha
      have hnet : net = p := by
        have : (a.2.network == p) = true := hin
        rw [heq] at this; simpa [FatTree.announcement] using this
      have hio := hx.2.1 a ha (by rw [heq]; exact hnet)
      rw [heq] at hio ⊢
      exact menu_of hp _ hnet hio
  · have he := of_allR empties_ok v
    simp only [Bool.and_eq_true] at he
    refine step_fwd hst he.2 (fun k => (states_keeps hY k).2) ?_
    intro a ha
    obtain ⟨net, path, cs, med, origin, heq⟩ := hx.1 a ha
    rw [heq]; rfl

/-! ## After an update -/

section Update

variable (hL : LinksOk) (hW : WanOk) {p : Prefix} (hp : FatTree.External p) {S : List Nat}
  (hne : S ≠ []) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) {W : List (Fin network.size)}

include hL hW hp hne hS in
/-- A route for the prefix among the best paths makes one active in the main RIB. -/
theorem active_of_best (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Announced network p S W v x) (hY : ∀ w, Inv p (fun t => decide (t ∈ S)) w (Y w))
    {st : RouterState} (hst : network.routers[v].step network.routers (network.states Y) x = .ok st)
    (hinv : Inv p (fun t => decide (t ∈ S)) v st) {b : Route} (hb : b ∈ st.bgpBest) (hbp : b.network = p) :
    ∃ y ∈ st.bgpBest, y.network = p ∧ (Rib.ofRoutes st.main).isActive y = true := by
  have hbase : network.routers[v].base.all (outsideB (· == p) ·.network) = true := by
    have := of_allR base_ok v
    refine Array.all_eq_true'.mpr fun y hy => ?_
    have hne' := ne_of_external hp (Array.all_eq_true'.mp this y hy)
    simp [outsideB, hne']
  obtain ⟨others, hoth, hmain⟩ := step_main_blockP hst (blockRouter hL hW hp (bits_some hne hS) v) hbase
    (by rw [index_eq]; exact (states_keeps hY v.val).1) (fun l _ => (states_keeps hY l.sender).1)
    (fun l _ => (states_keeps hY l.sender).1)
  have hbgp := of_allR bgp_ok v
  cases hq : network.routers[v].bgp with
  | none => rw [hq] at hbgp; cases hbgp
  | some q =>
    rw [hq] at hbgp
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hbgp
    have hexp : exposed (Bgp.ribSettings q) st.bgp st.bgpBest = st.bgpBest := by
      simp [exposed, hbgp.2]
    rw [hq] at hmain
    simp only [hexp] at hmain
    have hbnr : b.nonRouting = false := by
      have := (Every.ofKeepsP hinv.1).2.2.1 b hb (by simp [hbp])
      exact this.2.1
    obtain ⟨y, hy, hyp⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
      ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by simp [hbnr]⟩), hbp, hbnr⟩
    have hy' := mem_mainRib hy
    rcases Array.mem_append.mp hy' with h | h
    · exact absurd (by simp [hyp]) (hoth y h)
    · refine ⟨y, (Array.mem_filter.mp h).1, hyp, ?_⟩
      rw [hmain]; exact isActive_mainRib hy

include hL hW hp hne hS in
/-- A candidate for the prefix gives a best path for it. -/
theorem best_of_cand (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    {st : RouterState} (hst : network.routers[v].step network.routers (network.states Y) x = .ok st)
    {q : BgpProcess} (hq : network.routers[v].bgp = some q) {cands : Array Route}
    (hc : network.routers[v].bgpCandidates network.routers q (network.states Y)
      (network.states Y network.routers[v].index)
      (Rib.ofRoutes (network.states Y network.routers[v].index).main) x = .ok cands)
    {c : Route} (hcm : c ∈ cands) (hcp : c.network = p) : ∃ b ∈ st.bgpBest, b.network = p := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  obtain ⟨cands', hc', hsel⟩ := Router.bgpStep_cands hq hbgp
  rw [hc] at hc'; cases hc'
  have : st.bgpBest = (selectBgp (Bgp.ribSettings q) _ _ cands).2 := congrArg Prod.snd hsel
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings q)
    (main := Rib.ofRoutes (network.states Y network.routers[v].index).main)
    (old := (network.states Y network.routers[v].index).bgp) hcm
  exact ⟨b, this ▸ hb, hbn.trans hcp⟩

end Update

/-! ## The CB-graph's conditions -/

section VCs

variable (hL : LinksOk) (hW : WanOk) {p : Prefix} (hp : FatTree.External p) {S : List Nat}
  (hne : S ≠ []) (hS : ∀ t ∈ S, 1 ≤ t ∧ t ≤ 8) {W : List (Fin network.size)}

theorem nh_of (W : List (Fin network.size)) {v : Fin network.size} {x : Input}
    (hx : FatTree.Announced network p S W v x) : ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨net, path, cs, med, origin, heq⟩ := hx.1 a ha
  rw [heq]; rfl

theorem resolvable_of_base {rs : Array Route} {ip : Ip} {y : Route} (hy : y ∈ rs)
    (hnr : y.nonRouting = false) (hnet : y.network = Prefix.make ip y.network.len)
    (hfwd : Every Fwd (mainRib rs)) : Bgp.resolvable (Rib.ofRoutes (mainRib rs)) ip = true := by
  obtain ⟨y', hy', hyn⟩ := mainRib_nonempty ⟨y, hy, rfl, hnr⟩
  exact resolvable_mainRib hy' (hfwd y' hy') (len := y.network.len.val) y.network.len.isLt
    (by rw [hyn, Fin.eta]; exact hnet)

include hL hW hp hne hS in
theorem root_base (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : FatTree.Announced network p S W v x) (hY : ∀ w, Inv p (fun t => decide (t ∈ S)) w (Y w)) :
    Qof p v .base (network.system.update v Y x) := by
  have hinv := inv_update hL hW hp hne hS v Y x hx hY
  obtain ⟨st, hst, hup⟩ := update_ok network stepCheck_ok v Y x (nh_of W hx)
  rw [hup] at hinv ⊢
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hfwd : Every Fwd st.main := (AllFwd.tables hinv.2).1
  simp only [Qof]
  rw [hmain] at hfwd ⊢
  have hres := of_allR resolve_ok v
  simp only [Bool.and_eq_true, Array.all_eq_true', Array.any_eq_true', Bool.not_eq_true',
    beq_iff_eq] at hres
  refine ⟨fun l hl => ?_, fun e he => ?_⟩
  · obtain ⟨y, hy, ⟨hnr, _⟩, hnet⟩ := hres.1 l hl
    exact resolvable_of_base (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hy))))) hnr hnet hfwd
  · obtain ⟨y, hy, ⟨hnr, _⟩, hnet⟩ := hres.2 e he
    exact resolvable_of_base (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hy))))) hnr hnet hfwd

theorem states_eq (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  unfold Network.states; rw [dif_pos v.isLt]

include hL hW hp hne hS in
theorem root_route (c : Fin network.size) (hc : role c.val = 2) (hcW : c ∉ W)
    (Y : Fin network.size → RouterState) (x : Input) (hx : FatTree.Announced network p S W c x)
    (hY : ∀ w, Inv p (fun t => decide (t ∈ S)) w (Y w)) (hown : Qof p c .base (Y c)) :
    Qof p c .route (network.system.update c Y x) := by
  have hinv := inv_update hL hW hp hne hS c Y x hx hY
  obtain ⟨st, hst, hup⟩ := update_ok network stepCheck_ok c Y x (nh_of W hx)
  rw [hup] at hinv ⊢
  have hcore : FatTree.IsCore network c := by
    have := of_allR tier_ok c
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    have h2 := role2.mp hc
    have := this.2
    simp only [h2, and_self, decide_true] at this
    exact (beq_iff_eq.mp this)
  obtain ⟨a, ha, hap, e, he, hea⟩ := hx.2.2 hcore hcW
  -- The peer the router takes the announcement from.
  obtain ⟨e', hf⟩ : ∃ e', network.routers[c].externalPeers.find? (·.1 == a.1) = some e' := by
    cases hf : network.routers[c].externalPeers.find? (·.1 == a.1) with
    | none =>
      have := Array.find?_eq_none.mp hf e he
      simp [hea] at this
    | some e' => exact ⟨e', rfl⟩
  have he' := Array.mem_of_find?_eq_some hf
  have hea' : e'.1 = a.1 := by simpa using Array.find?_some hf
  obtain ⟨net, path, cs, med, origin, heq⟩ := hx.1 a ha
  have hnet : net = p := by rw [heq] at hap; exact hap
  have hio := hx.2.1 a ha hap
  rw [heq] at hio
  obtain ⟨hrt, hnh, hfab⟩ := menu_of hp c.val hnet hio
  have hlas := of_allR wanAs_ok c
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Array.all_eq_true', decide_eq_true_eq] at hlas
  have hlas := (hlas.resolve_left (by simp [hc])) _ he'
  have hmenu : Rt (MenuA (fun t => decide (t ∈ S)) e'.2.localAs) a.2 := by
    rw [heq]
    exact Rt_mono hrt fun a ha =>
      ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, fun e he => ha.2.2.2.2.1 e (edgeASes_ge e he),
        fun e he => ha.2.2.2.2.1 e (aggrASes_ge e he), ha.2.2.2.2.1 _ hlas, ha.2.2.2.2.2⟩
  have ht := hW.wan c e'.1 e'.2 he' _ a.2 hmenu (by rw [heq, hea']; exact hnh) (bits_some hne hS)
    (by rw [heq]; exact hfab)
  obtain ⟨o, ho, hpost⟩ := of_triple_ok ht
  obtain ⟨z, rfl, hznh⟩ := hpost.2
  -- The candidates of the BGP RIB.
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  have hbgpOk := of_allR bgp_ok c
  cases hq : network.routers[c].bgp with
  | none => rw [hq] at hbgpOk; cases hbgpOk
  | some q =>
    obtain ⟨cands, hcands, _⟩ := Router.bgpStep_cands hq hbgp
    have himp : Bgp.importRoute network.routers[c].config e'.2 a.2 = .ok (some z) := by
      rw [config_eq]; exact ho
    have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[c].index).main) z = true := by
      unfold resolvedIn
      rw [hznh, index_eq, states_eq]
      simp only [Bool.or_eq_true]
      exact Or.inr (hown.2 e' he')
    obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).1 a ha e' hf z himp hres
    have hyp : y.network = p := by
      have h1 := congrArg Prod.fst hyk
      simp only [sourceKey] at h1
      rw [h1, (LeanBatfish.Reasoning.importRoute_network ho).1, heq]
      exact hnet
    obtain ⟨b, hb, hbp⟩ := best_of_cand hL hW hp hne hS c Y x hst hq hcands hy hyp
    exact active_of_best hL hW hp hne hS c Y x hx hY hst hinv hb hbp


theorem closed_ok : closedData.all (fun x => x.2.2.all fun t => decide (1 ≤ t ∧ t ≤ 8)) = true := by
  native_decide

theorem closedOf_range {u v t : Nat} (ht : t ∈ closedOf u v) : 1 ≤ t ∧ t ≤ 8 := by
  unfold closedOf at ht
  cases hf : closedData.find? (fun x => x.1 == hostAt u && x.2.1 == hostAt v) with
  | none => rw [hf] at ht; simp at ht
  | some x =>
    rw [hf] at ht
    simp only [Option.map_some, Option.getD_some] at ht
    have hx := List.mem_of_find?_eq_some hf
    have := List.all_eq_true.mp closed_ok x hx
    simpa using List.all_eq_true.mp this t ht

theorem ras_ok : allR (fun i r => r.bgpLinks.all fun l => !isDown l.sender i ||
    (if role l.sender == 2 then aggrASes.contains l.session.localAs
      else edgeASes.contains l.session.localAs)) = true := by native_decide

include hL hW hp hne hS in
theorem edge_route (u v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hlu : l.sender = u.val) (hd : isDown u.val v.val = true)
    (hopen : openFor S u.val v.val = true)
    (Y : Fin network.size → RouterState) (x : Input) (hx : FatTree.Announced network p S W v x)
    (hY : ∀ w, Inv p (fun t => decide (t ∈ S)) w (Y w)) (hsrc : Qof p u .route (Y u))
    (hown : Qof p v .base (Y v)) :
    Qof p v .route (network.system.update v Y x) := by
  have hinv := inv_update hL hW hp hne hS v Y x hx hY
  obtain ⟨st, hst, hup⟩ := update_ok network stepCheck_ok v Y x (nh_of W hx)
  rw [hup] at hinv ⊢
  obtain ⟨r0, hr0, hr0p, hact⟩ := hsrc
  have hI : Intf (fun t => decide (t ∈ S)) u.val r0 :=
    (Every.ofKeepsP (hY u).1).2.2.1 r0 hr0 (by simp [hr0p])
  -- The delivery condition of the link.
  have hclosed : ∀ a : BgpAttrs, TenL (fun t => decide (t ∈ S)) a →
      ∀ t ∈ closedOf l.sender v.val, a.communities.contains (cTen t) = false := by
    intro a ha t ht
    have hr := closedOf_range ht
    rw [tenL_bit ha hr.1 hr.2]
    have := List.all_eq_true.mp hopen t (hlu ▸ ht)
    simpa using this
  have hras := of_allR ras_ok v
  simp only [Array.all_eq_true', Bool.or_eq_true, Bool.not_eq_true'] at hras
  have hras := hras l hl
  have hd' : isDown l.sender v.val = true := hlu ▸ hd
  have hras := hras.resolve_left (by simp [hd'])
  have hpre : Pre (.del (role l.sender == 2) (closedOf l.sender v.val) l.session.localAs) r0 := by
    have hd2 := hd'
    simp only [isDown, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, role2, role1, role0] at hd2
    simp only [Intf] at hI
    rw [← hlu] at hI
    rcases hd2 with ⟨hu, _⟩ | ⟨hu, _⟩
    · have hc : (role l.sender == 2) = true := by simp [role2.mpr hu]
      rw [hc] at hras ⊢
      simp only [↓reduceIte, List.contains_iff_mem] at hras
      simp only [show ¬ l.sender < 200 by omega, show l.sender < 300 by omega, ↓reduceIte] at hI
      exact Rt_mono hI fun a ha => ⟨⟨ha.1.1.1, ha.1.1.2.1, ha.1.1.2.2.1, ha.1.1.2.2.2.1⟩,
        hclosed a ha.2, ha.1.2 _ hras⟩
    · have hc : (role l.sender == 2) = false := by simp [role1.mpr hu]
      rw [hc] at hras ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, List.contains_iff_mem] at hras
      simp only [hu, ↓reduceIte] at hI
      exact Rt_mono hI fun a ha => ⟨ha.1.1, hclosed a ha.2, ha.1.2 _ hras⟩
  have hm := mem_specs (keep := keepDel) v hl
    (lb := .del (role l.sender == 2) (closedOf l.sender v.val) l.session.localAs)
    (by simp [labelsOf, hd']) (by simp [keepDel])
  have hvc := hL.del _ hm r0 (fun _ h => nomatch h) hpre
  simp only [tblOf, Post, Err, xfer_false] at hvc
  obtain ⟨e, hexp, z, himp, hznh⟩ := through_of_triple hvc
  -- The sender exports it, the receiver imports it.
  have hs : l.sender < network.size := by rw [hlu]; exact u.isLt
  have hk : network.routers[l.sender]? = some network.routers[u] := by
    rw [Array.getElem?_eq_getElem hs]; simp [hlu]
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts hst
  have hbgpOk := of_allR bgp_ok v
  cases hq : network.routers[v].bgp with
  | none => rw [hq] at hbgpOk; cases hbgpOk
  | some q =>
    obtain ⟨cands, hcands, _⟩ := Router.bgpStep_cands hq hbgp
    obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
    have hbgpU := of_allR bgp_ok u
    cases hqu : network.routers[u].bgp with
    | none => rw [hqu] at hbgpU; cases hbgpU
    | some qu =>
      have hlk := of_allR links_ok v
      simp only [Array.all_eq_true', Bool.and_eq_true, Bool.not_eq_true'] at hlk
      have hap : l.session.reverse.additionalPaths = false := (hlk l hl).1.1.2
      have hst' : network.states Y l.sender = Y u := by rw [hlu]; exact states_eq Y u
      have hexp' : Bgp.exportRoute network.routers[u].config l.session.reverse r0 = .ok (some e) := by
        rw [config_eq, ← hlu]; exact hexp
      have hex := exports_mem hxs hqu hap (hst' ▸ hr0) (hst' ▸ hact) hexp'
      have himp' : Bgp.importRoute network.routers[v].config l.session e = .ok (some z) := by
        rw [config_eq]; exact himp
      have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[v].index).main) z = true := by
        unfold resolvedIn
        rw [hznh, index_eq, states_eq]
        simp only [Bool.or_eq_true]
        exact Or.inr (hown.1 l hl)
      obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hex z himp' hres
      have hyp : y.network = p := by
        have h1 := congrArg Prod.fst hyk
        simp only [sourceKey] at h1
        rw [h1, (LeanBatfish.Reasoning.importRoute_network himp).1,
          (LeanBatfish.Reasoning.exportRoute_network hexp).1]
        exact hr0p
      obtain ⟨b, hb, hbp⟩ := best_of_cand hL hW hp hne hS v Y x hst hq hcands hy hyp
      exact active_of_best hL hW hp hne hS v Y x hx hY hst hinv hb hbp

end VCs

end FatTree.Exits.K20.Trial
