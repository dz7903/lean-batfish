import experiments.fattree.runs.trial.Graph

/-!
# The CB-graph of the fat tree with 4 pods under the policy `open`

The invariant (`Inv`): every route a router holds for the destination is one of `U`, and every
route it holds is usable for forwarding. The converged predicates (`Q`): `conn`, the main RIB
has a route for each connected prefix of the router; `has`, the router has a best route for
the destination that it sends on. Each router reaches `conn` in any update; `edge0_0` reaches
`has` once it has `conn`; and over each link of `edges`, a router with `conn` reaches `has`
once its neighbor has `has`.
-/

namespace FatTree.Open.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph Reasoning

def Inv (v : Fin network.size) (s : RouterState) : Prop := KeepsBlock block (U v.val) s ∧ AllFwd s

def Q (v : Fin network.size) : P → RouterState → Prop
  | .conn, s => ∃ rs, s.main = mainRib rs ∧ ∀ c ∈ network.routers[v].base, c.nonRouting = false →
      ∃ y ∈ mainRib rs, y.network = c.network
  | .has, s => ∃ y ∈ s.bgpBest, y.network = FatTree.dst ∧ (y.nonRouting = false → 20 ≤ y.admin) ∧
      ((Rib.ofRoutes s.main).isActive y = true ∨ y.bgp.map (·.receivedFrom) = some .self)

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, RouterState.routes, Every]

theorem states_inv {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock block (U k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact ⟨keepsBlock_empty, allFwd_empty⟩

theorem states_eq (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  unfold Network.states; simp

theorem states_index (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y network.routers[v].index = Y v := by
  rw [check_index]; exact states_eq Y v

theorem open_nh {v : Fin network.size} {x : Input} (hx : Open network v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨n, ap, cs, med, o, h⟩ := hx a ha
  rw [h]; rfl

theorem open_fwd {v : Fin network.size} {x : Input} (hx : Open network v x) :
    ∀ a ∈ x, Fwd a.2 := by
  intro a ha
  obtain ⟨n, ap, cs, med, o, h⟩ := hx a ha
  rw [h]; rfl

/-- The input without its routes for the destination, which the cores reject. -/
abbrev filt (x : Input) : Input := x.filter fun a => a.2.network != FatTree.dst

theorem routerOk (v : Fin network.size) : network.routerOkB network.routers[v] = true := by
  have := check_step
  simp only [Network.stepCheck, Array.all_eq_true'] at this
  exact this _ (Array.getElem_mem _)

theorem update_spec (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Open network v x) :
    ∃ st, network.routers[v].step network.routers (network.states Y) (filt x) = .ok st ∧
      network.system.update v Y x = st := by
  obtain ⟨st, hst, hup⟩ := update_ok network check_step v Y x (open_nh hx)
  refine ⟨st, ?_, hup⟩
  rw [← step_filter (check_wan v) (routerOk_of (routerOk v)).policies (open_nh hx)]
  exact hst

theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Open network v x) (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, rfl⟩ := update_spec v Y x hx
  refine ⟨?_, ?_⟩
  · have := step_block hst (check_block v) (states_inv hY _).1 ?_ (fun l _ => (states_inv hY _).1)
      (fun l _ => (states_inv hY _).1) (fun l _ => (states_inv hY _).1)
    · rwa [check_index] at this
    · intro a ha hb
      have := (Array.mem_filter.mp ha).2
      simp only [InBlock, block, beq_iff_eq] at hb
      simp [hb] at this
  · exact step_fwd hst (check_fwd v) (fun k => (states_inv hY k).2)
      (fun a ha => open_fwd hx a (Array.mem_filter.mp ha).1)

theorem conn_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Open network v x) : Q v .conn (network.system.update v Y x) := by
  obtain ⟨st, hst, rfl⟩ := update_spec v Y x hx
  obtain ⟨_, _, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun c hc hnr => ?_⟩
  exact mainRib_nonempty ⟨c, Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hc)))), rfl, hnr⟩

/-- A router other than `edge0_0` with a candidate for the destination selects one that it
sends on: the only routes for the destination its main RIB is offered are its best paths. -/
theorem has_of_cand {w : Fin network.size} (hw : w.val ≠ 12) {Y : Fin network.size → RouterState}
    {x : Input} (hY : ∀ v, Inv v (Y v)) {st : RouterState}
    (hst : network.routers[w].step network.routers (network.states Y) (filt x) = .ok st)
    (hinv : Inv w st) {p : BgpProcess} (hp : network.routers[w].bgp = some p)
    (hcand : ∀ cands, network.routers[w].bgpCandidates network.routers p (network.states Y)
      (network.states Y network.routers[w].index)
      (Rib.ofRoutes (network.states Y network.routers[w].index).main) (filt x) = .ok cands →
      ∃ c ∈ cands, c.network = FatTree.dst) : Q w .has st := by
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  obtain ⟨c, hcm, hcn⟩ := hcand cands hc
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[w].index).main)
    (old := (network.states Y network.routers[w].index).bgp) hcm
  have hb' : b ∈ st.bgpBest := by
    have := congrArg Prod.snd hsel
    simp only at this
    rw [this]; exact hb
  have hbU : b ∈ U w.val := (Every.ofKeeps hinv.1).2.2.1 b hb'
    (by show block b.network = true; simp [block, hbn, hcn])
  obtain ⟨others, hoth, hmain⟩ := step_main_block hst (check_block w) (check_base w hw)
    (states_inv hY _).1 (fun _ _ => (states_inv hY _).1) (fun _ _ => (states_inv hY _).1)
  obtain ⟨p', hp', hmp⟩ := check_bgp w
  rw [hp] at hp'; cases hp'
  rw [hp] at hmain
  simp only [exposed, hmp, Bool.not_false, ↓reduceIte] at hmain
  obtain ⟨hbnr, _⟩ := check_U w hw b hbU (by simp [block, hbn, hcn])
  have hbf : b ∈ st.bgpBest.filter (fun x => !x.nonRouting) :=
    Array.mem_filter.mpr ⟨hb', by simp [hbnr]⟩
  obtain ⟨y, hy, hyn⟩ := mainRib_nonempty
    ⟨b, Array.mem_append_right others hbf, hbn.trans hcn, hbnr⟩
  rcases Array.mem_append.mp (mem_mainRib hy) with h | h
  · exact absurd (by simp [InBlock, block, hyn]) (hoth y h)
  · have hyb := (Array.mem_filter.mp h).1
    have hyU : y ∈ U w.val := (Every.ofKeeps hinv.1).2.2.1 y hyb
      (by show block y.network = true; simp [block, hyn])
    obtain ⟨_, hadm⟩ := check_U w hw y hyU (by simp [block, hyn])
    exact ⟨y, hyb, hyn, fun _ => hadm, Or.inl (by rw [hmain]; exact isActive_mainRib hy)⟩

/-- A route a router originates from its main RIB gives it a candidate for its network. -/
theorem cand_of_origin {net : Array Router} {r : Router} {p : BgpProcess} {X : Nat → RouterState}
    {old : RouterState} {oldMain : Rib} {input : Input} {cands : Array Route}
    (h : r.bgpCandidates net p X old oldMain input = .ok cands)
    {name : Option String} {mech : OriginMechanism} {pol : RoutingPolicy} {u z : Route}
    (hnm : (name, mech) ∈ bgpOrigination r.config p)
    (hpol : name.bind r.config.routingPolicies.find? = some pol) (hu : u ∈ old.main)
    (hz : Bgp.redistribute r.config p pol mech u = .ok (some z)) :
    ∃ c ∈ cands, c.network = z.network := by
  unfold Router.bgpCandidates at h
  obtain ⟨originated, horig, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨aggs, _, h⟩ := bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hzo : z ∈ originated := by
    have hx : (name, mech) ∈ (if r.config.exportBgpFromBgpRib then
        [(p.redistributionPolicy, OriginMechanism.redistribute),
          (p.independentNetworkPolicy, OriginMechanism.network)]
        else [(p.redistributionPolicy, OriginMechanism.redistribute)]) := hnm
    obtain ⟨zs, hzs⟩ := collect_each horig hx
    refine collect_mem horig hx hzs ?_
    simp only [hpol] at hzs
    exact collect_mem hzs (Array.mem_toList_iff.mpr hu) (zs := #[z])
      (by simp [hz, bind, Except.bind, pure, Except.pure]) (by simp)
  obtain ⟨y, hy, hyn⟩ := localBest_net p originated hzo
  obtain ⟨c, hc, hck⟩ := evictSameSource_source
    (Array.mem_append_left aggs (Array.mem_append_left _ hy))
  exact ⟨c, hc, (congrArg Prod.fst hck).trans hyn⟩

/-- `edge0_0`, once its main RIB has its connected routes, selects its own route for the
destination. -/
theorem root_e00 (Y : Fin network.size → RouterState) (x : Input) (hx : Open network e00 x)
    (hY : ∀ v, Inv v (Y v)) (hown : Q e00 .conn (Y e00)) :
    Q e00 .has (network.system.update e00 Y x) := by
  have hinv := inv_update e00 Y x hx hY
  obtain ⟨st, hst, hup⟩ := update_spec e00 Y x hx
  rw [hup] at hinv ⊢
  obtain ⟨rs, hmain0, hcov⟩ := hown
  obtain ⟨c0, hc0, hc0b, hc0n⟩ := check_base12
  obtain ⟨y0, hy0, hy0n⟩ := hcov c0 hc0 hc0n
  have hy0b : block y0.network = true := by rw [hy0n]; exact hc0b
  have hy0m : y0 ∈ (Y e00).main := by rw [hmain0]; exact hy0
  have hy0U : y0 ∈ U 12 := (Every.ofKeeps (hY e00).1).1 y0 hy0m hy0b
  have hor := check_U12_origin y0 hy0U hy0b (nonRouting_of_mainRib hy0)
  unfold originB at hor
  split at hor
  case h_2 => cases hor
  rename_i p hp
  obtain ⟨⟨name, mech⟩, hnm, hor⟩ := List.any_eq_true.mp hor
  simp only at hor
  split at hor
  case h_2 => cases hor
  rename_i pol hpol
  split at hor
  case h_2 => cases hor
  rename_i z hz
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hu : y0 ∈ (network.states Y network.routers[e00].index).main := by
    rw [states_index]; exact hy0m
  obtain ⟨c, hcm, hcn⟩ := cand_of_origin hc hnm hpol hu hz
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y network.routers[e00].index).main)
    (old := (network.states Y network.routers[e00].index).bgp) hcm
  have hb' : b ∈ st.bgpBest := by
    have := congrArg Prod.snd hsel
    simp only at this
    rw [this]; exact hb
  have hbc : b ∈ cands := mem_selectBgp (Or.inr hb)
  obtain ⟨hka, hann, hagg, hext, hlink⟩ := check_admin12
  have hadm := bgpCandidates_admin hc hka hann (hagg p hp) (m := 20)
    (by rw [hext]; intro e he; simp at he) hlink b hbc
  have hbnet : b.network = FatTree.dst := by
    rw [hbn, hcn, redistribute_network hz, hy0n]
    simpa [block] using hc0b
  have hbU : b ∈ U 12 := (Every.ofKeeps hinv.1).2.2.1 b hb'
    (by show block b.network = true; simp [block, hbnet])
  exact ⟨b, hb', hbnet, hadm, Or.inr (check_U12_self b hbU (by simp [block, hbnet]) hadm)⟩

/-- Over a link of `edges`, a router whose main RIB has its connected routes selects a route for
the destination once its neighbor has one that it sends on. -/
theorem edge_has {w : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[w].bgpLinks)
    (h1 : l.sender < network.size) (hok : edgeOkB w.val l = true)
    (Y : Fin network.size → RouterState) (x : Input) (hx : Open network w x)
    (hY : ∀ v, Inv v (Y v)) (hQ : Q ⟨l.sender, h1⟩ .has (Y ⟨l.sender, h1⟩))
    (hown : Q w .conn (Y w)) : Q w .has (network.system.update w Y x) := by
  have hinv := inv_update w Y x hx hY
  obtain ⟨st, hst, hup⟩ := update_spec w Y x hx
  rw [hup] at hinv ⊢
  have hk! : network.routers[l.sender]! = network.routers[l.sender]'h1 := getElem!_pos network.routers l.sender h1
  have hw! : network.routers[w.val]! = network.routers[w] := getElem!_pos network.routers w.val w.isLt
  unfold edgeOkB at hok
  simp only [hk!, hw!, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true', Array.all_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨⟨_, hne⟩, hw⟩, _⟩, hap⟩, hrib⟩, hall⟩ := hok
  obtain ⟨p, hp, _⟩ := check_bgp w
  apply has_of_cand hw hY hst hinv hp
  intro cands hc
  obtain ⟨y, hyb, hyn, hyadm, hykeep⟩ := hQ
  have hb : block y.network = true := by simp [block, hyn]
  have hyU : y ∈ U l.sender := (Every.ofKeeps (hY ⟨l.sender, h1⟩).1).2.2.1 y hyb hb
  have hy := hall y hyU
  have hnot : (!y.nonRouting && decide (y.admin < 20)) = false := by
    cases hnr : y.nonRouting
    · have := hyadm hnr; simp; omega
    · simp
  rw [hb, hnot] at hy
  simp only [Bool.not_true, Bool.false_or] at hy
  split at hy
  case h_2 => cases hy
  rename_i e' he'
  split at hy
  case h_2 => cases hy
  rename_i z hz
  have hkk : network.routers[l.sender]? = some (network.routers[l.sender]'h1) :=
    Array.getElem?_eq_getElem h1
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hkk
  have hs : network.states Y l.sender = Y ⟨l.sender, h1⟩ := states_eq Y ⟨l.sender, h1⟩
  have hxs' := hxs
  rw [hs] at hxs'
  obtain ⟨pk, hpk, _⟩ := check_bgp ⟨l.sender, h1⟩
  have he'm : e' ∈ xs := exports_mem' hxs' hpk hap hrib hyb hykeep he'
  have hres : resolvedIn (Rib.ofRoutes (network.states Y network.routers[w].index).main) z = true := by
    rw [states_index]
    obtain ⟨rs, hm, hcov⟩ := hown
    unfold resolvedIn
    split
    · rename_i nh hnh
      simp only [resolvesB, hnh] at hy
      obtain ⟨c, hc, hcc⟩ := Array.any_eq_true'.mp hy
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcc
      obtain ⟨y', hy', hy'n⟩ := hcov c hc hcc.1
      have hf : y'.nonForwarding = false := (AllFwd.tables (hY w).2).1 y' (by rw [hm]; exact hy')
      have := resolvable_mainRib hy' hf (ip := nh) c.network.len.isLt (by rw [hy'n]; exact hcc.2)
      rw [hm]; simp [this]
    · rfl
  obtain ⟨c, hcm, hck⟩ := (bgpCandidates_mem hc).2 l hl _ hkk xs hxs e' he'm z hz hres
  refine ⟨c, hcm, ?_⟩
  have := congrArg Prod.fst hck
  simp only [sourceKey] at this
  rw [this, (importRoute_network hz).1, (exportRoute_network he').1, hyn]

end FatTree.Open.K4.Sol
