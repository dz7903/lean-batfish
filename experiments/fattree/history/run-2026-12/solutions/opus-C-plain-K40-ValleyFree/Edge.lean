import experiments.fattree.runs.trial.Export
import experiments.fattree.runs.trial.Dominance

/-!
# The CB-edges: a router selects a shortest route once its parent does
-/

namespace FatTree.PlainVF

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

theorem parentLink_mem {N : Network} {v : Fin N.size} {l : BgpLink}
    (h : parentLink N v = some l) : l ∈ N.routers[v].bgpLinks := by
  unfold parentLink at h
  rw [getElem!_fin] at h
  exact Array.mem_of_find?_eq_some h

theorem mem_links_del {N : Network} {v : Fin N.size} (hk : kindAt N v ≠ .e0) {l : BgpLink}
    (hpl : parentLink N v = some l) (m : Bool) (hm : m = true → kindAt N l.sender = .e0) :
    ({ sender := l.sender, receiver := v, session := l.session, main := m,
       label := ⟨kindAt N l.sender, kindAt N v, true, m⟩ } : LinkSpec Label) ∈ (table N).links := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, List.mem_range.mpr v.isLt, ?_⟩)
  have hk' : (kindAt N v == Kind.e0) = false := by simpa using hk
  simp only [hk', Bool.false_eq_true, ↓reduceIte, hpl]
  cases m with
  | false => exact List.mem_cons_self
  | true =>
    have := hm rfl
    simp [this]

/-- What a parent's shortest route gives over the link: a shortest route of the child. -/
def Delivered (N : Network) (v : Nat) (ip : Ip) (o : Option Route) : Prop :=
  ∃ z, o = some z ∧ Sv N v z ∧ fromIp z ip ∧ z.nextHop = .ip ip ∧ z.network = FatTree.dst

theorem transfer_del {N : Network} (hvc : ∀ l ∈ (table N).links, (table N).Vc l)
    {v : Fin N.size} (hk : kindAt N v ≠ .e0) {l : BgpLink} (hpl : parentLink N v = some l)
    {x : Route} (hx : x.network = FatTree.dst) (hb : x.bgp.isSome = true) (hS : Sv N l.sender x) :
    Triple (transfer (N.routers[l.sender]!).config N.routers[v].config l.session x) True
      (Delivered N v l.session.remoteIp) (fun _ => False) := by
  have h := hvc _ (mem_links_del hk hpl false (by simp)) x (fun p hp => by
    simp only [table, Option.some.injEq] at hp; rw [← hp, hx]) ⟨by simp [hb], by simpa [Sv] using hS⟩
  simp only [table, xfer, getElem!_fin] at h
  exact triple_conseq h (fun o ho => by simpa [Post, Sv, Delivered] using ho)
    (fun _ h => by simp [Err] at h)

theorem transferMain_del {N : Network} (hvc : ∀ l ∈ (table N).links, (table N).Vc l)
    {v : Fin N.size} (hk : kindAt N v ≠ .e0) {l : BgpLink} (hpl : parentLink N v = some l)
    (hk0 : kindAt N l.sender = .e0) {x : Route} (hx : x.network = FatTree.dst)
    (hS : Sv N l.sender x) :
    Triple (transferMain (N.routers[l.sender]!).config N.routers[v].config l.session x) True
      (Delivered N v l.session.remoteIp) (fun _ => False) := by
  have h := hvc _ (mem_links_del hk hpl true (fun _ => hk0)) x (fun p hp => by
    simp only [table, Option.some.injEq] at hp; rw [← hp, hx]) ⟨by simp, by simpa [Sv] using hS⟩
  simp only [table, xfer, getElem!_fin] at h
  exact triple_conseq h (fun o ho => by simpa [Post, Sv, Delivered] using ho)
    (fun _ h => by simp [Err] at h)

theorem triple_both {α : Type} {x : EvalM α} {Q₁ Q₂ : α → Prop} {E₁ E₂ : String → Prop}
    (h₁ : Triple x True Q₁ E₁) (h₂ : Triple x True Q₂ E₂) :
    Triple x True (fun a => Q₁ a ∧ Q₂ a) E₁ := by
  cases x with
  | ok a => exact Triple.iff.mpr fun _ => ⟨Triple.iff.mp h₁ trivial, Triple.iff.mp h₂ trivial⟩
  | error m => exact Triple.iff.mpr fun _ => Triple.iff.mp h₁ trivial

/-- What the child accepts as candidates: routes of its interface, and shortest ones from its
parent. -/
def Cand (N : Network) (v : Nat) (ip : Ip) (z : Route) : Prop :=
  Pv N v z ∧ (fromIp z ip → Sv N v z)

theorem combine {α : Type} {N : Network} {v : Nat} {ip : Ip} :
    ∀ o : Option Route, ((∀ z, o = some z → Pv N v z ∧ fromIp z ip) ∧ Delivered N v ip o) →
      ∀ z, o = some z → Cand N v ip z := by
  rintro o ⟨h1, z', rfl, hS, -⟩ z hz
  cases hz
  exact ⟨(h1 _ rfl).1, fun _ => hS⟩

section
variable {N : Network} (hN : netCheck N = true) (hvc : ∀ l ∈ (table N).links, (table N).Vc l)
  (horig : OriginOk N)

include hvc in
/-- What the parent sends of its shortest routes is a candidate of the child. -/
theorem sendFits_parent {v : Fin N.size} (hk : kindAt N v ≠ .e0) {l : BgpLink}
    (hpl : parentLink N v = some l) {k : Router}
    (hk' : N.routers[l.sender]? = some k) {x : Route} (hx : Pv N l.sender x ∧ Sv N l.sender x)
    (hin : InBlock block x) :
    SendFitsP block (Cand N v l.session.remoteIp) k l.session.reverse N.routers[v].config
      l.session x := by
  have hl := parentLink_mem hpl
  have hcfg : k.config = (N.routers[l.sender]!).config := by
    simp [getElem!_def, hk']
  have hnet := inBlock_iff.mp hin
  refine sendFitsP_of_main hcfg ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      exact triple_conseq (triple_both (transfer_inv hvc hl hnet (by simp [hb]) hx.1)
        (transfer_del hvc hk hpl hnet (by simp [hb]) hx.2)) (combine (α := Unit)) (fun _ _ => trivial)
  · intro hnb
    by_cases hk0 : kindAt N l.sender = .e0
    · exact ⟨intf_generated hx.1, triple_conseq (triple_both (transferMain_inv hvc hl hk0 hnet hx.1)
        (transferMain_del hvc hk hpl hk0 hnet hx.2)) (combine (α := Unit)) (fun _ _ => trivial)⟩
    · rw [intf_bgp hk0 hx.1] at hnb; cases hnb

include hvc in
/-- What another neighbor sends is a candidate of the child: it does not come from the
parent's address. -/
theorem sendFits_other {v : Fin N.size} {l l' : BgpLink} (hl' : l' ∈ N.routers[v].bgpLinks)
    (hne : l'.session.remoteIp ≠ l.session.remoteIp) {k : Router}
    (hk' : N.routers[l'.sender]? = some k) {x : Route} (hx : Pv N l'.sender x)
    (hin : InBlock block x) :
    SendFitsP block (Cand N v l.session.remoteIp) k l'.session.reverse N.routers[v].config
      l'.session x := by
  have hcfg : k.config = (N.routers[l'.sender]!).config := by
    simp [getElem!_def, hk']
  have hnet := inBlock_iff.mp hin
  have hQ : ∀ o : Option Route, (∀ z, o = some z → Pv N v z ∧ fromIp z l'.session.remoteIp) →
      ∀ z, o = some z → Cand N v l.session.remoteIp z := by
    intro o h z hz
    obtain ⟨hP, a, ha, hrf⟩ := h z hz
    refine ⟨hP, fun ⟨b, hb, hrf'⟩ => ?_⟩
    rw [ha] at hb; cases hb
    rw [hrf] at hrf'
    injection hrf' with h; exact absurd h hne
  refine sendFitsP_of_main hcfg ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      exact triple_conseq (transfer_inv hvc hl' hnet (by simp [hb]) hx) hQ (fun _ _ => trivial)
  · intro hnb
    by_cases hk0 : kindAt N l'.sender = .e0
    · exact ⟨intf_generated hx, triple_conseq (transferMain_inv hvc hl' hk0 hnet hx) hQ
        (fun _ _ => trivial)⟩
    · rw [intf_bgp hk0 hx] at hnb; cases hnb

end

theorem sv_base {N : Network} {v : Nat} (hk : kindAt N v ≠ .e0) {r : Route} (h : Sv N v r) :
    Base r := by
  unfold Sv at h
  generalize kindAt N v = k at h hk
  cases k <;> simp only [Short] at h
  · exact absurd rfl hk
  all_goals exact h.1

theorem intf_base {N : Network} {v : Nat} (hk : kindAt N v ≠ .e0) {r : Route} (h : Pv N v r) :
    Base r := by
  unfold Pv at h
  generalize kindAt N v = k at h hk
  cases k <;> simp only [Intf] at h
  · exact absurd rfl hk
  all_goals exact h.1

theorem nodup_map_inj {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: xs, hn, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (hab ▸ List.mem_map_of_mem hb') hn.1
    · exact absurd (hab.symm ▸ List.mem_map_of_mem ha') hn.1
    · exact nodup_map_inj hn.2 ha' hb' hab
theorem base_local {r : Route} (h : Base r) : (r.bgp.getD {}).isTrackableLocal = false := by
  obtain ⟨_, _, _, a, ha, _, _, hm, _⟩ := h
  simp [ha, BgpAttrs.isTrackableLocal, hm]

section
variable {N : Network} (hN : netCheck N = true) (hvc : ∀ l ∈ (table N).links, (table N).Vc l)
  (horig : OriginOk N)

include hN hvc horig in
/-- **CB-edge**: once the parent selects a shortest route that it sends on, and the child has its
connected routes, the child's update selects a shortest route, only shortest ones, and sends
it on. -/
theorem edge_update {v : Fin N.size} (hk : kindAt N v ≠ .e0) {l : BgpLink}
    (hpl : parentLink N v = some l) (hls : l.sender < N.size) (Y : Fin N.size → RouterState)
    (hInv : ∀ w : Fin N.size, KeepsBlockP block (Pv N w) (Y w))
    (hQu : RouteQ N ⟨l.sender, hls⟩ (Y ⟨l.sender, hls⟩)) (hconn : ConnQ N v (Y v)) :
    RouteQ N v (N.system.update v Y #[]) := by
  have hl := parentLink_mem hpl
  have hku : N.routers[l.sender]? = some N.routers[(⟨l.sender, hls⟩ : Fin N.size)] := by
    simp [hls]
  obtain ⟨st, hst, heq⟩ := update_step hN v Y
  rw [heq]
  have F := routerFacts hN v
  have Fu := routerFacts hN ⟨l.sender, hls⟩
  obtain ⟨p, hp, _, hmulti⟩ := F.bgp
  obtain ⟨pu, hpu, _, _⟩ := Fu.bgp
  have hXv : N.states Y N.routers[v].index = Y v := by rw [F.index, states_fin]
  have hXu : N.states Y l.sender = Y ⟨l.sender, hls⟩ := states_fin Y ⟨l.sender, hls⟩
  have hXw : ∀ l' ∈ N.routers[v].bgpLinks, ∃ hw : l'.sender < N.size,
      N.states Y l'.sender = Y ⟨l'.sender, hw⟩ := fun l' hl' =>
    ⟨(F.links l' hl').1, states_fin Y ⟨l'.sender, (F.links l' hl').1⟩⟩
  obtain ⟨_, _, _, _, _, _, hbgpStep, _, _, _, _, _⟩ := step_parts hst
  rw [hXv] at hbgpStep
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp
      cands).2 := congrArg Prod.snd hsel
  -- Every candidate is a candidate of the interface, and a shortest one if it comes from the
  -- parent.
  have hfit : Every (FitsP block (Cand N v l.session.remoteIp)) cands := by
    refine bgpCandidates_fits (Pold := Pv N v)
      (Pk := fun w => if w = l.sender then (fun x => Pv N w x ∧ Sv N w x) else Pv N w)
      (M := fun _ _ => False) hc F.announcements (by rw [hp] at *; simp_all) ?_ ?_ ?_ ?_ ?_ ?_
      (by intro a ha; simp at ha) ?_ ?_
    · intro name mech _ pol _ x hx hin y hy
      rw [redistribute_bgp (intf_bgp hk hx)] at hy; cases hy
    · intro ip s hs; rw [F.external] at hs; simp at hs
    · intro l' hl' k _; exact (F.links l' hl').2.1
    · intro l' hl' k _; exact (F.links l' hl').2.2.1
    · intro l' hl' k hk' x hx hin
      by_cases hs : l'.sender = l.sender
      · have hll : l' = l := by
          have hn := F.senders
          exact nodup_map_inj hn (Array.mem_toList_iff.mpr hl')
            (Array.mem_toList_iff.mpr hl) hs
        subst hll
        simp only [hs, ↓reduceIte] at hx
        exact sendFits_parent hvc hk hpl hk' hx hin
      · simp only [hs, ↓reduceIte] at hx
        exact sendFits_other hvc hl' ((F.links l hl).2.2.2.2 l' hl' hs) hk' hx hin
    · exact (Every.ofKeepsP (hXv ▸ (hInv v))).1
    · intro l' hl'
      obtain ⟨hw, hX⟩ := hXw l' hl'
      rw [hX]
      intro y hy hin
      by_cases hs : l'.sender = l.sender
      · simp only [hs, ↓reduceIte]
        have hu : (⟨l'.sender, hw⟩ : Fin N.size) = ⟨l.sender, hls⟩ := Fin.ext hs
        rw [hu] at hy
        exact ⟨(Every.ofKeepsP (hInv _)).1 y hy hin, hQu.2.2 y hy (inBlock_iff.mp hin)⟩
      · simp only [hs, ↓reduceIte]
        exact (Every.ofKeepsP (hInv _)).1 y hy hin
    · intro l' hl'
      obtain ⟨hw, hX⟩ := hXw l' hl'
      rw [hX]
      intro y hy hin
      by_cases hs : l'.sender = l.sender
      · simp only [hs, ↓reduceIte]
        have hu : (⟨l'.sender, hw⟩ : Fin N.size) = ⟨l.sender, hls⟩ := Fin.ext hs
        rw [hu] at hy
        exact ⟨(Every.ofKeepsP (hInv _)).2.2.1 y hy hin, hQu.2.1 y hy (inBlock_iff.mp hin)⟩
      · simp only [hs, ↓reduceIte]
        exact (Every.ofKeepsP (hInv _)).2.2.1 y hy hin
  -- The parent's shortest route arrives.
  obtain ⟨⟨r0, hr0, hr0net, hb0, hr0s⟩, hr0S, _⟩ := hQu
  have hS0 := hr0S r0 hr0 hr0net
  obtain ⟨e, he, z, hz, hzS, hzf, hznh, hznet⟩ := through_of_triple
    (transfer_del hvc hk hpl hr0net hb0 hS0)
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hku
  have hex : e ∈ xs := by
    rw [hXu] at hxs
    have := exports_sendable hxs hpu (F.links l hl).2.1 Fu.exportBgp hr0 hr0s
      (e := e) (by rw [getElem!_fin (⟨l.sender, hls⟩ : Fin N.size)] at he; exact he)
    exact this
  have hres : resolvedIn (Rib.ofRoutes (N.states Y N.routers[v].index).main) z = true := by
    rw [hXv]
    unfold resolvedIn
    rw [hznh]
    simp [resolvable_of_conn hconn hl]
  obtain ⟨y, hy, hyz⟩ := (bgpCandidates_mem hc).2 l hl _ hku xs hxs e hex z hz (by
    rw [hXv] at hres; exact hres)
  have hynet : y.network = FatTree.dst := by
    have := congrArg Prod.fst hyz
    simp only [sourceKey] at this
    rw [this, hznet]
  have hySv : Sv N v y := by
    refine (hfit y hy (inBlock_iff.mpr hynet)).2 ?_
    obtain ⟨a, ha, hrf⟩ := hzf
    have := congrArg (fun k => k.2.1) hyz
    simp only [sourceKey, ha, Option.map_some] at this
    cases hyb : y.bgp with
    | none => rw [hyb] at this; cases this
    | some b =>
      rw [hyb] at this
      simp only [Option.map_some, Option.some.injEq] at this
      exact ⟨b, hyb, this.trans hrf⟩
  -- Selection: only shortest routes.
  have hsel' : ∀ x ∈ st.bgpBest, x.network = FatTree.dst → Sv N v x := by
    intro x hx hxn
    rw [hbest] at hx
    have hxc : x ∈ cands := mem_selectBgp (Or.inr hx)
    have hxP : Pv N v x := (hfit x hxc (inBlock_iff.mpr hxn)).1
    have hlen := selectBgp_dominant_of (C := Pv N v) (S := LenShort (dist (kindAt N v)))
      (fun c hc hcn => (hfit c hc (inBlock_iff.mpr hcn)).1)
      (fun c hc => base_local (intf_base hk hc))
      ⟨y, hy, hynet, short_len hk hySv⟩ (dominates _ hk) x hx hxn
    exact short_of hk hxP hlen
  -- The main RIB: its routes for the destination are the selected ones.
  obtain ⟨others, hothers, hmain⟩ := step_main_blockP hst (blockRouter hN hvc horig v) (F.base hk)
    (by rw [hXv, F.index]; exact hInv v) (by rw [F.ospfLinks]; simp) (by rw [F.isisLinks]; simp)
  have hexp : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
    simp [exposed, hmulti]
  rw [hp] at hmain
  simp only [hexp] at hmain
  have hmainDst : ∀ m ∈ st.main, m.network = FatTree.dst → m ∈ st.bgpBest := by
    intro m hm hmn
    rw [hmain] at hm
    rcases Array.mem_append.mp (mem_of_mainRib hm) with h | h
    · exact absurd (inBlock_iff.mpr hmn) (hothers m h)
    · exact (Array.mem_filter.mp h).1
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  rw [← hbest] at hb
  rw [hynet] at hbn
  have hbS := hsel' b hb hbn
  obtain ⟨m, hm, hmn⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    (p := FatTree.dst) ⟨b, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb, by
      simp [(sv_base hk hbS).2.1]⟩), hbn, (sv_base hk hbS).2.1⟩
  have hmb := hmainDst m (hmain ▸ hm) hmn
  have hmS := hsel' m hmb hmn
  refine ⟨⟨m, hmb, hmn, ?_, Or.inl ?_⟩, hsel', fun r hr hrn => hsel' r (hmainDst r hr hrn) hrn⟩
  · obtain ⟨_, _, _, a, ha, _⟩ := sv_base hk hmS
    simp [ha]
  · rw [hmain]; exact isActive_mainRib hm

end

end FatTree.PlainVF
