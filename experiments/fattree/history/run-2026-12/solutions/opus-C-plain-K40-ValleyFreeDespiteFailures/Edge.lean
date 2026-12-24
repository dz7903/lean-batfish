import experiments.fattree.runs.trial.Sel

/-!
# The CB-edges: a shortest route crosses a link away from `edge0_0`

Over a link from `u` at distance `d` to `v` at distance `d + 1`: once `u` selects only routes
`d` long and `v`'s main RIB resolves its neighbors, `v`'s update selects only routes `d + 1`
long. The route `u` sends arrives (`del_ok`), every candidate is of `v`'s interface (`inv_ok`),
the ones from `u` are `d + 1` long, and a shortest candidate beats the others (`dom_ok`).
-/

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

attribute [local irreducible] network snapshot

/-- What a converged neighbor `u` holds of the destination. -/
def PkU (u : Nat) : Route → Prop :=
  if kind u = 0 then fun x => DelPre 0 x ∨ DelPre 10 x else DelPre (kind u)

/-- What router `v` hears from each neighbor, with `u` converged. -/
def Pk (u : Nat) (k : Nat) : Route → Prop := if k = u then PkU u else P k

theorem shapeOk_eq {k : Nat} (h : k ≠ 0) (h' : k ≤ 5) :
    ShapeOk k = fun r => ∀ a, r.bgp = some a → Regex.find (shape k) a.asPath.render = true := by
  match k, h, h' with
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl

theorem recvOk_eq {k : Nat} (h : k ≠ 0) {ip : Ip} {z : Route} :
    RecvOk k ip z ↔ Iface k z ∧ (z.bgp.getD {}).receivedFrom = .ip ip := by
  match k, h with
  | k + 1, _ => exact Iff.rfl

theorem pku_of (u : Fin network.size) {x : Route} (hP : P u.val x) (hS : Short (dist (kind u.val)) x) :
    PkU u.val x := by
  unfold PkU
  by_cases hk : kind u.val = 0
  · rw [if_pos hk]
    unfold P at hP; rw [hk] at hP
    cases hb : x.bgp with
    | some a =>
      exact Or.inl ⟨⟨hP.1, a, hb, hP.2 a hb⟩, by rw [hk] at hS; exact hS, trivial⟩
    | none =>
      exact Or.inr ⟨⟨hP.1, hb⟩, (fun a ha => by rw [hb] at ha; cases ha),
        (fun a ha => by rw [hb] at ha; cases ha)⟩
  · rw [if_neg hk]
    have hle := kind_le u.val
    refine ⟨by rw [preOf_eq hk hle]; exact hP, hS, ?_⟩
    rw [shapeOk_eq hk hle]
    intro a ha
    unfold P at hP
    rw [iface_eq hk hle] at hP
    obtain ⟨-, -, a', ha', -, -, -, -, -, -, hsh⟩ := hP
    rw [ha] at ha'; cases ha'
    exact hsh (hS a ha)

/-- The links of router `v` away from `edge0_0` are in the table of delivery. -/
theorem mem_downLinks (v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hd : dist (kind v.val) = dist (kind l.sender) + 1)
    (m : Bool) (hm : m = true → kind l.sender = 0) :
    ({ sender := l.sender, receiver := v.val, session := l.session, main := m,
       label := (if m then 10 else kind l.sender, kind v.val) } : LinkSpec (Nat × Nat)) ∈ downLinks := by
  unfold downLinks
  refine List.mem_flatMap.mpr ⟨network.routers[v], Array.mem_toList_iff.mpr (Array.getElem_mem _), ?_⟩
  refine List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, ?_⟩
  rw [f_index, if_pos hd]
  cases m with
  | false => split <;> simp
  | true =>
    have := hm rfl
    simp [this]

theorem short_of_delPost {k : Nat} {ip : Ip} {o : Option Route} (h : DelPost k ip o) :
    ∀ z, o = some z → Short (dist k) z := by
  obtain ⟨z, rfl, -, -, a, ha, -, hlen⟩ := h
  intro z' hz' a' ha'
  cases hz'
  rw [ha] at ha'; cases ha'
  exact hlen

/-- What a converged neighbor sends over a link away from `edge0_0` is a shortest route. -/
theorem send_short (u v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hu : l.sender = u.val) (hd : dist (kind v.val) = dist (kind u.val) + 1)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route} (hx : PkU u.val x)
    (hin : InBlock blk x) :
    SendFitsP blk (Short (dist (kind v.val))) k l.session.reverse network.routers[v].config
      l.session x := by
  obtain ⟨hlt, rfl⟩ := router_of_some hk
  have hcu := cfg_eq ⟨l.sender, hlt⟩
  have hcv := cfg_eq v
  rw [hcv]
  have hnet := net_of_inBlock hin
  have hd' : dist (kind v.val) = dist (kind l.sender) + 1 := by rw [hu]; exact hd
  have hvc := del_ok _ (mem_downLinks v hl hd' false (by simp))
  simp only [LinkTable.Vc, delTable, xfer, Bool.false_eq_true, ↓reduceIte] at hvc
  have hvc' := fun r h => hvc r (fun p hp => by cases hp; exact h)
  unfold PkU at hx
  rw [← hu] at hx
  by_cases hk0 : kind l.sender = 0
  · rw [if_pos hk0] at hx
    rcases hx with hx | hx
    · obtain ⟨⟨hg, a, ha, -⟩, -⟩ := id hx
      have hbgp : x.isBgpRoute = true := by simp [Route.isBgpRoute, ha, hg]
      have ht := hvc' x hnet (by rw [hk0]; exact hx)
      exact sendFitsP_of_bgp hcu hbgp (triple_weaken ht fun z hz => short_of_delPost ⟨z, rfl, hz⟩ z rfl)
    · obtain ⟨⟨hg, hb⟩, -⟩ := id hx
      have hvm := del_ok _ (mem_downLinks v hl hd' true (fun _ => hk0))
      simp only [LinkTable.Vc, delTable, xfer, ↓reduceIte] at hvm
      have hm := hvm x (fun p hp => by cases hp; exact hnet) hx
      exact sendFitsP_of_main hcu (triple_bgp_none hb)
        (fun _ => ⟨hg, triple_weaken hm fun z hz => short_of_delPost ⟨z, rfl, hz⟩ z rfl⟩)
  · rw [if_neg hk0] at hx
    have hle := kind_le l.sender
    have hx' : IfX (dist (kind l.sender)) (shape (kind l.sender)) x := by
      have := hx.1; rw [preOf_eq hk0 hle, iface_eq hk0 hle] at this; exact this
    have ht := hvc' x hnet hx
    exact sendFitsP_of_bgp hcu (ifX_bgp hx')
      (triple_weaken ht fun z hz => short_of_delPost ⟨z, rfl, hz⟩ z rfl)

end FatTree.Plain.K40.Sol

namespace FatTree.Plain.K40.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

attribute [local irreducible] network snapshot

theorem cand_of {d : Nat} {sh : Regex} {c : Route} (h : IfX d sh c) : Cand d c := by
  obtain ⟨-, hp, a, ha, hw, hl, hm, -, hd, -⟩ := h
  exact ⟨hp, a, ha, hw, hl, hm, hd⟩

theorem shortE_of {d : Nat} {sh : Regex} {c : Route} (h : IfX d sh c) (hs : Short d c) :
    ShortE d c := by
  obtain ⟨-, -, a, ha, -⟩ := h
  exact ⟨a, ha, hs a ha⟩

theorem short_of_shortE {d : Nat} {c : Route} (h : ShortE d c) : Short d c := by
  obtain ⟨a, ha, hl⟩ := h
  intro a' ha'; rw [ha] at ha'; cases ha'; exact hl

set_option maxRecDepth 100000 in
/-- **CB-edge**: over a link from `u` at distance `d` to `v` at distance `d + 1`. -/
theorem sel_edge (u v : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[v].bgpLinks)
    (hu : l.sender = u.val) (hd : dist (kind v.val) = dist (kind u.val) + 1)
    (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w)) (hSu : Sel u (Y u))
    (hCv : Conn v (Y v)) {st : RouterState}
    (hst : network.routers[v].step network.routers (network.states Y) #[] = .ok st) :
    Sel v st := by
  have hkv : kind v.val ≠ 0 := by
    intro h; rw [h] at hd; simp [dist] at hd
  have hle := kind_le v.val
  have hidx := f_index v
  obtain ⟨p, hp, hmp, hagg⟩ := f_bgp v
  obtain ⟨ospfRes, isisRes, stat, gens, -, -, hbs, -, -, -, -, -⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbs
  rw [hidx, states_fin] at hcands hsel
  have hbest : st.bgpBest =
      (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main) (Y v).bgp cands).2 := by
    rw [← hsel]
  have hIfX : ∀ c, P v.val c → IfX (dist (kind v.val)) (shape (kind v.val)) c := by
    intro c hc; unfold P at hc; rw [iface_eq hkv hle] at hc; exact hc
  -- (1) Every candidate is of `v`'s interface.
  have hC : Every (FitsP blk (P v.val)) cands := by
    have := bgpCandidates_blockP (M := M) hp hcands (blockRouter v).bgp (by rw [hidx]; exact hY v)
      (by simp) (fun l _ => keeps_states Y hY _)
    rw [hidx] at this
    exact this
  -- (2) The candidates heard from `u`'s address are shortest.
  have hS : Every (FitsP blk (fun c => (c.bgp.getD {}).receivedFrom = .ip l.session.remoteIp →
      Short (dist (kind v.val)) c)) cands := by
    refine bgpCandidates_fits (Pold := P v.val) (Pk := Pk u.val) (M := fun _ _ => False)
      hcands (f_ann v) hagg ?_ ?_ ?_ ?_ ?_ (Every.ofKeepsP (hY v)).1 (by simp) ?_ ?_
    · intro name mech _ pol _ x hx _
      rw [redistribute_bgpRoute (ifX_bgp (hIfX x hx))]
      intro y hy; cases hy
    · intro ip s hs
      rw [f_ext v] at hs; simp at hs
    · intro l' hl' k _; exact (f_links v l' hl').2.2.1
    · intro l' hl' k _; exact (f_links v l' hl').2.2.2.2.1
    · intro l' hl' k hk x hx hin
      by_cases hl'u : l'.sender = u.val
      · unfold Pk at hx; rw [if_pos hl'u] at hx
        exact (send_short u v hl' hl'u hd hk hx hin).mono fun z hz _ => hz
      · unfold Pk at hx; rw [if_neg hl'u] at hx
        refine (send_ok v hl' hk hx hin).mono fun z hz hrf => ?_
        rw [recvOk_eq hkv] at hz
        rw [hz.2] at hrf
        injection hrf with hip
        exact absurd (((f_links v l hl).2.2.2.2.2.2 l' hl' hip).trans hu) hl'u
    · intro l' hl' y hy hin
      unfold Pk
      by_cases hl'u : l'.sender = u.val
      · rw [if_pos hl'u]
        have hy' : y ∈ (Y u).main := by
          have := states_fin Y u; rw [← hl'u] at this; rw [this] at hy; exact hy
        exact pku_of u ((Every.ofKeepsP (hY u)).1 y hy' hin)
          (hSu.2 y (Array.mem_append_left _ hy') (net_of_inBlock hin))
      · rw [if_neg hl'u]
        exact (Every.ofKeepsP (keeps_states Y hY _)).1 y hy hin
    · intro l' hl' y hy hin
      unfold Pk
      by_cases hl'u : l'.sender = u.val
      · rw [if_pos hl'u]
        have hy' : y ∈ (Y u).bgpBest := by
          have := states_fin Y u; rw [← hl'u] at this; rw [this] at hy; exact hy
        exact pku_of u ((Every.ofKeepsP (hY u)).2.2.1 y hy' hin)
          (hSu.2 y (Array.mem_append_right _ hy') (net_of_inBlock hin))
      · rw [if_neg hl'u]
        exact (Every.ofKeepsP (keeps_states Y hY _)).2.2.1 y hy hin
  -- (3) `u` sends its route, which arrives as a candidate heard from `u`.
  obtain ⟨⟨b, hb, hbn, hbs⟩, hshort⟩ := hSu
  have hbin : InBlock blk b := by simp [InBlock, blk, hbn]
  have hbP := pku_of u ((Every.ofKeepsP (hY u)).2.2.1 b hb hbin)
    (hshort b (Array.mem_append_right _ hb) hbn)
  have hbD : DelPre (kind u.val) b := by
    unfold PkU at hbP
    by_cases hk0 : kind u.val = 0
    · rw [if_pos hk0] at hbP
      rcases hbP with h | h
      · rw [hk0]; exact h
      · exfalso; rw [h.1.2] at hbs; cases hbs
    · rw [if_neg hk0] at hbP; exact hbP
  have hlt : l.sender < network.size := (f_links v l hl).1
  have hk : network.routers[l.sender]? = some network.routers[(⟨l.sender, hlt⟩ : Fin network.size)] := by
    simp [hlt]
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hd' : dist (kind v.val) = dist (kind l.sender) + 1 := by rw [hu]; exact hd
  have hvc := del_ok _ (mem_downLinks v hl hd' false (by simp))
  simp only [LinkTable.Vc, delTable, xfer, Bool.false_eq_true, ↓reduceIte] at hvc
  have ht := hvc b (fun p hp => by cases hp; exact hbn) (by rw [hu]; exact hbD)
  obtain ⟨e, he, z, hz, hznh, hzn, az, haz, hazr, hazl⟩ := through_of_triple ht
  have hcu := cfg_eq ⟨l.sender, hlt⟩
  have hcv := cfg_eq v
  obtain ⟨pu, hpu, -⟩ := f_bgp ⟨l.sender, hlt⟩
  have hbX : b ∈ (network.states Y l.sender).bgpBest := by
    have := states_fin Y u; rw [← hu] at this; rw [this]; exact hb
  have hexp : e ∈ xs := exports_mem' hxs hpu (f_links v l hl).2.2.1 (f_links v l hl).2.2.2.1 hbX
    (by rw [hcu]; exact he)
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn; rw [hznh]; simp [hCv.1 l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hexp z (by rw [hcv]; exact hz) hres
  have hyn : y.network = dst := by
    have := congrArg Prod.fst hyk; simp only [sourceKey] at this; rw [this, hzn]
  have hyin : InBlock blk y := by simp [InBlock, blk, hyn]
  have hyr : (y.bgp.getD {}).receivedFrom = .ip l.session.remoteIp := by
    have := congrArg (fun k => k.2.1) hyk
    simp only [sourceKey, haz, Option.map_some] at this
    cases hyb : y.bgp with
    | none => rw [hyb] at this; cases this
    | some ay => rw [hyb] at this; simp only [Option.map_some, Option.some.injEq] at this; simp [this, hazr]
  have hyS := hS y hy hyin hyr
  have hyE : ShortE (dist (kind v.val)) y := shortE_of (hIfX y (hC y hy hyin)) hyS
  -- (4) A shortest candidate beats the others.
  have hdom := selectBgp_dominant_of (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main)
    (old := (Y v).bgp) (p := dst) (C := Cand (dist (kind v.val))) (S := ShortE (dist (kind v.val)))
    (fun c hc hcn => cand_of (hIfX c (hC c hc (by simp [InBlock, blk, hcn]))))
    (fun c hc => by obtain ⟨-, a, ha, -, -, hm, -⟩ := hc; simp [ha, BgpAttrs.isTrackableLocal, hm])
    ⟨y, hy, hyn, hyE⟩ (dom_ok _)
  -- (5) The conclusion.
  obtain ⟨b', hb', hb'n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p) (main := Rib.ofRoutes (Y v).main)
    (old := (Y v).bgp) hy
  rw [hyn] at hb'n
  obtain ⟨ab, hab, -⟩ := hdom b' hb' hb'n
  refine ⟨⟨b', hbest ▸ hb', hb'n, by simp [hab]⟩, fun r hr hrn => ?_⟩
  rcases Array.mem_append.mp hr with hr | hr
  · have hbase : network.routers[v].base.all (outsideB blk ·.network) = true := by
      rw [Array.all_eq_true']; intro y hy
      rcases f_base v y hy with h | ⟨h1, -⟩
      · exact h
      · exact absurd ((f_kind v).mpr h1) hkv
    obtain ⟨others, hoth, hmain⟩ := step_main_blockP hst (blockRouter v) hbase
      (keeps_states Y hY _) (fun l _ => keeps_states Y hY _) (fun l _ => keeps_states Y hY _)
    rw [hmain] at hr
    have hr' := mem_mainRib hr
    rcases Array.mem_append.mp hr' with h | h
    · exact absurd (by simp [InBlock, blk, hrn]) (hoth r h)
    · rw [hp] at h
      have h2 := (Array.mem_filter.mp h).1
      simp only at h2
      have hex : exposed (Bgp.ribSettings p) st.bgp st.bgpBest = st.bgpBest := by
        simp [exposed, hmp]
      rw [hex] at h2
      exact short_of_shortE (hdom r (hbest ▸ h2) hrn)
  · exact short_of_shortE (hdom r (hbest ▸ hr) hrn)

end FatTree.Plain.K40.Sol
