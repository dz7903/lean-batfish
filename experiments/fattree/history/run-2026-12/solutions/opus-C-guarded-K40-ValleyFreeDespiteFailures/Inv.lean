import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Keep

/-!
# The invariant

Every router keeps the routes it holds for the destination within its interface
(`KeepsBlockP` with the predicates `PI`), and every route it holds is usable for forwarding
(`AllFwd`). An update keeps the invariant (`inv_update`), from `step_blockP`: the conditions on
each router (`block_router`) are configuration checks (`Facts`), `edge0_0`'s origination
(`Origin`), and the transfer over each link, proved by the solver for every link (`keep_vc`).
-/

namespace VF40

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged FatTree Std.WP

/-- The invariant of router `v`. -/
def Inv (v : Nat) (x : RouterState) : Prop := KeepsBlockP blk (PI v) x ∧ AllFwd x

theorem inv_empty (v : Nat) : Inv v {} :=
  ⟨keepsBlockP_empty, by simp [AllFwd, RouterState.routes, Every]⟩

theorem postP_imp {d : Nat} {z : Route} (h : PostP d z) : P d z := by
  match d with
  | 0 => exact h.elim
  | _ + 1 => exact h

/-- The links of a network, as `keepLinks` lists those of `N`. -/
def keepLinksOf (M : Network) : List (LinkSpec (Nat × Nat × Bool)) :=
  M.routers.toList.flatMap fun r => r.bgpLinks.toList.flatMap fun l =>
    if role l.sender == 0 then [specOf r l false, specOf r l true] else [specOf r l false]

theorem keepTable_links : keepTable.links = keepLinksOf N := by
  simp only [keepTable, keepLinks, keepLinksOf]

theorem mem_keepLinksOf {M : Network} {r : Router} (hr : r ∈ M.routers) {l : BgpLink}
    (hl : l ∈ r.bgpLinks) : specOf r l false ∈ keepLinksOf M ∧
      (role l.sender = 0 → specOf r l true ∈ keepLinksOf M) := by
  unfold keepLinksOf
  constructor
  · refine List.mem_flatMap.mpr ⟨r, Array.mem_toList_iff.mpr hr, List.mem_flatMap.mpr ⟨l,
      Array.mem_toList_iff.mpr hl, ?_⟩⟩
    split <;> simp
  · intro h0
    refine List.mem_flatMap.mpr ⟨r, Array.mem_toList_iff.mpr hr, List.mem_flatMap.mpr ⟨l,
      Array.mem_toList_iff.mpr hl, ?_⟩⟩
    simp [h0]

section
variable {M : Network} (hM : M = N)
include hM

theorem index_eq' {j : Nat} (hj : j < M.size) : M.routers[j].index = j :=
  index_eq hM ⟨j, hj⟩

theorem states_inv {Y : Fin M.size → RouterState} (hY : ∀ w : Fin M.size, Inv w.val (Y w))
    (k : Nat) : Inv k (M.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact inv_empty k

theorem keep_vc_M {spec : LinkSpec (Nat × Nat × Bool)} (h : spec ∈ keepLinksOf M) :
    keepTable.Vc spec :=
  have h' : spec ∈ keepLinksOf N := (congrArg (fun X => spec ∈ keepLinksOf X) hM).mp h
  keep_vc spec (by rw [keepTable_links]; exact h')

/-- What a link sends of a route of the sender's interface fits the receiver's. -/
theorem send_fits_post {i : Fin M.size} {l : BgpLink} (hl : l ∈ M.routers[i].bgpLinks) {k : Router}
    (hk : M.routers[l.sender]? = some k) {x : Route} (hx : PI l.sender x) (hin : InBlock blk x) :
    SendFitsP blk (PostP (role i.val)) k l.session.reverse M.routers[i].config l.session x := by
  obtain ⟨hlt, -, -, -, -⟩ := link_facts hM hl
  have hk' : k = M.routers[(⟨l.sender, hlt⟩ : Fin M.size)] := by
    rw [Array.getElem?_eq_getElem hlt] at hk
    exact (Option.some.inj hk).symm
  have hkc : k.config = configAt FatTree.Guarded.K40.snapshot l.sender := by
    rw [hk', config_eq hM]
  have hvc := keep_vc_M hM (mem_keepLinksOf (Array.getElem_mem i.isLt) hl).1
  have hnet : ∀ p, keepTable.net = some p → x.network = p := by
    intro p hp; cases hp; exact (inBlock_iff.mp hin)
  rw [config_eq hM]
  have hpost : ∀ (o : Option Route), keepTable.Post (specOf M.routers[i] l false).label
      (specOf M.routers[i] l false).session.remoteIp o → ∀ z, o = some z → PostP (role i.val) z := by
    intro o ho z hz
    have := ho z hz
    simpa [specOf, index_eq hM, index_eq' hM] using this
  have hbgp : x.bgp.isSome = true → Triple (transfer k.config
      (configAt FatTree.Guarded.K40.snapshot i.val) l.session x) True
      (fun o => ∀ z, o = some z → PostP (role i.val) z) (fun _ => True) := by
    intro hs
    have := hvc x hnet ⟨hx, hs⟩
    rw [hkc]
    have h2 : configAt FatTree.Guarded.K40.snapshot i.val =
        keepTable.cfg (specOf M.routers[i] l false).receiver := by
      simp [keepTable, specOf, index_eq hM, index_eq' hM]
    rw [h2]
    exact triple_mono this hpost
  have htr : Triple (transfer k.config (configAt FatTree.Guarded.K40.snapshot i.val) l.session x)
      True (fun o => ∀ z, o = some z → PostP (role i.val) z) (fun _ => True) := by
    cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a => exact hbgp (by simp [hb])
  by_cases h0 : role l.sender = 0
  · refine sendFitsP_of_main rfl htr fun hnb => ?_
    have hP0 : P 0 x := by simpa [PI, h0] using hx
    have hg : x.generated = false := hP0.2.2.1
    have hbn : x.bgp = none := by
      simp only [Route.isBgpRoute, hg, Bool.not_false, Bool.and_true] at hnb
      exact Option.not_isSome_iff_eq_none.mp (by simp [hnb])
    refine ⟨hg, ?_⟩
    have hvm := keep_vc_M hM ((mem_keepLinksOf (Array.getElem_mem i.isLt) hl).2 h0)
    have := hvm x hnet ⟨by simpa [specOf, h0] using hP0, hbn⟩
    rw [hkc]
    have h2 : configAt FatTree.Guarded.K40.snapshot i.val =
        keepTable.cfg (specOf M.routers[i] l true).receiver := by
      simp [keepTable, specOf, index_eq hM, index_eq' hM]
    rw [h2]
    refine triple_mono this ?_
    intro o ho z hz
    have := ho z hz
    simpa [specOf, index_eq hM, index_eq' hM] using this
  · have hb : x.isBgpRoute = true := by
      have hr := role_le hM ⟨l.sender, hlt⟩
      unfold PI at hx
      generalize role l.sender = ρ at hx h0 hr
      match ρ, h0 with
      | 1, _ => exact hx.1
      | 2, _ => exact hx.1
      | 3, _ => exact hx.1
      | 4, _ => exact hx.1
      | 5, _ => exact hx.1
      | n + 6, _ => omega
    exact sendFitsP_of_bgp rfl hb htr

/-- What a link sends of a route of the sender's interface fits the receiver's. -/
theorem send_fits {i : Fin M.size} {l : BgpLink} (hl : l ∈ M.routers[i].bgpLinks) {k : Router}
    (hk : M.routers[l.sender]? = some k) {x : Route} (hx : PI l.sender x) (hin : InBlock blk x) :
    SendFitsP blk (PI M.routers[i].index) k l.session.reverse M.routers[i].config l.session x := by
  rw [index_eq hM]
  exact (send_fits_post hM hl hk hx hin).mono fun z h => postP_imp h

theorem pi_bgp {k : Nat} (hk : role k ≠ 0) (hle : role k ≤ 5) {x : Route} (hx : PI k x) :
    x.isBgpRoute = true ∧ x.nonRouting = false := by
  unfold PI at hx
  generalize role k = ρ at hx hk hle
  match ρ, hk with
  | 1, _ => exact ⟨hx.1, hx.2.1⟩
  | 2, _ => exact ⟨hx.1, hx.2.1⟩
  | 3, _ => exact ⟨hx.1, hx.2.1⟩
  | 4, _ => exact ⟨hx.1, hx.2.1⟩
  | 5, _ => exact ⟨hx.1, hx.2.1⟩
  | n + 6, _ => omega

/-- **The conditions on each router.** -/
theorem block_router (i : Fin M.size) :
    BlockRouterP M blk PI (fun _ _ _ => False) M.routers[i] := by
  have hR := runs hM i
  obtain ⟨p, hp, _, hagg⟩ := hR.bgp
  have hidx := index_eq hM i
  refine ⟨?_, hR.statics, hR.generated, hR.ospfLocal, hR.isisLocal1, hR.isisLocal2, ?_, ?_, ?_⟩
  · -- base
    intro y hy hin
    rw [hidx]
    have hn := inBlock_iff.mp hin
    by_cases h0 : role i.val = 0
    · obtain ⟨hprot, hb, hg, _⟩ := (base_e00 hM h0).1 y hy hn
      simp [PI, h0, P, Advertisable, Route.asPath, Route.communities, hb, hg,
        CommunitySet.contains_empty, AsPath.render]
    · exact absurd hn (base_outside hM h0 y hy)
  · have h1 : M.routers[i.val].ospf = none := hR.ospf
    simp [OspfOwnP, h1]
  · have h1 : M.routers[i.val].isis = none := hR.isis
    simp [IsisOwnP, h1]
  · refine ⟨hR.announcements, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p' hp'; rw [hp] at hp'; cases hp'; exact hagg
    · intro p' hp' name mech hm pol hpol x hx hin
      rw [hp] at hp'; cases hp'
      rw [hidx] at hx ⊢
      by_cases h0 : role i.val = 0
      · have he := (role_zero_iff hM i).mp h0
        obtain ⟨hrid, hadm, hres, -⟩ := orig_facts hM he hp
        intro z hz _
        have := origin_fits (hres name mech hm pol hpol) hrid hadm (inBlock_iff.mp hin) hz
        simpa [PI, h0] using this.1
      · have hb := (pi_bgp hM h0 (role_le hM i) hx).1
        intro z hz
        rw [redistribute_bgp hb] at hz
        cases hz
    · intro ip s hs
      rw [hR.external] at hs
      simp at hs
    · intro l hl k _
      exact (link_facts hM hl).2.2.1
    · intro l hl k _
      exact (link_facts hM hl).2.2.2.1
    · intro l hl k hk x hx hin
      exact send_fits hM hl hk hx hin

/-- **Updates keep the invariant.** -/
theorem inv_update (v : Fin M.size) (Y : Fin M.size → RouterState) (x : Input)
    (hx : Quiet M v x) (hY : ∀ w : Fin M.size, Inv w.val (Y w)) :
    Inv v.val (M.system.update v Y x) := by
  show Inv v.val (M.routers[v].update M.routers (M.states Y) x)
  have hidx := index_eq hM v
  unfold Router.update
  split
  · rename_i st hst
    have hR := runs hM v
    have hs := states_inv hM hY
    refine ⟨?_, ?_⟩
    · have := step_blockP hst (block_router hM v) (by rw [hidx]; exact (hs v.val).1)
        (by intro a ha; rw [hx] at ha; simp at ha)
        (fun l _ => (hs l.sender).1) (fun l _ => (hs l.sender).1) (fun l _ => (hs l.sender).1)
      rwa [hidx] at this
    · exact step_fwd hst hR.fwd (fun k => (hs k).2) (by intro a ha; rw [hx] at ha; simp at ha)
  · rw [hidx]
    exact states_inv hM hY v.val

end

end VF40
