import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Origin
import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Lemmas

/-!
# The verification conditions of the CB-graph

Each condition is about one router's update: the invariant is kept (`step_blockP`, from the
link conditions proved by the solver in `Links.lean`), and the roots and edges reach their
conclusions (the delivery conditions of `Links.lean` and `Origin.lean`).
-/

namespace FatTree.Guarded.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Theory LeanBatfish.Smt Std.WP

set_option maxRecDepth 1000000

/-! ## Configurations and links -/

theorem cfg_eq (v : Fin network.size) : (rt v).config = configAt snapshot v.val := by
  have hf := facts v
  have hmem : (rt v).config ∈ snapshot.configs :=
    config_mem_of_ofSnapshot snapshot (m := fun _ => true) v
  rw [configAt_eq, getElem!_pos snapshot.configs v.val hf.inSnap]
  exact config_eq_of_hostname snapshot hmem hf.inSnap
    (by have := hf.unique; rwa [configAt_eq, getElem!_pos snapshot.configs v.val hf.inSnap] at this)
    (by have := hf.hostname; rwa [configAt_eq, getElem!_pos snapshot.configs v.val hf.inSnap] at this)

/-- The router a link comes from. -/
def senderOf (v : Fin network.size) (l : BgpLink) (hl : l ∈ (rt v).bgpLinks) : Fin network.size :=
  ⟨l.sender, ((facts v).links l hl).1⟩

theorem sender_get (v : Fin network.size) {l : BgpLink} (hl : l ∈ (rt v).bgpLinks) {k : Router}
    (hk : network.routers[l.sender]? = some k) : k = rt (senderOf v l hl) := by
  have h := ((facts v).links l hl).1
  rw [Array.getElem?_eq_getElem h] at hk
  exact (Option.some.inj hk).symm

/-- The label of a link. -/
def lblOf (u v : Nat) : Lbl :=
  { kind := if delivers (role u) (role v) then .deliver else .keep, src := role u, dst := role v }

theorem mem_specs (v : Fin network.size) {l : BgpLink} (hl : l ∈ (rt v).bgpLinks) :
    ({ sender := l.sender, receiver := v.val, session := l.session, label := lblOf l.sender v.val }
      : LinkSpec Lbl) ∈ table.links := by
  simp only [table]
  have hg : (network.routers[v.val]!) = rt v := getElem!_pos _ _ _
  unfold linkSpecs
  refine List.mem_flatMap.mpr ⟨v.val, List.mem_range.mpr v.isLt, ?_⟩
  rw [hg]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨l, Array.mem_toList_iff.mpr hl, rfl⟩)

theorem mem_specs_main (v : Fin network.size) {l : BgpLink} (hl : l ∈ (rt v).bgpLinks)
    (he : role l.sender = .e00) :
    ({ sender := l.sender, receiver := v.val, session := l.session, main := true
       label := { kind := .keep, src := role l.sender, dst := role v.val } }
      : LinkSpec Lbl) ∈ table.links := by
  simp only [table]
  have hg : (network.routers[v.val]!) = rt v := getElem!_pos _ _ _
  unfold linkSpecs
  refine List.mem_flatMap.mpr ⟨v.val, List.mem_range.mpr v.isLt, ?_⟩
  rw [hg]
  refine List.mem_append_right _ (List.mem_map.mpr ⟨l, ?_, rfl⟩)
  exact List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr hl, by simp [he]⟩

theorem recv_iface {ρ : Role} {z : Route} (h : Recv ρ z) : Iface ρ z := by
  cases ρ <;> first | exact h.elim | exact h

theorem iface_bgp {ρ : Role} (hρ : ρ ≠ .e00) {z : Route} (h : Iface ρ z) :
    z.isBgpRoute = true ∧ z.nonRouting = false := by
  cases ρ
  · exact absurd rfl hρ
  all_goals first | exact ⟨h.1, h.2.1⟩ | exact h

/-- **What a link sends stays within the receiver's interface** (`Q`, implied by what the
receiver may receive), from the link conditions. -/
theorem sendFits (v : Fin network.size) {l : BgpLink} (hl : l ∈ (rt v).bgpLinks) {k : Router}
    (hk : network.routers[l.sender]? = some k) (Q : Route → Prop)
    (hrecv : ∀ z, Recv (role v.val) z → Q z)
    (hdel : delivers (role l.sender) (role v.val) = true → ∀ z, Iface (role v.val) z → Q z)
    {x : Route} (hx : PI l.sender x) (hxn : InBlock blk x) :
    SendFitsP blk Q k l.session.reverse (rt v).config l.session x := by
  have hku := sender_get v hl hk
  have hcu : k.config = configAt snapshot l.sender := by rw [hku, cfg_eq]; rfl
  rw [cfg_eq v]
  have hnet : x.network = dstP := by simpa [InBlock, blk] using hxn
  have hvc := links_ok _ (mem_specs v hl)
  refine sendFitsP_of_main hcu ?_ ?_
  · cases hb : x.bgp with
    | none => exact triple_bgp_none hb
    | some a =>
      have ht := hvc x (fun p hp => by cases hp; exact hnet)
        ⟨hx, fun _ => by simp [hb]⟩
      simp only [xfer] at ht
      refine triple_conv ht ?_ (fun _ _ => trivial)
      intro o ho
      show ∀ z, o = some z → Q z
      by_cases hd : delivers (role l.sender) (role v.val) = true
      · simp only [table, Post, lblOf, hd, ite_true] at ho
        intro z hz
        obtain ⟨z', hz', hQ, -⟩ := ho
        subst hz
        cases hz'
        exact hdel hd z hQ
      · simp only [table, Post, lblOf, hd] at ho
        exact fun z hz => hrecv z (ho z hz)
  · intro hnb
    by_cases he : role l.sender = .e00
    · have hx' : Iface (role l.sender) x := hx
      rw [he] at hx'
      refine ⟨hx'.2.2.2.1, ?_⟩
      have hpre : Pre { kind := .keep, src := role l.sender, dst := role v.val } x :=
        ⟨hx, fun h => by cases h⟩
      have hvm := links_ok _ (mem_specs_main v hl he)
      have ht := hvm x (fun p hp => by cases hp; exact hnet) hpre
      simp only [xfer] at ht
      refine triple_conv ht ?_ (fun _ _ => trivial)
      intro o ho z hz
      exact hrecv z (ho z hz)
    · have := (iface_bgp he hx).1
      rw [this] at hnb
      cases hnb

/-- **A link on which the destination travels delivers it**, from the link conditions. -/
theorem deliver (v : Fin network.size) {l : BgpLink} (hl : l ∈ (rt v).bgpLinks)
    (hd : delivers (role l.sender) (role v.val) = true) {b : Route} (hb : PI l.sender b)
    (hbn : b.network = dstP) (hbs : b.bgp.isSome = true) :
    ∃ e, Bgp.exportRoute (rt (senderOf v l hl)).config l.session.reverse b = .ok (some e) ∧
      ∃ z, Bgp.importRoute (rt v).config l.session e = .ok (some z) ∧ Iface (role v.val) z ∧
        z.nextHop = .ip l.session.remoteIp := by
  have hvc := links_ok _ (mem_specs v hl)
  have hpre : Pre (lblOf l.sender v.val) b := ⟨hb, fun _ => hbs⟩
  have ht := hvc b (fun p hp => by cases hp; exact hbn) hpre
  simp only [xfer, table, Post, Err, lblOf, hd, ite_true] at ht
  rw [cfg_eq, cfg_eq]
  exact through_of_triple (Q := fun z => Iface (role v.val) z ∧ z.nextHop = .ip l.session.remoteIp)
    (triple_conv ht (fun o ⟨z, hz, h1, h2⟩ => ⟨z, hz, h1, h2⟩) (fun _ h => h))

/-! ## The invariant -/

theorem e00_fin : e00Idx < network.size := by rw [size_eq]; decide

/-- `edge0_0`. -/
def e00 : Fin network.size := ⟨e00Idx, e00_fin⟩

theorem role_e00 : role e00Idx = .e00 := ((facts e00).role_e00).mpr rfl

theorem blk_iff {r : Route} : InBlock blk r ↔ r.network = dstP := by
  simp [InBlock, blk]

theorem e00_bgp (p : BgpProcess) (hp : (rt e00).bgp = some p) :
    p.routerId = ⟨2886729770⟩ ∧ p.ebgpAdminCost = 20 ∧ p.redistributionPolicy = some redistName ∧
      p.independentNetworkPolicy = none ∧
      ((configAt snapshot e00Idx).routingPolicies.find? redistName).isSome = true := by
  have h := e00Chk_ok
  have hg : (network.routers[e00Idx]!) = rt e00 := getElem!_pos network.routers e00Idx e00_fin
  unfold e00Chk at h
  rw [hg, hp] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- The conditions of `step_blockP` at router `v`. -/
theorem blockRouterP (v : Fin network.size) : BlockRouterP network blk PI MI (rt v) := by
  have hf := facts v
  have hidx := hf.index
  obtain ⟨p, hp, hagg, _⟩ := hf.bgp
  refine ⟨?_, hf.statics, hf.generated, hf.ospfLocal, hf.isisLocal1, hf.isisLocal2, ?_, ?_, ?_⟩
  · intro y hy
    have hb := hf.base
    split at hb
    · rename_i hv
      intro hyin
      have := Array.all_eq_true'.mp hb.1 y hy
      simp only [hyin, Bool.not_true, Bool.false_or, Bool.and_eq_true, Option.isNone_iff_eq_none,
        beq_iff_eq, Bool.not_eq_true'] at this
      obtain ⟨⟨hbn, hpr⟩, hg⟩ := this
      rw [hidx, PI, hv, role_e00]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, bgp, _, _, _, _⟩ := y
      simp only at hbn hpr hg
      subst hbn
      simp [Iface, Down, Exportable, Route.communities, Route.asPath, hpr, hg]
      exact ⟨by simp [CommunitySet.contains], ⟨by simp [CommunitySet.contains], by simp [CommunitySet.contains]⟩, rfl⟩
    · exact fitsP_of_outside (by simpa [outsideB] using Array.all_eq_true'.mp hb y hy)
  · simp [OspfOwnP, hf.ospf]
  · simp [IsisOwnP, hf.isis]
  · refine ⟨hf.announcements, fun p' hp' => by rw [hp] at hp'; cases hp'; exact hagg, ?_, ?_, ?_,
      ?_, ?_⟩
    · intro p' hp' name mech hnm pol hpol x hx hxin
      rw [hp] at hp'; cases hp'
      rw [hidx] at hx ⊢
      by_cases hv : v.val = e00Idx
      · obtain rfl : v = e00 := Fin.ext hv
        obtain ⟨hid, hadm, hred, hind, -⟩ := e00_bgp p hp
        simp only [bgpOrigination, hf.exportRib, ite_true, hred, hind, List.mem_cons,
          Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
        rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [Option.bind_some] at hpol
          rw [cfg_eq] at hpol ⊢
          intro y hy _
          have hx' : Iface .e00 x := by
            have h : Iface (role e00Idx) x := hx
            rwa [role_e00] at h
          have ht := origin_keep p pol hid hadm hpol x hx' (blk_iff.mp hxin)
          have h := (of_triple ht hy y rfl).1
          show Iface (role e00Idx) y
          rw [role_e00]
          exact h
        · simp at hpol
      · have hρ : role v.val ≠ .e00 := fun h => hv (hf.role_e00.mp h)
        have hbgp := (iface_bgp hρ hx).1
        intro y hy
        rw [redistribute_bgpRoute hbgp] at hy
        cases hy
    · intro ip s hs
      rw [hf.external] at hs
      simp at hs
    · intro l hl k hk
      have h := (hf.links l hl).2.2.1
      rw [hk] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact h.1
    · intro l hl k hk
      have h := (hf.links l hl).2.2.1
      rw [hk] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact h.2
    · intro l hl k hk x hx hxin
      rw [hidx]
      exact sendFits v hl hk _ (fun z h => recv_iface h) (fun _ z h => h) hx hxin


theorem allFwd_empty : AllFwd ({} : RouterState) := by
  simp [AllFwd, RouterState.routes, Every]

theorem states_lt (Y : Fin network.size → RouterState) {k : Nat} (hk : k < network.size) :
    network.states Y k = Y ⟨k, hk⟩ := by
  unfold Network.states
  rw [dite_cond_eq_true (eq_true hk)]

theorem inv_states (Y : Fin network.size → RouterState) (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    AllFwd (network.states Y k) := by
  unfold Network.states
  by_cases hk : k < network.size
  · rw [dite_cond_eq_true (eq_true hk)]; exact (hY _).2
  · rw [dite_cond_eq_false (eq_false hk)]; exact allFwd_empty

/-- **A router's update succeeds and keeps the invariant.** -/
theorem step_of (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w)) :
    ∃ st, (rt v).step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st ∧ Inv v st := by
  have hx' : x = #[] := hx
  subst hx'
  obtain ⟨st, hst, heq⟩ := update_ok network stepCheck_ok v Y #[] (by simp)
  have hf := facts v
  have hst : (rt v).step network.routers (network.states Y) #[] = .ok st := hst
  refine ⟨st, hst, heq, ?_, ?_⟩
  · have h := step_blockP (M := MI) hst (blockRouterP v) ?_ (by simp) ?_ ?_ ?_
    · rwa [hf.index] at h
    · rw [hf.index, states_lt Y v.isLt]
      exact (hY v).1
    · rw [hf.ospfLinks]; simp
    · rw [hf.isisLinks]; simp
    · intro l hl
      rw [states_lt Y ((hf.links l hl).1)]
      exact (hY _).1
  · exact step_fwd hst hf.fwd (inv_states Y hY) (by simp)


/-! ## The CB-roots -/

theorem main_of_base {r : Router} {st : RouterState} {rs : Array Route}
    (hmain : st.main = mainRib rs) (hsub : ∀ y ∈ r.base, y ∈ rs) {y : Route} (hy : y ∈ r.base)
    (hnr : y.nonRouting = false) : ∃ y' ∈ st.main, y'.network = y.network := by
  rw [hmain]
  exact mainRib_nonempty ⟨y, hsub y hy, rfl, hnr⟩

theorem root_conn (v : Fin network.size) (Y : network.system.States) (x : Input)
    (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w)) : Q v .conn (network.system.update v Y x) := by
  obtain ⟨st, hst, heq, hinv⟩ := step_of v Y x hx hY
  rw [heq]
  obtain ⟨ospfRes, isisRes, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  intro l hl
  obtain ⟨-, -, -, hbase⟩ := (facts v).links l hl
  obtain ⟨y, hy, hyb⟩ := Array.any_eq_true'.mp hbase
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hyb
  obtain ⟨y', hy'm, hy'n⟩ := main_of_base hmain (fun y hy => by simp [hy]) hy hyb.2
  have hfwd : y'.nonForwarding = false := (AllFwd.tables hinv.2).1 y' hy'm
  rw [hmain] at hy'm ⊢
  exact resolvable_mainRib hy'm hfwd (len := 31) (by decide) (hy'n.trans hyb.1)

theorem root_orig (Y : network.system.States) (x : Input) (hx : Quiet network e00 x)
    (hY : ∀ w, Inv w (Y w)) : Q e00 .orig (network.system.update e00 Y x) := by
  obtain ⟨st, hst, heq, hinv⟩ := step_of e00 Y x hx hY
  rw [heq]
  obtain ⟨ospfRes, isisRes, stat, gens, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  have hb := (facts e00).base
  rw [if_pos (show e00.val = e00Idx from rfl)] at hb
  obtain ⟨y, hy, hyb⟩ := Array.any_eq_true'.mp hb.2
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hyb
  obtain ⟨y', hy'm, hy'n⟩ := main_of_base hmain (fun y hy => by simp [hy]) hy hyb.2
  rw [hyb.1] at hy'n
  refine ⟨y', hy'm, hy'n, ?_⟩
  have hfit := (Every.ofKeepsP hinv.1).1 y' hy'm (blk_iff.mpr hy'n)
  have hI : Iface .e00 y' := by
    have h : Iface (role e00Idx) y' := hfit
    rwa [role_e00] at h
  have hnr := (mem_mainRib_sub (hmain ▸ hy'm)).2
  cases hbg : y'.bgp with
  | none => rfl
  | some a =>
    have := (hI.2.2.2.2.2 (by simp [hbg])).1
    rw [hnr] at this
    cases this


theorem delivers_e00 (ρ : Role) : delivers ρ .e00 = false := by cases ρ <;> rfl

theorem iface_e00 {z : Route} (h : PI e00Idx z) : Iface .e00 z := by
  have h' : Iface (role e00Idx) z := h
  rwa [role_e00] at h'

theorem root_has (Y : network.system.States) (x : Input) (hx : Quiet network e00 x)
    (hY : ∀ w, Inv w (Y w)) (hown : Q e00 .orig (Y e00)) :
    Q e00 .has (network.system.update e00 Y x) := by
  obtain ⟨st, hst, heq, hinv⟩ := step_of e00 Y x hx hY
  rw [heq]
  have hf := facts e00
  obtain ⟨p, hp, hagg, _⟩ := hf.bgp
  obtain ⟨hid, hadm, hred, hind, hpolS⟩ := e00_bgp p hp
  obtain ⟨pol, hpol⟩ := Option.isSome_iff_exists.mp hpolS
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hold : network.states Y (rt e00).index = Y e00 := by
    rw [hf.index]; exact states_lt Y e00.isLt
  rw [hold] at hc
  -- The route `edge0_0` originates from its connected route.
  obtain ⟨y, hy, hyn, hyb⟩ := hown
  have hyI : Iface .e00 y := iface_e00 ((Every.ofKeepsP (hY e00).1).1 y hy (blk_iff.mpr hyn))
  have hyp : y.protocol = .connected := hyI.2.2.2.2.1 hyb
  have hpol' : (rt e00).config.routingPolicies.find? redistName = some pol := by
    rw [cfg_eq]; exact hpol
  obtain ⟨o, ho, z, rfl, hzn⟩ := of_triple_ok (origin_deliver p pol hid hadm hpol y hyn hyb hyp)
  have ho : Bgp.redistribute (rt e00).config p pol .redistribute y = .ok (some z) := by
    rw [cfg_eq]; exact ho
  obtain ⟨w, hw, hwn⟩ := cands_of_origin hc hred hpol' hy ho
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y e00).main) (old := (Y e00).bgp) hw
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y e00).main)
      (Y e00).bgp cands).2 := by
    have := congrArg Prod.snd hsel
    rw [hold] at this
    exact this
  rw [← hbest] at hb
  -- Every candidate is a BGP route of the interface.
  have hcands := bgpCandidates_fits (Q := fun z => Iface .e00 z ∧ z.bgp.isSome = true)
    (Pold := PI e00Idx) (Pk := PI) (M := fun _ _ => False) hc hf.announcements hagg
    (by
      intro name mech hnm pol₁ hpol₁ x₁ hx₁ hx₁in
      simp only [bgpOrigination, hf.exportRib, ite_true, hred, hind, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false] at hnm
      rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [Option.bind_some] at hpol₁
        rw [cfg_eq] at hpol₁ ⊢
        intro y₁ hy₁ _
        exact of_triple (origin_keep p pol₁ hid hadm hpol₁ x₁ (iface_e00 hx₁) (blk_iff.mp hx₁in))
          hy₁ y₁ rfl
      · simp at hpol₁)
    (by intro ip s hs; rw [hf.external] at hs; simp at hs)
    (by
      intro l hl k hk
      have h := (hf.links l hl).2.2.1
      rw [hk] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact h.1)
    (by
      intro l hl k hk
      have h := (hf.links l hl).2.2.1
      rw [hk] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact h.2)
    (by
      intro l hl k hk x₁ hx₁ hx₁in
      refine sendFits e00 hl hk _ (fun z h => ?_) (fun hd => ?_) hx₁ hx₁in
      · have h' : Recv (role e00Idx) z := h
        rw [role_e00] at h'
        exact h'.elim
      · have hd' : delivers (role l.sender) (role e00Idx) = true := hd
        rw [role_e00, delivers_e00] at hd'
        cases hd')
    (Every.ofKeepsP (hY e00).1).1 (by have hx' : x = #[] := hx; subst hx'; simp)
    (fun l hl => by
      rw [states_lt Y ((hf.links l hl).1)]
      exact (Every.ofKeepsP (hY _).1).1)
    (fun l hl => by
      rw [states_lt Y ((hf.links l hl).1)]
      exact (Every.ofKeepsP (hY _).1).2.2.1)
  have hbm : b ∈ cands := mem_selectBgp (Or.inr (hbest ▸ hb))
  have hbI := hcands b hbm (blk_iff.mpr (hbn.trans hwn |>.trans hzn))
  refine ⟨b, hb, hbn.trans hwn |>.trans hzn, hbI.2, Or.inr (hbI.1.2.2.2.2.2 hbI.2).2⟩


/-! ## The CB-edges -/

theorem mem_edges {e : IndexedCBGraph.Edge network.size Idx} (he : e ∈ edges) :
    ∃ v : Fin network.size, ∃ l ∈ (rt v).bgpLinks, ∃ h : l.sender < network.size,
      delivers (role l.sender) (role v.val) = true ∧
      e = { src := ⟨l.sender, h⟩, prem := .has, dst := v, own := [.conn], concl := .has } := by
  obtain ⟨v, -, he⟩ := List.mem_flatMap.mp he
  obtain ⟨l, hl, hle⟩ := List.mem_filterMap.mp he
  split at hle
  · rename_i h
    split at hle
    · rename_i hd
      exact ⟨v, l, Array.mem_toList_iff.mp hl, h, hd, (Option.some.inj hle).symm⟩
    · cases hle
  · cases hle

theorem edge_has (v : Fin network.size) {l : BgpLink} (hl : l ∈ (rt v).bgpLinks)
    (hd : delivers (role l.sender) (role v.val) = true) (Y : network.system.States) (x : Input)
    (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w))
    (hprem : Q (senderOf v l hl) .has (Y (senderOf v l hl))) (hconn : Q v .conn (Y v)) :
    Q v .has (network.system.update v Y x) := by
  obtain ⟨st, hst, heq, hinv⟩ := step_of v Y x hx hY
  rw [heq]
  have hf := facts v
  have hfu := facts (senderOf v l hl)
  obtain ⟨p, hp, hagg, hmp⟩ := hf.bgp
  obtain ⟨pu, hpu, -, -⟩ := hfu.bgp
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgp
  have hold : network.states Y (rt v).index = Y v := by
    rw [hf.index]; exact states_lt Y v.isLt
  rw [hold] at hc
  have hρ : role v.val ≠ .e00 := by
    intro h; rw [h, delivers_e00] at hd; cases hd
  have hv : v.val ≠ e00Idx := fun h => hρ (hf.role_e00.mpr h)
  -- What the sender advertises.
  obtain ⟨b, hb, hbn, hbs, hbkeep⟩ := hprem
  have hbI : PI l.sender b := (Every.ofKeepsP (hY (senderOf v l hl)).1).2.2.1 b hb (blk_iff.mpr hbn)
  obtain ⟨e, he, z, hz, hzI, hznh⟩ := deliver v hl hd hbI hbn hbs
  have hk : network.routers[l.sender]? = some (rt (senderOf v l hl)) :=
    Array.getElem?_eq_getElem ((hf.links l hl).1)
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hc hl hk
  have hxs' := hxs
  rw [states_lt Y ((hf.links l hl).1)] at hxs'
  have hadd : l.session.reverse.additionalPaths = false := by
    have h := (hf.links l hl).2.2.1
    rw [hk] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1
  have hexp : e ∈ xs := exports_mem' hxs' hpu hadd hb
    (hbkeep.imp_right fun h => ⟨hfu.exportRib, h⟩) he
  have hres : resolvedIn (Rib.ofRoutes (Y v).main) z = true := by
    unfold resolvedIn
    rw [hznh]
    simp [hconn l hl]
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hc).2 l hl (rt (senderOf v l hl)) hk xs hxs e hexp z hz hres
  have hzn : z.network = dstP := by
    rw [(Reasoning.importRoute_network hz).1, (Reasoning.exportRoute_network he).1, hbn]
  have hyn : y.network = dstP := (congrArg Prod.fst hyk).trans hzn
  obtain ⟨b2, hb2, hb2n⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (Y v).main) (old := (Y v).bgp) hy
  have hbest : st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (Y v).main)
      (Y v).bgp cands).2 := by
    have := congrArg Prod.snd hsel
    rw [hold] at this
    exact this
  rw [← hbest] at hb2
  rw [hyn] at hb2n
  -- The best path is in the main RIB.
  have hbase : (rt v).base.all (outsideB blk ·.network) = true := by
    have h := hf.base
    rwa [if_neg hv] at h
  obtain ⟨others, hothers, hmain⟩ := step_main_blockP (M := MI) hst (blockRouterP v) hbase
    (by rw [hf.index, states_lt Y v.isLt]; exact (hY v).1)
    (by rw [hf.ospfLinks]; simp) (by rw [hf.isisLinks]; simp)
  simp only [hp, exposed, hmp, Bool.not_false, ite_true] at hmain
  have hb2I : Iface (role v.val) b2 := (Every.ofKeepsP hinv.1).2.2.1 b2 hb2 (blk_iff.mpr hb2n)
  have hb2r := iface_bgp hρ hb2I
  obtain ⟨y2, hy2, hy2n⟩ := mainRib_nonempty (rs := others ++ st.bgpBest.filter (!·.nonRouting))
    ⟨b2, Array.mem_append_right _ (Array.mem_filter.mpr ⟨hb2, by simp [hb2r.2]⟩), hb2n, hb2r.2⟩
  have hy2b : y2 ∈ st.bgpBest := by
    rcases Array.mem_append.mp (mem_mainRib_sub hy2).1 with h | h
    · exact absurd (blk_iff.mpr hy2n) (hothers y2 h)
    · exact (Array.mem_filter.mp h).1
  have hy2I : Iface (role v.val) y2 := (Every.ofKeepsP hinv.1).2.2.1 y2 hy2b (blk_iff.mpr hy2n)
  have hy2s : y2.bgp.isSome = true := by
    have := (iface_bgp hρ hy2I).1
    simp only [Route.isBgpRoute, Bool.and_eq_true] at this
    exact this.1
  refine ⟨y2, hy2b, hy2n, hy2s, Or.inl ?_⟩
  rw [hmain]
  exact isActive_mainRib hy2

end FatTree.Guarded.K12.Trial
