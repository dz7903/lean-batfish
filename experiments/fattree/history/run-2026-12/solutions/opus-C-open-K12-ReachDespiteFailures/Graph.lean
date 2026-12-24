import experiments.fattree.runs.trial.Inv
import experiments.fattree.runs.trial.DelivLinks
import experiments.fattree.runs.trial.Moves

/-!
# The converges-before graph

Predicates (`Pred`): `res`, the next hops of a router's BGP neighbors resolve in its main RIB;
`orig`, `edge0_0` holds its connected route for the destination; `best`, a router has a best
path for the destination. CB-roots: `res` everywhere, `orig` at `edge0_0`, and `best` at
`edge0_0` from `orig` (redistribution). CB-edges: `best` along the links that carry the
destination (`carries`), with `res` at the receiver; the delivery is the solver's (`deliv_links`).
-/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Theory Std.WP

attribute [local irreducible] FatTree.Open.K12.network

inductive Pred | res | orig | best
  deriving DecidableEq, Hashable, Repr

/-- The converged predicates. -/
def Q (v : Fin n) : Pred → RouterState → Prop
  | .res, x => ∀ l ∈ (rt v).bgpLinks, Bgp.resolvable (Rib.ofRoutes x.main) l.session.remoteIp = true
  | .orig, x => ∃ y ∈ x.main, y.network = dst ∧ MainIface y
  | .best, x => ∃ b ∈ x.bgpBest, b.network = dst

def roots : List (IndexedCBGraph.Root n Pred) :=
  (List.finRange n).map (fun v => { router := v, concl := .res }) ++
    [{ router := e00, concl := .orig }, { router := e00, own := [.orig], concl := .best }]

def edges : List (IndexedCBGraph.Edge n Pred) :=
  (List.finRange n).flatMap fun v => (rt v).bgpLinks.toList.filterMap fun l =>
    if h : l.sender < n ∧ carries (roleAt l.sender, roleAt v.1) = true then
      some { src := ⟨l.sender, h.1⟩, prem := .best, dst := v, own := [.res], concl := .best }
    else none

theorem mem_edges {e : IndexedCBGraph.Edge n Pred} (he : e ∈ edges) :
    ∃ v l, l ∈ (rt v).bgpLinks ∧ ∃ h : l.sender < n, carries (roleAt l.sender, roleAt v.1) = true ∧
      e = { src := ⟨l.sender, h⟩, prem := .best, dst := v, own := [.res], concl := .best } := by
  simp only [edges, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and] at he
  obtain ⟨v, l, hl, he⟩ := he
  split at he
  · rename_i h
    cases he
    exact ⟨v, l, Array.mem_toList_iff.mp hl, h.1, h.2, rfl⟩
  · cases he

theorem update_eq (v : Fin n) (Y : Fin n → RouterState) (x : Input)
    (hx : FatTree.Open network v x) :
    ∃ st, (rt v).step network.routers (network.states Y) x = .ok st ∧
      network.system.update v Y x = st :=
  update_ok network stepCheck_eq v Y x (open_nh hx)

/-! ## The CB-roots -/

theorem res_update (v : Fin n) (Y : Fin n → RouterState) (hY : ∀ w, Inv w (Y w)) (x : Input)
    (hx : FatTree.Open network v x) : Q v .res (network.system.update v Y x) := by
  obtain ⟨st, h, heq⟩ := update_eq v Y x hx
  rw [heq]
  have hinv := step_inv v Y hY x hx h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  have hfwd : ∀ z ∈ st.main, z.nonForwarding = false := (AllFwd.tables hinv.2.2).1
  intro l hl
  obtain ⟨_, _, _, _, _, y, hy, hnr, hnet⟩ := (facts v).links l hl
  have key : ∀ rs : Array Route, y ∈ rs → (∀ z ∈ mainRib rs, z.nonForwarding = false) →
      Bgp.resolvable (Rib.ofRoutes (mainRib rs)) l.session.remoteIp = true := by
    intro rs hrs hfw
    obtain ⟨y', hy', hn'⟩ := mainRib_nonempty (p := y.network) ⟨y, hrs, rfl, hnr⟩
    exact resolvable_mainRib hy' (hfw y' hy') y.network.len.isLt (hn'.trans hnet)
  rw [hmain] at hfwd ⊢
  have hy' : y ∈ network.routers[v.1].base := hy
  exact key _ (by simp [hy']) hfwd

theorem e00_role : roleAt e00 = .e00 := by
  have hok := e00Ok_eq
  simp only [e00Ok, Bool.and_eq_true, beq_iff_eq] at hok
  exact hok.1.1.1.1.1

theorem e00_base : ∃ c ∈ (rt e00).base, c.network = dst ∧ c.nonRouting = false ∧ c.admin = 0 ∧
    c.metric = 0 := by
  have hok := e00Ok_eq
  simp only [e00Ok, Bool.and_eq_true, beq_iff_eq, Array.any_eq_true', Bool.not_eq_true'] at hok
  obtain ⟨c, hc, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok.2
  rw [getElem!_pos network.routers 108 size_gt] at hc
  exact ⟨c, hc, h1, h2, h3, h4⟩

theorem orig_update (Y : Fin n → RouterState) (hY : ∀ w, Inv w (Y w)) (x : Input)
    (hx : FatTree.Open network e00 x) : Q e00 .orig (network.system.update e00 Y x) := by
  obtain ⟨st, h, heq⟩ := update_eq e00 Y x hx
  rw [heq]
  have hinv := step_inv e00 Y hY x hx h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts h
  have hkeep := (Every.ofKeepsP hinv.1).1
  obtain ⟨c, hc, hcn, hcr, hca, hcm⟩ := e00_base
  have hc' : c ∈ (network.routers[e00.1]'e00.2).base := hc
  have key : ∀ rs : Array Route, c ∈ rs → (∀ y ∈ mainRib rs, FitsP block (P e00) y) →
      ∃ y ∈ mainRib rs, y.network = dst ∧ MainIface y := by
    intro rs hrs hfits
    have hmem : c ∈ rs.filter (!·.nonRouting) := Array.mem_filter.mpr ⟨hrs, by simp [hcr]⟩
    obtain ⟨y, hy, hyn, hpref⟩ := bestBy_least (key := Rib.mainPreference) hmem
    have hya : y.admin = 0 := by
      simp only [Rib.mainPreference, Rib.morePreferred, hca, hcm, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, Bool.and_eq_false_imp, beq_iff_eq] at hpref
      omega
    have hP := hfits y hy (by simp [InBlock, block, hyn, hcn])
    have hP' : Iface .e00 y := by
      have := e00_role; unfold P at hP; rw [this] at hP; exact hP
    rcases iface_cases hP' with ⟨_, hm⟩ | hb
    · exact ⟨y, hy, hyn.trans hcn, hm⟩
    · obtain ⟨_, h20, _⟩ := hb
      omega
  rw [hmain] at hkeep
  show ∃ y ∈ st.main, y.network = dst ∧ MainIface y
  rw [hmain]
  exact key _ (by simp [hc']) hkeep

theorem best_root (Y : Fin n → RouterState) (_hY : ∀ w, Inv w (Y w)) (x : Input)
    (hx : FatTree.Open network e00 x) (horig : Q e00 .orig (Y e00)) :
    Q e00 .best (network.system.update e00 Y x) := by
  obtain ⟨st, h, heq⟩ := update_eq e00 Y x hx
  rw [heq]
  obtain ⟨_, _, _, _, _, _, hbgpStep, _⟩ := step_parts h
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (facts e00).bgp
  obtain ⟨cands, hc, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  obtain ⟨y, hy, hyn, hym⟩ := horig
  obtain ⟨hrid, hadm, hred, _, hexp⟩ := e00_bgp hp
  obtain ⟨pol, hpol⟩ := e00_pol
  have hmem : (some "~BGP_REDISTRIBUTION_POLICY:default~", OriginMechanism.redistribute) ∈
      bgpOrigination (rt e00).config p := by
    have hexp' : (network.routers[e00.1]'e00.2).config.exportBgpFromBgpRib = true := hexp
    simp [bgpOrigination, hexp', hred]
  have ht := redist_e00 p hrid hadm pol hpol y hym hyn
  obtain ⟨o, ho, z, rfl, hzn, _⟩ := of_triple_ok ht
  have ho' : Bgp.redistribute (rt e00).config p pol .redistribute y = .ok (some z) := by
    rw [rt_e00_config]; exact ho
  have hold : network.states Y (rt e00).index = Y e00 := by
    rw [(facts e00).index, states_eq Y e00.2]
  have hyold : y ∈ (network.states Y (rt e00).index).main := by rw [hold]; exact hy
  obtain ⟨c, hc', hcn⟩ := originated_cand hc hmem
    (by simp only [Option.bind_some]; rw [rt_e00_config]; exact hpol) hyold ho'
  obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y (rt e00).index).main)
    (old := (network.states Y (rt e00).index).bgp) hc'
  refine ⟨b, ?_, hbn.trans (hcn.trans hzn)⟩
  rw [show st.bgpBest = _ from congrArg Prod.snd hsel]
  exact hb

/-! ## The CB-edges -/

theorem mem_delivLinks (v : Fin n) {l : BgpLink} (hl : l ∈ (rt v).bgpLinks)
    (hc : carries (roleAt l.sender, roleAt v.1) = true) :
    ({ sender := l.sender, receiver := v.1, session := l.session
       label := (roleAt l.sender, roleAt v.1, false) } : Staged.LinkSpec Label) ∈ delivLinks := by
  unfold delivLinks
  exact List.mem_filter.mpr ⟨mem_allLinks v hl, by simp [hc]⟩

/-- **A CB-edge**: once the sender has a best path for the destination and the receiver
resolves its neighbors' next hops, the receiver's update selects a best path for it. -/
theorem best_edge (v : Fin n) {l : BgpLink} (hl : l ∈ (rt v).bgpLinks) (hlt : l.sender < n)
    (hc : carries (roleAt l.sender, roleAt v.1) = true) (Y : Fin n → RouterState)
    (hY : ∀ w, Inv w (Y w)) (x : Input) (hx : FatTree.Open network v x)
    (hsrc : Q ⟨l.sender, hlt⟩ .best (Y ⟨l.sender, hlt⟩)) (hres : Q v .res (Y v)) :
    Q v .best (network.system.update v Y x) := by
  obtain ⟨st, h, heq⟩ := update_eq v Y x hx
  rw [heq]
  have F := facts v
  obtain ⟨_, _, _, _, _, _, hbgpStep, _⟩ := step_parts h
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp F.bgp
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgpStep
  obtain ⟨b, hb, hbn⟩ := hsrc
  have hbP : PB l.sender b := (hY ⟨l.sender, hlt⟩).2.1 b hb (by simp [InBlock, block, hbn])
  have hvc := deliv_links _ (mem_delivLinks v hl hc) b (fun q hq => by cases hq; exact hbn) hbP
  obtain ⟨e, he, z, hz, hzn, hznh⟩ := through_of_triple hvc
  have hk : network.routers[l.sender]? = some (rt ⟨l.sender, hlt⟩) := by
    simp only [rt, Fin.getElem_fin]; exact Array.getElem?_eq_getElem hlt
  obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
  have hlinks := F.links l hl
  obtain ⟨pu, hpu⟩ := Option.isSome_iff_exists.mp (facts ⟨l.sender, hlt⟩).bgp
  have hbold : b ∈ (network.states Y l.sender).bgpBest := by rw [states_eq Y hlt]; exact hb
  have hex := exports_mem_adv hxs hpu hlinks.2.2.1 hlinks.2.2.2.1 hbold
    (by rw [← cfgAt_eq ⟨l.sender, hlt⟩]; exact he)
  have hold : network.states Y (rt v).index = Y v := by rw [F.index, states_eq Y v.2]
  have hres' : resolvedIn (Rib.ofRoutes (network.states Y (rt v).index).main) z = true := by
    rw [hold]
    simp only [resolvedIn, hznh, Bool.or_eq_true]
    exact Or.inr (hres l hl)
  obtain ⟨y, hy, hyk⟩ := (bgpCandidates_mem hcands).2 l hl _ hk xs hxs e hex z
    (by rw [← cfgAt_eq v]; exact hz) hres'
  obtain ⟨b', hb', hbn'⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
    (main := Rib.ofRoutes (network.states Y (rt v).index).main)
    (old := (network.states Y (rt v).index).bgp) hy
  refine ⟨b', ?_, hbn'.trans ((congrArg Prod.fst hyk).trans hzn)⟩
  rw [show st.bgpBest = _ from congrArg Prod.snd hsel]
  exact hb'

end FatTree.Open.K12.Trial
