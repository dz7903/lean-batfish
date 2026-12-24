import experiments.fattree.runs.trial.Inv

/-! # Liveness: one update, level by level -/

namespace FatTree.Open.K12.Trial

open LeanBatfish LeanBatfish.Model

/-- The main RIB holds the router's base routes. -/
def Conn (M : Network) (i : Fin M.size) (x : RouterState) : Prop :=
  ∃ rs, x.main = mainRib rs ∧ ∀ b ∈ M.routers[i].base, b ∈ mainRib rs

/-- The router selects a route for the destination. -/
def HasDst (x : RouterState) : Prop := ∃ r ∈ x.bgpBest, r.network = FatTree.dst

def Good (M : Network) (L : Nat) (i : Fin M.size) (x : RouterState) : Prop :=
  Conn M i x ∧ (lvl i < L → HasDst x)

theorem base_spec {r : Router} (h : baseB r = true) {b : Route} (hb : b ∈ r.base) :
    b.admin = 0 ∧ b.metric = 0 ∧ b.nonRouting = false ∧ b.nonForwarding = false := by
  have := Array.all_eq_true'.mp h b hb
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
  exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem rootB_spec {r : Router} {p : BgpProcess} (h : rootB r = true) (hp : r.bgp = some p) :
    ∃ b ∈ r.base, ∃ name mech, (name, mech) ∈ bgpOrigination r.config p ∧
      ∃ pol, name.bind r.config.routingPolicies.find? = some pol ∧
      ∃ y, Bgp.redistribute r.config p pol mech b = .ok (some y) ∧ blk y.network = true := by
  unfold rootB at h
  rw [hp] at h
  obtain ⟨b, hb, h⟩ := Array.any_eq_true'.mp h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨name, mech⟩, hm, h⟩ := List.any_eq_true.mp h.2
  simp only [] at h
  split at h
  · rename_i pol hpol
    split at h
    · rename_i y hy
      exact ⟨b, hb, name, mech, hm, pol, hpol, y, hy, h⟩
    · cases h
  · cases h

theorem passB_spec {r k : Router} {l : BgpLink} {x : Route} (h : passB r k l x = true) :
    (x.nonRouting = false ∨
      (k.config.exportBgpFromBgpRib = true ∧ (x.bgp.map (·.receivedFrom)) = some .self)) ∧
    ∃ e, Bgp.exportRoute k.config l.session.reverse x = .ok (some e) ∧
    ∃ z, Bgp.importRoute r.config l.session e = .ok (some z) ∧ blk z.network = true ∧
    ∃ nh, z.nextHop = .ip nh ∧ ∃ b ∈ r.base, b.network = Prefix.make nh b.network.len := by
  unfold passB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨hk, h⟩ := h
  refine ⟨hk, ?_⟩
  split at h
  · rename_i e he
    split at h
    · rename_i z hz
      simp only [Bool.and_eq_true] at h
      obtain ⟨hb, h⟩ := h
      split at h
      · rename_i nh hnh
        obtain ⟨b, hbm, hbn⟩ := Array.any_eq_true'.mp h
        exact ⟨e, he, z, hz, hb, nh, hnh, b, hbm, beq_iff_eq.mp hbn⟩
      · cases h
    · cases h
  · cases h

theorem linkB_spec {M : Network} {r : Router} {l : BgpLink} (h : linkB M r l = true) :
    lvl l.sender < lvl r.index ∧ ∃ k, M.routers[l.sender]? = some k ∧
      l.session.reverse.additionalPaths = false ∧
      ∀ x ∈ U l.sender, blk x.network = true →
        (x.nonRouting = false ∧ x.admin = 0) ∨ passB r k l x = true := by
  unfold linkB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, h⟩ := h
  refine ⟨hl, ?_⟩
  split at h
  · rename_i k hk
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨k, hk, h.1, fun x hx hb => ?_⟩
    have := Array.all_eq_true'.mp h.2 x hx
    simp only [hb, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq] at this
    exact this
  · cases h

attribute [local irreducible] lvl

variable {M : Network} (hM : allChecks M = true)
include hM

theorem step_conn {i : Fin M.size} {Y : Fin M.size → RouterState} {x : Input} {st : RouterState}
    (hst : M.routers[i].step M.routers (M.states Y) x = .ok st) : Conn M i st := by
  have hr : M.routers[i] ∈ M.routers := Array.getElem_mem _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmain⟩ := step_parts hst
  refine ⟨_, hmain, fun b hb => ?_⟩
  obtain ⟨h1, h2, h3, _⟩ := base_spec (hBase hM hr) hb
  exact mem_mainRib_zero (Array.mem_append_left _ (Array.mem_append_left _
    (Array.mem_append_left _ (Array.mem_append_left _ (Array.mem_append_left _ hb))))) h3 h1 h2

theorem update_conn (i : Fin M.size) (Y : Fin M.size → RouterState) (x : Input)
    (hx : FatTree.Open M i x) : Conn M i (M.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok M (hStep hM) i Y x (open_nextHop hx)
  rw [heq]
  exact step_conn hM hst

theorem update_good (L : Nat) (i : Fin M.size) (Y : Fin M.size → RouterState) (x : Input)
    (hx : FatTree.Open M i x) (hI : ∀ k, Inv M k (Y k)) (hG : ∀ k, Good M L k (Y k)) :
    Good M (L + 1) i (M.system.update i Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok M (hStep hM) i Y x (open_nextHop hx)
  rw [heq]
  refine ⟨step_conn hM hst, ?_⟩
  have hr : M.routers[i] ∈ M.routers := Array.getElem_mem _
  have hidx := hIndex hM i
  obtain ⟨p, hp, _, _, _, _, _, _, _, _⟩ := shape_spec (hShape hM hr)
  obtain ⟨_, _, _, _, _, _, hbgp, _, _, _, _, _⟩ := step_parts hst
  obtain ⟨cands, hcands, hsel⟩ := Router.bgpStep_cands hp hbgp
  have h2 : st.bgpBest = (selectBgp _ _ _ cands).2 := congrArg Prod.snd hsel
  intro hlv
  suffices hc : ∃ c ∈ cands, c.network = FatTree.dst by
    obtain ⟨c, hc, hcn⟩ := hc
    obtain ⟨b, hb, hbn⟩ := selectBgp_nonempty (st := Bgp.ribSettings p)
      (main := Rib.ofRoutes (M.states Y M.routers[i].index).main)
      (old := (M.states Y M.routers[i].index).bgp) hc
    exact ⟨b, h2 ▸ hb, hbn.trans hcn⟩
  have hold : M.states Y M.routers[i].index = Y i := by rw [hidx, states_eq]
  obtain ⟨rs, hrs, hbase⟩ := (hG i).1
  have hpar := hParent hM hr
  unfold parentB at hpar
  simp only [Bool.or_eq_true, beq_iff_eq] at hpar
  rcases hpar with hroot | hlink
  · -- `edge0_0` originates the destination.
    have hro := hRoot hM
    unfold rootOk at hro
    rw [← hroot, hidx, Array.getElem?_eq_getElem i.isLt] at hro
    obtain ⟨b, hb, name, mech, hnm, pol, hpol, y, hy, hyb⟩ := rootB_spec hro hp
    have hbm : b ∈ (M.states Y M.routers[i].index).main := by
      rw [hold, hrs]; exact hbase b hb
    obtain ⟨c, hc, hcn⟩ := bgpCandidates_originated hcands hnm hpol hbm hy
    exact ⟨c, hc, hcn.trans (blk_iff.mp hyb)⟩
  · -- A neighbor of a lower level sends it.
    obtain ⟨l, hl, hlb⟩ := Array.any_eq_true'.mp hlink
    obtain ⟨hll, k, hk, hap, hpass⟩ := linkB_spec hlb
    have hks : l.sender < M.size := by
      rcases Nat.lt_or_ge l.sender M.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hk; cases hk
    have hkr : M.routers[l.sender] = k := by
      rw [Array.getElem?_eq_getElem hks] at hk; exact Option.some.inj hk
    have hkm : k ∈ M.routers := hkr ▸ Array.getElem_mem hks
    let k' : Fin M.size := ⟨l.sender, hks⟩
    have hlvk : lvl i < L + 1 → lvl k' < L := by
      intro hlv
      show lvl l.sender < L
      rw [hidx] at hll; omega
    obtain ⟨rx, hrx, hrxn⟩ := (hG k').2 (hlvk hlv)
    have hrxb : blk rx.network = true := blk_iff.mpr hrxn
    have hrxU : rx ∈ U k' := (Every.ofKeeps (hI k').1).2.2.1 rx hrx hrxb
    have hpx : passB M.routers[i] k l rx = true := by
      rcases hpass rx hrxU hrxb with ⟨hnr, had⟩ | h
      · have := (hI k').2.1 rx hrx hnr; omega
      · exact h
    obtain ⟨hkeep, e, he, z, hz, hzb, nh, hnh, b, hb, hbn⟩ := passB_spec hpx
    obtain ⟨pk, hpk, _⟩ := shape_spec (hShape hM hkm)
    have hsk : M.states Y l.sender = Y k' := states_eq Y k'
    obtain ⟨xs, hxs⟩ := bgpCandidates_exports hcands hl hk
    rw [hsk] at hxs
    have hexp : e ∈ xs := by
      refine exports_mem' hxs hpk hap hrx ?_ he
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      rcases hkeep with hnr | hself
      · right; exact (hI k').2.2 rx hrx hrxb hnr
      · left; left; right; exact hself
    have hres : resolvedIn (Rib.ofRoutes (M.states Y M.routers[i].index).main) z = true := by
      unfold resolvedIn
      rw [hnh]
      simp only [Bool.or_eq_true]
      right
      rw [hold, hrs]
      exact resolvable_mainRib (hbase b hb) (base_spec (hBase hM hr) hb).2.2.2
        b.network.len.isLt hbn
    have hxs' : k.exports (M.states Y l.sender) l.session.reverse = .ok xs := by rw [hsk]; exact hxs
    obtain ⟨c, hc, hck⟩ := (bgpCandidates_mem hcands).2 l hl k hk xs hxs' e hexp z hz hres
    refine ⟨c, hc, ?_⟩
    have := congrArg (·.1) hck
    simp only [sourceKey] at this
    rw [this]; exact blk_iff.mp hzb

end FatTree.Open.K12.Trial
