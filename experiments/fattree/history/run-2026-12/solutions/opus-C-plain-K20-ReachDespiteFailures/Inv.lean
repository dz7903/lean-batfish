import experiments.fattree.runs.trial.Step

/-!
# Every update keeps the invariant
-/

namespace FatTree.Plain.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt FatTree Std.WP

attribute [local irreducible] FatTree.Plain.K20.network

theorem isBgp_of {x : Route} {a : BgpAttrs} (hb : x.bgp = some a) (hg : x.generated = false) :
    x.isBgpRoute = true := by
  simp [Route.isBgpRoute, hb, hg]

theorem ifaceD_isBgp {d : Nat} {x : Route} (h : IfaceD d x) : x.isBgpRoute = true := by
  obtain ⟨a, hb, -, -, -, -, hg, -⟩ := h
  exact isBgp_of hb hg

theorem orig_isBgp {x : Route} (h : Orig x) : x.isBgpRoute = true := by
  obtain ⟨a, hb, -, -, -, hg, -⟩ := h
  exact isBgp_of hb hg

theorem dst_of_inBlock {x : Route} (h : InBlock block x) : x.network = dst := by
  simpa [InBlock, block] using h

/-- The receiver's interface from the postcondition of kind `0`. -/
theorem iface_of_post {d : Nat} {z : Route} {ip : Ip}
    (h : if d = 0 then False else IfaceD d z ∧ z.bgp.map (·.receivedFrom) = some (.ip ip)) :
    Iface d z := by
  unfold Iface
  split
  · rename_i h0; rw [if_pos h0] at h; exact h.elim
  · rename_i h0; rw [if_neg h0] at h; exact h.1

/-- The sender's precondition of kind `0`, from its interface, for a route with BGP attributes. -/
theorem pre_of_iface {d : Nat} {x : Route} (h : Iface d x) (hb : x.bgp ≠ none) :
    if d = 0 then Orig x else IfaceD d x := by
  unfold Iface at h
  split
  · rename_i h0; rw [if_pos h0] at h
    rcases h with ⟨hb', -⟩ | h
    · exact absurd hb' hb
    · exact h
  · rename_i h0; rw [if_neg h0] at h; exact h

theorem iface_generated {d : Nat} {x : Route} (h : Iface d x) : x.generated = false := by
  unfold Iface at h
  split at h
  · rcases h with ⟨-, hg⟩ | ⟨a, -, -, -, -, hg, -⟩ <;> exact hg
  · obtain ⟨a, -, -, -, -, -, hg, -⟩ := h; exact hg

theorem sender_eq {v : Fin network.size} {l : BgpLink} (hl : l ∈ (R v).bgpLinks) {k : Router}
    (hk : network.routers[l.sender]? = some k) : k = R ⟨l.sender, (lf v hl).lt⟩ := by
  rw [Array.getElem?_eq_getElem (lf v hl).lt] at hk
  exact (Option.some.inj hk).symm

/-- What a neighbor sends of a route of its interface fits the receiver's interface. -/
theorem send_fits (v : Fin network.size) {l : BgpLink} (hl : l ∈ (R v).bgpLinks) (x : Route)
    (hx : P l.sender x) (hin : InBlock block x) :
    SendFitsP block (P v.val) (R ⟨l.sender, (lf v hl).lt⟩) l.session.reverse (R v).config
      l.session x := by
  have hxn := dst_of_inBlock hin
  rw [cfg_eq v]
  refine sendFitsP_of_main (cfg_eq ⟨l.sender, (lf v hl).lt⟩) ?_ ?_
  · by_cases hb : x.bgp = none
    · exact triple_bgp_none hb
    · exact triple_mono (vc0 hl x hxn (pre_of_iface hx hb)) fun o h z hz => iface_of_post (h z hz)
  · intro hnb
    have hg := iface_generated hx
    refine ⟨hg, ?_⟩
    unfold P Iface at hx
    split at hx
    · rename_i h0
      exact triple_mono (vc3 hl h0 x hxn hg) fun o h z hz => iface_of_post (h z hz)
    · rw [ifaceD_isBgp hx] at hnb; cases hnb

theorem origination (v : Fin network.size) : ∀ p, (R v).bgp = some p →
    ∀ name mech, (name, mech) ∈ bgpOrigination (R v).config p →
    ∀ pol, name.bind (R v).config.routingPolicies.find? = some pol →
    ∀ x, P (R v).index x → InBlock block x →
      FitsOptP block (P (R v).index) (Bgp.redistribute (R v).config p pol mech x) := by
  have F := rf v
  intro p hp name mech hnm pol hpol x hx hin y hy hyin
  rw [F.index] at hx ⊢
  by_cases hbgp : x.isBgpRoute = true
  · rw [redistribute_bgp hbgp] at hy; cases hy
  · unfold P Iface at hx
    split at hx
    · rename_i h0
      have hvo := F.dist0.mp h0
      rcases hx with ⟨hb, hg⟩ | horig
      · obtain ⟨vv, hvv⟩ := v
        simp only at hvo
        subst hvo
        rw [bgp_o hvv] at hp
        cases hp
        unfold bgpOrigination at hnm
        rw [F.exportRib] at hnm
        rw [cfg_eq] at hpol hy
        simp only [↓reduceIte, p0_policies, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff,
          or_false] at hnm
        rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [Option.bind_some] at hpol
          have := of_triple (vcOrig pol hpol x (dst_of_inBlock hin) hb hg) hy y rfl
          unfold P Iface
          rw [if_pos h0]
          exact Or.inr this
        · simp at hpol
      · rw [orig_isBgp horig] at hbgp; exact absurd rfl hbgp
    · rw [ifaceD_isBgp hx] at hbgp; exact absurd rfl hbgp

theorem bgpBlock (v : Fin network.size) :
    BgpBlockP network block P (fun _ _ _ => False) (R v) := by
  have F := rf v
  obtain ⟨p, hp, hagg, _⟩ := F.bgp
  refine ⟨by rw [F.ann]; simp, ?_, origination v, ?_, ?_, ?_, ?_⟩
  · intro p' hp'; rw [hp] at hp'; cases hp'; rw [hagg]; simp
  · intro ip s hs; rw [F.ext] at hs; simp at hs
  · intro l hl k hk; exact (lf v hl).addp
  · intro l hl k hk; rw [(lf v hl).gen]; simp
  · intro l hl k hk x hx hin
    rw [sender_eq hl hk, F.index]
    exact send_fits v hl x hx hin

theorem blockRouter (v : Fin network.size) :
    BlockRouterP network block P (fun _ _ _ => False) (R v) := by
  have F := rf v
  refine ⟨?_, by rw [F.statics]; simp, by rw [F.gens]; simp, by rw [F.ospfLocal]; simp,
    by rw [F.isisLocal1]; simp, by rw [F.isisLocal2]; simp, ?_, ?_, bgpBlock v⟩
  · intro y hy hin
    obtain ⟨ho, -, hb, hg, -⟩ := F.baseDst y hy (dst_of_inBlock hin)
    rw [F.index]
    unfold P Iface
    rw [if_pos (F.dist0.mpr ho)]
    exact Or.inl ⟨hb, hg⟩
  · have h := F.ospf; simp only [R, Fin.getElem_fin] at h; simp [OspfOwnP, h]
  · have h := F.isis; simp only [R, Fin.getElem_fin] at h; simp [IsisOwnP, h]

/-- **Every update keeps the invariant.** -/
theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Quiet network v x) (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  have hx : x = #[] := hx
  subst hx
  obtain ⟨st, hst, heq⟩ := update_step v Y
  rw [heq]
  have F := rf v
  have h := step_blockP hst (blockRouter v) (states_inv hY _) (by simp)
    (by rw [F.ospfLinks]; simp) (by rw [F.isisLinks]; simp) (fun l _ => states_inv hY _)
  rw [F.index] at h
  exact h

end FatTree.Plain.K20.Trial
