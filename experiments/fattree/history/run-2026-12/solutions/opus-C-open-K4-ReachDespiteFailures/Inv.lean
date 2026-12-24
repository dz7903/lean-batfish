import experiments.fattree.runs.trial.Keep
import experiments.fattree.runs.trial.Origin
import experiments.fattree.runs.trial.Facts
import experiments.fattree.runs.trial.Iface
/-!
# The invariant: every router keeps the destination within its interface
-/
namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

/-- What the WAN may announce: anything. -/
def M (_ : Nat) (_ : Ip) (_ : Route) : Prop := True

/-- The structural checks of router `i`, by name. -/
structure Struct (r : Router) (i : Nat) : Prop where
  base : r.base.all (fun y => outsideB block y.network || (i == 12 && y.bgp.isNone && !y.generated)) = true
  statics : r.conditionalStatics.all (outsideB block ·.network) = true
  generated : r.vrf.generatedRoutes.all (outsideB block ·.network) = true
  ospfLocal : r.ospfLocal.all (outsideB block ·.network) = true
  isisLocal1 : r.isisLocal1.all (outsideB block ·.network) = true
  isisLocal2 : r.isisLocal2.all (outsideB block ·.network) = true
  ospf : r.ospf = none
  isis : r.isis = none
  ospfLinks : r.ospfLinks = #[]
  isisLinks : r.isisLinks = #[]
  announcements : r.announcements.all (outsideB block ·.network) = true
  bgp : ∃ p, r.bgp = some p ∧ p.aggregates.all (outsideB block ·.network) = true ∧
    (Bgp.ribSettings p).multipath = false
  fromRib : r.config.exportBgpFromBgpRib = true
  links : ∀ l ∈ r.bgpLinks, l.session.reverse.additionalPaths = false ∧
    l.session.reverse.localEnd.peer.generatedRoutes.all (outsideB block ·.network) = true ∧
    l.sender < network.size ∧ l.sender ≠ i ∧
    ∃ c ∈ r.base, c.nonRouting = false ∧ c.admin = 0 ∧ c.metric = 0 ∧ c.nonForwarding = false ∧
      c.network = Prefix.make l.session.remoteIp c.network.len
  external : ∀ e ∈ r.externalPeers, Staged.rejectsNet dst r.config e.2 = true

theorem struct (i : Fin network.size) : Struct network.routers[i] i.val := by
  have h := struct_ok i
  simp only [structOk, Bool.and_eq_true, Option.isNone_iff_eq_none, Array.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hs⟩, hg⟩, ho⟩, hi1⟩, hi2⟩, hos⟩, his⟩, hol⟩, hil⟩, ha⟩, hp⟩, hr⟩, hlk⟩, he⟩ := h
  refine ⟨hb, hs, hg, ho, hi1, hi2, hos, his, hol, hil, ha, ?_, hr, ?_, ?_⟩
  · revert hp
    cases network.routers[i].bgp with
    | none => simp
    | some p => simp only [Bool.and_eq_true, Bool.not_eq_true']; exact fun h => ⟨p, rfl, h⟩
  · intro l hl
    have := Array.all_eq_true'.mp hlk l hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, bne_iff_ne, ne_eq,
      Array.any_eq_true', beq_iff_eq] at this
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, c, hc, ⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h9⟩⟩ := this
    exact ⟨h1, h2, h3, h4, c, hc, h5, h6, h7, h8, h9⟩
  · intro e he'
    exact Array.all_eq_true'.mp he e he'

end FatTree.Open.K4.Proof

namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

theorem net_of_inBlock {x : Route} (h : InBlock block x) : x.network = dst := by
  simpa [InBlock, block] using h

theorem inBlock_of_net {x : Route} (h : x.network = dst) : InBlock block x := by
  simp [InBlock, block, h]

def baseSpec (l : BgpLink) (i : Nat) : Staged.LinkSpec (Nat × Nat × Bool) :=
  { sender := l.sender, receiver := i, session := l.session, label := (l.sender, i, false) }

def mainSpec (l : BgpLink) (i : Nat) : Staged.LinkSpec (Nat × Nat × Bool) :=
  { sender := l.sender, receiver := i, session := l.session, main := true,
    label := (l.sender, i, true) }

theorem mem_links {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    baseSpec l i.val ∈ links := by
  unfold links
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨network.routers[i], Array.mem_toList_iff.mpr (Array.getElem_mem _), l,
    Array.mem_toList_iff.mpr hl, ?_⟩
  have := index_eq i
  simp only [Fin.getElem_fin] at this
  simp [this, baseSpec]

theorem sender_eq {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) :
    ∃ j : Fin network.size, j.val = l.sender ∧ k = network.routers[j] := by
  have hlt := ((struct i).links l hl).2.2.1
  refine ⟨⟨l.sender, hlt⟩, rfl, ?_⟩
  rw [Array.getElem?_eq_getElem hlt] at hk
  simp only [Option.some.injEq] at hk
  exact hk.symm

/-- What a neighbor sends of its interface arrives within the receiver's (`keep_vc`). -/
theorem send_fits (i : Fin network.size) {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route} (hx : P l.sender x)
    (hin : InBlock block x) :
    SendFitsP block (Pk i.val) k l.session.reverse network.routers[i].config l.session x := by
  obtain ⟨j, hj, rfl⟩ := sender_eq hl hk
  have hnet := net_of_inBlock hin
  have hcu := config_eq j
  rw [hj] at hcu
  rw [config_eq i]
  have hmem := mem_links hl
  rcases P_bgp hx with ⟨hb, hg, h12⟩ | ⟨hb, hg⟩
  · refine sendFitsP_of_main hcu (triple_bgp_none hb) fun _ => ⟨hg, ?_⟩
    have hm : mainSpec l i.val ∈ keepTable.links := by
      refine List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hmem, ?_⟩, rfl⟩)
      simp [h12, baseSpec]
    exact keep_vc _ hm x (fun p hp => by cases hp; exact hnet) ⟨hb, hg⟩
  · refine sendFitsP_of_bgp hcu (by simp [Route.isBgpRoute, hb, hg]) ?_
    exact keep_vc _ (List.mem_append_left _ hmem) x (fun p hp => by cases hp; exact hnet) ⟨hb, hx⟩

end FatTree.Open.K4.Proof

namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

theorem fitsOpt_none {Q : Route → Prop} {e : EvalM (Option Route)}
    (h : ∀ y, e ≠ .ok (some y)) : FitsOptP block Q e := fun y hy => absurd hy (h y)

theorem fitsOpt_mono {Q R : Route → Prop} {e : EvalM (Option Route)} (h : FitsOptP block Q e)
    (hQR : ∀ z, Q z → R z) : FitsOptP block R e :=
  fun y hy hin => hQR y (h y hy hin)

/-- Origination at router `i`: only `edge0_0` originates the destination, within `Pb12`. -/
theorem origination (i : Fin network.size) (p : BgpProcess)
    (hp : network.routers[i].bgp = some p) (name : Option String) (mech : OriginMechanism)
    (hnm : (name, mech) ∈ bgpOrigination network.routers[i].config p) (pol : RoutingPolicy)
    (hpol : name.bind network.routers[i].config.routingPolicies.find? = some pol)
    (x : Route) (hx : P i.val x) (hin : InBlock block x) :
    FitsOptP block (fun z => i.val = 12 ∧ Pb12 z) (Bgp.redistribute network.routers[i].config p pol mech x) := by
  rcases P_bgp hx with ⟨hb, hg, h12⟩ | ⟨hb, hg⟩
  · obtain ⟨h12lt, hf, -, -⟩ := facts12
    have hi : i = ⟨12, h12lt⟩ := Fin.ext h12
    subst hi
    have hrib := (struct ⟨12, h12lt⟩).fromRib
    simp only [Fin.getElem_fin] at hp hnm hpol hrib ⊢
    revert hf
    rw [hp]
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none]
    rintro ⟨⟨⟨hr, ha⟩, hred⟩, hind⟩
    simp only [bgpOrigination, hrib, ↓reduceIte, List.mem_cons, Prod.mk.injEq, hred, hind,
      List.not_mem_nil, or_false] at hnm
    rcases hnm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hc := config_eq ⟨12, h12lt⟩
      simp only [Fin.getElem_fin] at hc
      rw [hc, ← cfg12_eq] at hpol ⊢
      simp only [Option.bind_some, pol12_eq, Option.some.injEq] at hpol
      subst hpol
      exact fitsOpt_mono (fitsOptP_of_triple (orig12_keep p hr ha x (net_of_inBlock hin)))
        fun z hz => ⟨trivial, hz⟩
    · simp at hpol
  · have hbgp : x.isBgpRoute = true := by simp [Route.isBgpRoute, hb, hg]
    rw [redistribute_bgp hbgp]
    exact fitsOpt_none (fun y h => by cases h)


/-- The conditions of `step_blockP` at router `i`. -/
theorem brp (i : Fin network.size) : BlockRouterP network block P M network.routers[i] := by
  have hs := struct i
  have hidx := index_eq i
  refine ⟨?_, hs.statics, hs.generated, hs.ospfLocal, hs.isisLocal1, hs.isisLocal2, ?_, ?_, ?_⟩
  · intro y hy hin
    have := Array.all_eq_true'.mp hs.base y hy
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none,
      Bool.not_eq_true'] at this
    rcases this with h | ⟨⟨h12, hb⟩, hg⟩
    · exact absurd hin (outside_of_outsideB h)
    · rw [hidx, h12]; exact Or.inl ⟨hb, hg⟩
  · unfold OspfOwnP; rw [hs.ospf]; trivial
  · unfold IsisOwnP; rw [hs.isis]; trivial
  refine ⟨hs.announcements, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨p', hp', hagg, -⟩ := hs.bgp
    rw [hp'] at hp; cases hp; exact hagg
  · intro p hp name mech hnm pol hpol x hx hin
    rw [hidx] at hx ⊢
    exact fitsOpt_mono (origination i p hp name mech hnm pol hpol x hx hin)
      fun z hz => by rw [hz.1]; exact Or.inr hz.2
  · intro ip s hs' x _ hin
    exact fitsOpt_none fun y => Staged.import_none_of_rejects (hs.external _ hs')
      (net_of_inBlock hin)
  · intro l hl k _
    exact (hs.links l hl).1
  · intro l hl k _
    exact (hs.links l hl).2.1
  · intro l hl k hk x hx hin
    rw [hidx]
    exact (send_fits i hl hk hx hin).mono fun z hz => P_of_Pk hz

end FatTree.Open.K4.Proof

namespace FatTree.Open.K4.Proof
open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

theorem step_check : network.stepCheck = true := by native_decide

theorem states_fin (Y : Fin network.size → RouterState) (i : Fin network.size) :
    network.states Y i.val = Y i := by
  simp [Network.states]

theorem states_lt (Y : Fin network.size → RouterState) {k : Nat} (h : k < network.size) :
    network.states Y k = Y ⟨k, h⟩ := by
  simp [Network.states, h]

/-- What the WAN announces has a next hop. -/
theorem open_nextHop {v : Fin network.size} {x : Input} (hx : Open network v x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨net, path, cs, med, orig, h⟩ := hx a ha
  rw [h]
  rfl

/-- The invariant of router `v`. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop := KeepsBlockP block (P v.val) x

/-- **Updates keep the invariant.** -/
theorem inv_update (v : Fin network.size) (Y : Fin network.size → RouterState) (x : Input)
    (hx : Open network v x) (hY : ∀ w, Inv w (Y w)) : Inv v (network.system.update v Y x) := by
  obtain ⟨st, hst, heq⟩ := update_ok network step_check v Y x (open_nextHop hx)
  rw [heq]
  have hidx := index_eq v
  have hs := struct v
  have h := step_blockP (M := M) hst (brp v) ?_ (fun _ _ _ => trivial) ?_ ?_ ?_
  · rw [hidx] at h; exact h
  · rw [hidx, states_fin]; exact hY v
  · intro l hl; rw [hs.ospfLinks] at hl; simp at hl
  · intro l hl; rw [hs.isisLinks] at hl; simp at hl
  · intro l hl
    have hlt := (hs.links l hl).2.2.1
    rw [states_lt Y hlt]
    exact hY _

end FatTree.Open.K4.Proof
