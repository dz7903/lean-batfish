import experiments.fattree.runs.trial.Updates

/-!
# What a link carries, from the verification conditions of the link tables
-/

namespace FatTree.Plain.K12.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Smt LeanBatfish.Staged

set_option maxRecDepth 100000

open Std.WP in
theorem ok_of_triple' {α : Type} {x : EvalM α} {Q : α → Prop} {E : String → Prop}
    (ht : Triple x True Q E) (hE : ∀ m, ¬ E m) : ∃ a, x = .ok a ∧ Q a := by
  have := (Triple.iff.mp ht) trivial
  match x, this with
  | .ok a, h => exact ⟨a, rfl, h⟩
  | .error m, h => exact absurd h (hE m)

theorem rt_mem (v : Fin network.size) : network.routers[v.val]! ∈ network.routers.toList := by
  rw [getElem!_pos network.routers v.val v.isLt]
  exact Array.mem_toList_iff.mpr (Array.getElem_mem _)

theorem cfg_of {u : Nat} {k : Router} (hk : network.routers[u]? = some k) : cfg u = k.config := by
  unfold cfg
  rw [getElem!_def, hk]

theorem cfg_rt (v : Fin network.size) : cfg (network.routers[v.val]!).index =
    (network.routers[v.val]!).config := by
  rw [(rf v).index]; rfl

/-- The link spec of a BGP link of router `v`. -/
def spec (v : Fin network.size) (l : BgpLink) (main : Bool) : LinkSpec (Nat × Nat × Bool × Nat) :=
  { sender := l.sender, receiver := (network.routers[v.val]!).index, session := l.session,
    main, label := (dist l.sender, dist (network.routers[v.val]!).index, main, senderTag l.sender) }

theorem spec_mem (v : Fin network.size) {l : BgpLink} (hl : l ∈ (network.routers[v.val]!).bgpLinks) :
    spec v l false ∈ invLinks := by
  unfold invLinks
  refine List.mem_flatMap.mpr ⟨_, rt_mem v, List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, ?_⟩⟩
  exact List.mem_cons_self

theorem spec_mem_main (v : Fin network.size) {l : BgpLink}
    (hl : l ∈ (network.routers[v.val]!).bgpLinks) (h0 : dist l.sender = 0) :
    spec v l true ∈ invLinks := by
  unfold invLinks
  refine List.mem_flatMap.mpr ⟨_, rt_mem v, List.mem_flatMap.mpr ⟨l, Array.mem_toList_iff.mpr hl, ?_⟩⟩
  refine List.mem_cons_of_mem _ ?_
  rw [if_pos h0]
  exact List.mem_singleton.mpr rfl

theorem del_mem {v : Fin network.size} {l : BgpLink} {m : Bool} (h : spec v l m ∈ invLinks)
    (hd : dist v.val = dist l.sender + 1) : spec v l m ∈ delLinks := by
  unfold delLinks
  refine List.mem_filter.mpr ⟨h, ?_⟩
  simp only [spec, (rf v).index, hd, beq_self_eq_true]

section
variable (hinv : ∀ l ∈ invTable.links, invTable.Vc l)
  (hdel : ∀ l ∈ delTable.links, delTable.Vc l)

include hinv in

/-- A BGP route of the sender's interface, exported and imported, is in the receiver's. -/
theorem inv_bgp (v : Fin network.size) {l : BgpLink} (hl : l ∈ (network.routers[v.val]!).bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route} (hxn : x.network = FatTree.dst)
    (hx : IfaceB (dist l.sender) x) {y z : Route}
    (hy : Bgp.exportRoute k.config l.session.reverse x = .ok (some y))
    (hz : Bgp.importRoute (network.routers[v.val]!).config l.session y = .ok (some z)) :
    IfaceB (dist v.val) z ∧ (∃ a, z.bgp = some a ∧ a.receivedFrom = .ip l.session.remoteIp) ∧
      z.nextHop = .ip l.session.remoteIp := by
  have hvc := hinv _ (spec_mem v hl) x (fun p hp => by cases hp; exact hxn)
    (by simp only [invTable, spec]; exact hx)
  simp only [invTable, spec, xfer, cfg_rt v, cfg_of hk] at hvc
  have := of_triple hvc (transfer_of_ok hy hz) z rfl
  rw [(rf v).index] at this
  exact this

include hinv in
/-- The origin's connected route, exported directly and imported, is in the receiver's
interface. -/
theorem inv_main (v : Fin network.size) {l : BgpLink} (hl : l ∈ (network.routers[v.val]!).bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route} (hxn : x.network = FatTree.dst)
    (hb : x.bgp = none) (hg : x.generated = false) (h0 : dist l.sender = 0) {y z : Route}
    (hy : Bgp.exportMainRibRoute k.config l.session.reverse x = .ok (some y))
    (hz : Bgp.importRoute (network.routers[v.val]!).config l.session y = .ok (some z)) :
    IfaceB (dist v.val) z ∧ (∃ a, z.bgp = some a ∧ a.receivedFrom = .ip l.session.remoteIp) ∧
      z.nextHop = .ip l.session.remoteIp := by
  have hvc := hinv _ (spec_mem_main v hl h0) x (fun p hp => by cases hp; exact hxn)
    (by simp only [invTable, spec, ↓reduceIte]; exact ⟨hb, hg⟩)
  simp only [invTable, spec, xfer, cfg_rt v, cfg_of hk] at hvc
  have := of_triple hvc (transferMain_of_ok hy hz) z rfl
  rw [(rf v).index] at this
  exact this

include hdel in
/-- A short BGP route, over a link one hop further from the origin, gives a route one AS
longer. -/
theorem del_bgp (v : Fin network.size) {l : BgpLink} (hl : l ∈ (network.routers[v.val]!).bgpLinks)
    (hd : dist v.val = dist l.sender + 1)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route} (hxn : x.network = FatTree.dst)
    (hx : IfaceB (dist l.sender) x) (hlen : x.asPath.length ≤ dist l.sender) :
    ∃ z, transfer k.config (network.routers[v.val]!).config l.session x = .ok (some z) ∧
      ∃ a, z.bgp = some a ∧ a.asPath.length ≤ dist v.val := by
  obtain ⟨a, ha, -⟩ := id hx
  have hvc := hdel _ (del_mem (spec_mem v hl) hd) x (fun p hp => by cases hp; exact hxn)
    (by
      simp only [delTable, spec, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hx, a, ha, ?_⟩
      simpa [Route.asPath, ha] using hlen)
  simp only [delTable, spec, xfer, cfg_rt v, cfg_of hk] at hvc
  obtain ⟨o, ho, ⟨hex, hall⟩⟩ := ok_of_triple' hvc (by simp)
  obtain ⟨z, rfl⟩ := hex trivial
  rw [(rf v).index] at hall
  exact ⟨z, ho, hall z rfl⟩

include hdel in
/-- The origin's connected route, over a link to a router at distance 1, gives a route of one AS. -/
theorem del_main (v : Fin network.size) {l : BgpLink} (hl : l ∈ (network.routers[v.val]!).bgpLinks)
    (hd : dist v.val = dist l.sender + 1)
    {k : Router} (hk : network.routers[l.sender]? = some k) {x : Route} (hxn : x.network = FatTree.dst)
    (hb : x.bgp = none) (hg : x.generated = false) (h0 : dist l.sender = 0) {y z : Route}
    (hy : Bgp.exportMainRibRoute k.config l.session.reverse x = .ok (some y))
    (hz : Bgp.importRoute (network.routers[v.val]!).config l.session y = .ok (some z)) :
    ∃ a, z.bgp = some a ∧ a.asPath.length ≤ dist v.val := by
  have hvc := hdel _ (del_mem (spec_mem_main v hl h0) hd) x (fun p hp => by cases hp; exact hxn)
    (by simp only [delTable, spec, ↓reduceIte]; exact ⟨hb, hg⟩)
  simp only [delTable, spec, xfer, cfg_rt v, cfg_of hk] at hvc
  have := (holds_of_triple hvc (transferMain_of_ok hy hz)).2 z rfl
  rw [(rf v).index] at this
  exact this

end

end FatTree.Plain.K12.Sol
