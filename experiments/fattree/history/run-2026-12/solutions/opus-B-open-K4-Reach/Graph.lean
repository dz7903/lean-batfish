import experiments.fattree.runs.trial.Lemmas

/-!
# The CB-graph of the fat tree with 4 pods, policy `open`, for the destination

* Invariant of a router: the routes it holds for the destination are among `U` (the library's
  `KeepsBlock`), every route it holds is usable for forwarding (`AllFwd`), and its best paths are
  of the kinds the BGP RIB selects (`Kind`).
* Converged predicates: `conn`, its main RIB has, for each of its connected routes, a usable
  route of the same prefix (so next hops on its links resolve); `sel`, it selects a route for
  the destination that it sends on.
* CB-roots: `conn` at every router; `sel` at `edge0_0`, given its own `conn`.
* CB-edges: `sel` along every link over which every route the neighbor may select for the
  destination is sent, accepted and resolvable (`linkB`), given the receiver's own `conn`.
-/

namespace FatTree.Open.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory LeanBatfish.Theory.IndexedCBGraph
  LeanBatfish.Reasoning FatTree

/-- The checks on the routers hold. -/
theorem routersB_eq : routersB = true := by native_decide

theorem size_eq : network.size = 20 := by native_decide

theorem stepCheck_eq : network.stepCheck = true := by native_decide

theorem router_ok (i : Fin network.size) :
    let r := network.routers[i]
    r.index = i.val ∧ network.blockRouterCheck blk U menu r = true ∧ fwdRouterB r = true ∧
    (∀ e ∈ r.externalPeers, rejectsB r.config e.2 = true) ∧ bgpB r = true ∧ uB i.val = true ∧
    (i.val ≠ origin → r.base.all (outsideB blk ·.network) = true) ∧
    (i.val = origin → originB r = true) := by
  have h := routersB_eq
  simp only [routersB, Bool.and_eq_true, List.all_eq_true] at h
  have h := h.2 i (List.mem_finRange i)
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Array.all_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  refine ⟨h1, h2, h3, fun e he => h4 e he, h5, h6, fun hi => ?_, fun hi => ?_⟩
  · rcases h7 with h7 | h7
    · exact absurd h7 hi
    · exact Array.all_eq_true'.mpr h7
  · rcases h8 with h8 | h8
    · exact absurd hi h8
    · exact h8

/-! ## The invariant -/

theorem step_cands {net : Array Router} {r : Router} {X : Nat → RouterState} {input : Input}
    {st : RouterState} (h : r.step net X input = .ok st) {p : BgpProcess} (hp : r.bgp = some p) :
    ∃ cands, r.bgpCandidates net p X (X r.index) (Rib.ofRoutes (X r.index).main) input = .ok cands ∧
      st.bgpBest = (selectBgp (Bgp.ribSettings p) (Rib.ofRoutes (X r.index).main) (X r.index).bgp
        cands).2 := by
  obtain ⟨_, _, _, _, _, _, hbgp, _⟩ := step_parts h
  obtain ⟨cands, hc, hres⟩ := Router.bgpStep_cands hp hbgp
  exact ⟨cands, hc, congrArg Prod.snd hres⟩

/-- The invariant of router `v`. -/
def Inv (v : Fin network.size) (x : RouterState) : Prop :=
  KeepsBlock blk (U v.val) x ∧ AllFwd x ∧ ∀ y ∈ x.bgpBest, Kind y

theorem allFwd_empty : AllFwd {} := by
  simp [AllFwd, RouterState.routes, Every]

theorem inv_empty (v : Fin network.size) : Inv v {} :=
  ⟨keepsBlock_empty, allFwd_empty, by simp⟩

theorem states_inv {Y : Fin network.size → RouterState} (hY : ∀ w, Inv w (Y w)) (k : Nat) :
    KeepsBlock blk (U k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · rename_i h; exact ⟨(hY ⟨k, h⟩).1, (hY ⟨k, h⟩).2.1⟩
  · exact ⟨keepsBlock_empty, allFwd_empty⟩

theorem states_val (Y : Fin network.size → RouterState) (v : Fin network.size) :
    network.states Y v.val = Y v := by
  unfold Network.states
  simp [v.isLt]

/-- What an update of router `v` does, with admissible input: it succeeds, it is the update on
the input without the announcements for the destination, and it keeps the invariant. -/
theorem update_spec (v : Fin network.size) (Y : Fin network.size → RouterState)
    (x : Input) (hx : Open network v x) (hY : ∀ w, Inv w (Y w)) :
    ∃ st, network.system.update v Y x = st ∧
      network.routers[v].step network.routers (network.states Y) (filt x) = .ok st ∧
      Inv v st := by
  have hok := router_ok v
  simp only [] at hok
  obtain ⟨hidx, hblock, hfwd, hrej, _, _, _, _⟩ := hok
  have hann : ∀ a ∈ x, ∃ network asPath communities med origin,
      a.2 = announcement a.1 network asPath communities med origin := hx
  obtain ⟨st, hst, hupd⟩ := update_ok network stepCheck_eq v Y x (by
    intro a ha
    obtain ⟨_, _, _, _, _, h⟩ := hann a ha
    rw [h]; rfl)
  have hfilt : network.routers[v].step network.routers (network.states Y) x =
      network.routers[v].step network.routers (network.states Y) (filt x) := by
    apply step_filter
    intro a ha hb e he
    obtain ⟨n, asPath, cs, med, o, h⟩ := hann a ha
    have hn : a.2.network = dst := by simpa [blk] using hb
    exact importRoute_rejects (hrej e he) (by rw [h]; rfl) (ip := a.1) (by rw [h]; rfl) hn
  rw [hfilt] at hst
  refine ⟨st, hupd, hst, ?_, ?_, ?_⟩
  · have := step_block (menu := menu) hst hblock (by rw [hidx, states_val]; exact (hY v).1)
      (by
        intro a ha hin
        simp only [filt, Array.mem_filter, Bool.not_eq_true'] at ha
        exact absurd hin (by simp [InBlock, ha.2]))
      (fun l _ => (states_inv hY l.sender).1) (fun l _ => (states_inv hY l.sender).1)
      (fun l _ => (states_inv hY l.sender).1)
    rwa [hidx] at this
  · refine step_fwd hst hfwd (fun k => (states_inv hY k).2) ?_
    intro a ha
    simp only [filt, Array.mem_filter] at ha
    obtain ⟨_, _, _, _, _, h⟩ := hann a ha.1
    rw [h]; rfl
  · intro y hy
    have hb := (router_ok v).2.2.2.2.1
    unfold bgpB at hb
    split at hb
    · rename_i p hp
      simp only [Bool.and_eq_true, Array.isEmpty_iff] at hb
      obtain ⟨⟨⟨⟨hann', hagg⟩, _⟩, _⟩, _⟩ := hb
      obtain ⟨cands, hc, hres⟩ := step_cands hst hp
      have hy' : y ∈ cands := mem_selectBgp (Or.inr (hres ▸ hy))
      exact cands_kind hc hann' (by simpa using hagg) hy'
    · cases hb

/-! ## The converged predicates, the roots and the edges -/

inductive Idx
  | conn
  | sel
  deriving DecidableEq, Repr

/-- The converged predicates. -/
def Q (v : Fin network.size) : Idx → RouterState → Prop
  | .conn, x => ∃ rs, x.main = mainRib rs ∧ ∀ c ∈ network.routers[v].base, c.nonRouting = false →
      ∃ y ∈ mainRib rs, y.network = c.network ∧ y.nonForwarding = false
  | .sel, x => ∃ r ∈ x.bgpBest, r.network = dst ∧ ((Rib.ofRoutes x.main).isActive r = true ∨
      (network.routers[v].config.exportBgpFromBgpRib = true ∧
        (r.bgp.map (·.receivedFrom)) = some .self))

def toFin (u : Nat) : Option (Fin network.size) :=
  if h : u < network.size then some ⟨u, h⟩ else none

def roots : List (Root network.size Idx) :=
  (List.finRange network.size).map (fun v => { router := v, concl := .conn }) ++
  match toFin origin with
  | some o => [{ router := o, own := [.conn], concl := .sel }]
  | none => []

def edges : List (Edge network.size Idx) :=
  edgeList.filterMap fun (u, v) => do
    let a ← toFin u
    let b ← toFin v
    pure { src := a, prem := .sel, dst := b, own := [.conn], concl := .sel }

def edgeOkB (e : Edge network.size Idx) : Bool :=
  e.src != e.dst && e.dst.val != origin && e.prem == .sel && e.own == [.conn] &&
    e.concl == .sel &&
    network.routers[e.dst].bgpLinks.any fun l => l.sender == e.src.val && linkB network.routers[e.dst] l

theorem edges_ok : ∀ e ∈ edges, edgeOkB e = true := by native_decide

theorem connected_ok : ∀ v : Fin network.size, connected roots edges v .sel = true := by
  native_decide

theorem edge_facts {e : Edge network.size Idx} (he : e ∈ edges) :
    e.src ≠ e.dst ∧ e.dst.val ≠ origin ∧ e.prem = .sel ∧ e.own = [.conn] ∧ e.concl = .sel ∧
      ∃ l ∈ network.routers[e.dst].bgpLinks, l.sender = e.src.val ∧
        linkB network.routers[e.dst] l = true := by
  have h := edges_ok e he
  simp only [edgeOkB, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Array.any_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, l, hl, h6, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, l, hl, by simpa using h6, h7⟩

theorem origin_fin : toFin origin = some ⟨origin, by rw [size_eq]; decide⟩ := by
  unfold toFin
  rw [dif_pos (by rw [size_eq]; decide)]

theorem root_cases {r : Root network.size Idx} (hr : r ∈ roots) :
    (r.own = [] ∧ r.concl = .conn) ∨ (r.router.val = origin ∧ r.own = [.conn] ∧ r.concl = .sel) := by
  unfold roots at hr
  rw [origin_fin] at hr
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hr
  rcases hr with ⟨v, _, rfl⟩ | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl⟩

end FatTree.Open.K4.Proof
