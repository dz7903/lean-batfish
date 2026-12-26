import experiments.fattree.runs.trial.Links
import experiments.fattree.runs.trial.Sem

/-!
# The invariant: which routes for the prefix each router may hold

`Inv p S v`: the routes router `v` holds for `p` satisfy its interface `C v` and are for the
tenants `S` (`KeepsBlockP` with predicates on attributes), and every route is usable for
forwarding. Updates keep it (`inv_update`): the link conditions are the solver's (`linksVc`,
`wan_keeps*`).
-/

namespace FatTree.Exits.K4.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged Std.WP

/-- The block of the prefix `p`. -/
def block (p : Prefix) : Prefix → Bool := fun q => q == p

/-- Route `r` is for the tenants `S`. -/
def Ten (S : List Nat) (r : Route) : Prop :=
  ∀ t ∈ [1, 2, 3, 4, 5, 6, 7, 8], (communitiesOf r).contains (tenantTag t) = decide (t ∈ S)

/-- The interface of router `k`. -/
def PS (S : List Nat) (k : Nat) (r : Route) : Prop := C k r ∧ Ten S r

/-- The invariant of router `v`. -/
def Inv (p : Prefix) (S : List Nat) (v : Fin network.size) (x : RouterState) : Prop :=
  KeepsBlockP (block p) (PS S v.val) x ∧ AllFwd x

/-- What the WAN announces, as the routers' menus. -/
def Mn (S : List Nat) (k : Nat) (ip : Ip) (x : Route) : Prop := Menu k ip x ∧ Ten S x

theorem allFwd_empty : AllFwd ({} : RouterState) := by
  intro y hy; simp [RouterState.routes] at hy

theorem inv_states {p : Prefix} {S : List Nat} {Y : Fin network.size → RouterState}
    (hY : ∀ w, Inv p S w (Y w)) (k : Nat) :
    KeepsBlockP (block p) (PS S k) (network.states Y k) ∧ AllFwd (network.states Y k) := by
  unfold Network.states
  split
  · exact hY _
  · exact ⟨keepsBlockP_empty, allFwd_empty⟩

theorem states_self (Y : Fin network.size → RouterState) (i : Fin network.size) :
    network.states Y network.routers[i].index = Y i := by
  rw [index_eq]; simp [Network.states]

theorem sender_lt {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks) :
    l.sender < network.size := by
  have h := shape i
  simp only [routerShape, Bool.and_eq_true, Array.all_eq_true'] at h
  have := h.1.2 l hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  rw [size_eq]; exact this.1.1.1

theorem mem_table {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {kd : Kind} (hk : kd ∈ kinds l.sender i.val) :
    ({ sender := l.sender, receiver := i.val, session := l.session, label := ⟨kd, l.sender, i.val⟩ } :
      LinkSpec Lbl) ∈ table.links := by
  simp only [table, List.mem_flatMap, List.mem_map]
  refine ⟨(l.sender, i.val, l.session), ?_, kd, hk, rfl⟩
  simp only [bgpLinks, List.mem_flatMap, List.mem_map]
  refine ⟨network.routers[i], Array.mem_toList_iff.mpr (Array.getElem_mem _), l,
    Array.mem_toList_iff.mpr hl, ?_⟩
  rw [index_eq]

/-- The configuration of the sender of a link. -/
theorem sender_config {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {k : Router} (hk : network.routers[l.sender]? = some k) :
    k.config = configAt snapshot l.sender := by
  have hlt := sender_lt hl
  rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hk
  subst hk
  exact config_eq ⟨l.sender, hlt⟩

/-- A link's transfer, by its verification condition of label `kd`. -/
theorem link_post {i : Fin network.size} {l : BgpLink} (hl : l ∈ network.routers[i].bgpLinks)
    {kd : Kind} (hk : kd ∈ kinds l.sender i.val) {x : Route}
    (hx : Pre ⟨kd, l.sender, i.val⟩ x) :
    Triple (transfer (configAt snapshot l.sender) (configAt snapshot i.val) l.session x) True
      (Post ⟨kd, l.sender, i.val⟩ l.session.remoteIp) (Err ⟨kd, l.sender, i.val⟩) :=
  linksVc _ (mem_table hl hk) x (by intro q hq; cases hq) hx

theorem common_mem (u v : Nat) : Kind.common ∈ kinds u v := by simp [kinds]

theorem ten_mem (u v t : Nat) (b : Bool) (ht : t ∈ [1, 2, 3, 4, 5, 6, 7, 8]) :
    Kind.ten t b ∈ kinds u v := by
  simp only [kinds, List.mem_append, List.mem_flatMap]
  left; right
  exact ⟨t, ht, by cases b <;> simp⟩

/-- **What a link carries stays in the receiver's interface.** -/
theorem link_keeps {S : List Nat} {i : Fin network.size} {l : BgpLink}
    (hl : l ∈ network.routers[i].bgpLinks) {x z : Route} (hx : PS S l.sender x)
    (hz : transfer (configAt snapshot l.sender) (configAt snapshot i.val) l.session x = .ok (some z)) :
    PS S i.val z := by
  refine ⟨?_, fun t ht => ?_⟩
  · have := of_triple (link_post hl (common_mem _ _) (x := x) hx.1) hz
    exact this z rfl
  · have := of_triple (link_post hl (ten_mem _ _ t (decide (t ∈ S)) ht) (x := x)
      ⟨hx.1, hx.2 t ht⟩) hz
    exact this z rfl

end FatTree.Exits.K4.Sol
