import experiments.fattree.runs.trial.Defs
import experiments.fattree.runs.trial.Wan

/-!
# The invariant: what each router holds for the destination

Every router keeps the destination's block in `U` (`KeepsBlock`) and holds only forwarding
routes (`AllFwd`), at every time, whatever the WAN announces.
-/

namespace FatTree.Open.K4.Proof

open LeanBatfish LeanBatfish.Model LeanBatfish.Theory FatTree Reasoning

abbrev N : Network := network

/-! ## Computed facts -/

def wanRejectsB (r : Router) : Bool :=
  r.externalPeers.all fun (_, s) =>
    match s.localEnd.af.importPolicy.bind r.config.routingPolicies.find? with
    | some P => match rejectShape P with
      | some nm => (r.config.routeFilterLists.find? nm).any (·.permits dst)
      | none => false
    | none => false

def fromOriginB (r : Route) : Bool :=
  r.asPath.render == "" ||
    match Regex.parse "(^| )4200000200$" with
    | .ok re => re.find r.asPath.render
    | .error _ => false

theorem fact_index : (List.finRange N.size).all (fun i => N.routers[i].index == i.val) = true := by
  native_decide

theorem fact_block : N.routers.all (N.blockRouterCheck blk U menu) = true := by native_decide

theorem fact_step : N.stepCheck = true := by native_decide

theorem fact_fwd : N.routers.all fwdRouterB = true := by native_decide

theorem fact_wan : N.routers.all wanRejectsB = true := by native_decide

theorem fact_origin :
    (List.range N.size).all (fun i => (U i).all fun x => !blk x.network || fromOriginB x) = true := by
  native_decide

/-! ## Consequences -/

theorem index_eq (i : Fin N.size) : N.routers[i].index = i.val := by
  have := List.all_eq_true.mp fact_index i (List.mem_finRange i)
  simpa using this

theorem blk_iff {p : Prefix} : blk p = true ↔ p = dst := by simp [blk]

theorem fromOrigin_of_B {r : Route} (h : fromOriginB r = true) : FromOrigin r := by
  unfold fromOriginB at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    split at h
    · exact ⟨_, ‹_›, h⟩
    · cases h

theorem origin_of_U {i : Nat} (hi : i < N.size) {x : Route} (hx : x ∈ U i)
    (hb : x.network = dst) : FromOrigin x := by
  have := List.all_eq_true.mp fact_origin i (List.mem_range.mpr hi)
  have := Array.all_eq_true'.mp this x hx
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with h | h
  · rw [blk_iff.mpr hb] at h; cases h
  · exact fromOrigin_of_B h

/-! ## The WAN never gets the destination in -/

theorem collect_filter {α β : Type} (p : α → Bool) (f : α → EvalM (Array β)) :
    ∀ (l : List α), (∀ a ∈ l, p a = false → f a = .ok #[]) →
      Router.collect l f = Router.collect (l.filter p) f
  | [], _ => rfl
  | a :: as, h => by
    have ih := collect_filter p f as fun b hb => h b (List.mem_cons_of_mem _ hb)
    by_cases hp : p a = true
    · simp only [List.filter_cons, hp, ↓reduceIte, Router.collect, ih]
    · have hf := h a List.mem_cons_self (by simpa using hp)
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, Router.collect, hf, ih,
        bind, Except.bind, pure, Except.pure, Array.empty_append]
      cases Router.collect (List.filter p as) f <;> rfl

/-- What is not in the block of the input. -/
def outside (x : Input) : Input := x.filter fun a => !blk a.2.network

theorem bgpStep_filter (net : Array Router) (r : Router) (X : Nat → RouterState) (old : RouterState)
    (oldMain : Rib) (input : Input)
    (h : ∀ a ∈ input, blk a.2.network = true → ∀ e, r.externalPeers.find? (·.1 == a.1) = some e →
      Bgp.importRoute r.config e.2 a.2 = .ok none) :
    r.bgpStep net X old oldMain input = r.bgpStep net X old oldMain (outside input) := by
  unfold Router.bgpStep outside
  split
  · simp only []
    rw [Array.toList_filter, ← collect_filter (fun a : Ip × Route => !blk a.2.network) _ input.toList]
    intro a ha hp
    have hb : blk a.2.network = true := by simpa using hp
    split
    · rfl
    · rename_i e he
      rw [h _ (Array.mem_toList_iff.mp ha) hb _ he]
      rfl
  · rfl

theorem step_outside (net : Array Router) (r : Router) (X : Nat → RouterState) (input : Input)
    (h : ∀ a ∈ input, blk a.2.network = true → ∀ e, r.externalPeers.find? (·.1 == a.1) = some e →
      Bgp.importRoute r.config e.2 a.2 = .ok none) :
    r.step net X input = r.step net X (outside input) := by
  unfold Router.step
  simp only [bgpStep_filter net r X _ _ input h]

/-! ## The invariant is kept -/

/-- What every router holds at every time. -/
def Inv (i : Nat) (x : RouterState) : Prop := KeepsBlock blk (U i) x ∧ AllFwd x

theorem inv_empty (i : Nat) : Inv i {} :=
  ⟨keepsBlock_empty, by simp [AllFwd, RouterState.routes, Every]⟩

theorem inv_states {Y : Fin N.size → RouterState} (hY : ∀ k : Fin N.size, Inv k (Y k)) (k : Nat) :
    Inv k (N.states Y k) := by
  unfold Network.states
  split
  · exact hY ⟨k, ‹_›⟩
  · exact inv_empty k

theorem open_nextHop {i : Fin N.size} {x : Input} (hx : Open N i x) :
    ∀ a ∈ x, a.2.nextHopIp?.isSome = true := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

theorem open_fwd {i : Fin N.size} {x : Input} (hx : Open N i x) : ∀ a ∈ x, Fwd a.2 := by
  intro a ha
  obtain ⟨_, _, _, _, _, h⟩ := hx a ha
  rw [h]; rfl

theorem router_mem (i : Fin N.size) : N.routers[i] ∈ N.routers := Array.getElem_mem _

theorem wan_rejects {i : Fin N.size} {x : Input} (hx : Open N i x) :
    ∀ a ∈ x, blk a.2.network = true → ∀ e, N.routers[i].externalPeers.find? (·.1 == a.1) = some e →
      Bgp.importRoute N.routers[i].config e.2 a.2 = .ok none := by
  intro a ha hb e he
  have hw := Array.all_eq_true'.mp fact_wan _ (router_mem i)
  unfold wanRejectsB at hw
  have hw := Array.all_eq_true'.mp hw e (Array.mem_of_find?_eq_some he)
  obtain ⟨ip, s⟩ := e
  simp only [] at hw ⊢
  split at hw
  · rename_i P hP
    split at hw
    · rename_i nm hnm
      cases hl : (N.routers[i].config.routeFilterLists.find? nm) with
      | none => rw [hl] at hw; cases hw
      | some l =>
        rw [hl] at hw
        have hperm : l.permits dst = true := by simpa using hw
        refine importRoute_rejects hP hnm hl ?_ (open_nextHop hx a ha)
        rw [blk_iff.mp hb]; exact hperm
    · cases hw
  · cases hw

theorem update_inv (i : Fin N.size) (Y : Fin N.size → RouterState) (x : Input) (hx : Open N i x)
    (hY : ∀ k : Fin N.size, Inv k (Y k)) :
    ∃ st, N.routers[i].step N.routers (N.states Y) x = .ok st ∧
      N.system.update i Y x = st ∧ Inv i st := by
  obtain ⟨st, hst, hupd⟩ := update_ok N fact_step i Y x (open_nextHop hx)
  refine ⟨st, hst, hupd, ?_, ?_⟩
  · have hst' := hst
    rw [step_outside _ _ _ _ (wan_rejects hx)] at hst'
    have hc := Array.all_eq_true'.mp fact_block _ (router_mem i)
    have hk := step_block (menu := menu) hst' hc
      (by rw [index_eq]; exact (inv_states hY i).1)
      (by
        intro a ha hb
        unfold outside at ha
        have := (Array.mem_filter.mp ha).2
        simp only [InBlock] at hb
        rw [hb] at this; cases this)
      (fun l _ => (inv_states hY _).1) (fun l _ => (inv_states hY _).1)
      (fun l _ => (inv_states hY _).1)
    rw [index_eq] at hk
    exact hk
  · have hc := Array.all_eq_true'.mp fact_fwd _ (router_mem i)
    exact step_fwd hst hc (fun k => (inv_states hY k).2) (open_fwd hx)

theorem run_inv (ψ : Schedule N.size) (env : N.system.Env) (henv : ∀ t i, Open N i (env t i)) :
    ∀ t (i : Fin N.size), Inv i (N.system.run ψ env N.init t i) :=
  N.system.run_invariant_adm (Open N) (fun i x => Inv i x) N.init (fun i => inv_empty i)
    (fun i Y x hx hY => by
      obtain ⟨st, _, hupd, hinv⟩ := update_inv i Y x hx hY
      show Inv i (N.system.update i Y x)
      rw [hupd]; exact hinv) ψ env henv

end FatTree.Open.K4.Proof
