import LeanBatfish.Model.Network
import LeanBatfishLib.Lemmas.Theory.DataPlane

/-!
# Facts about the network of a snapshot

Checks of delivery, isolation and exits by computation, with their soundness; the array
iteration is the synchronous iteration of the system; and stability is decidable, so that
facts about a concrete network can be proved by evaluation.
-/

namespace LeanBatfish.Model

namespace Network

/-- A check of `Exits` by computation. -/
def checkExits (N : Network) (X : Fin N.size → RouterState) (dst : Ip) (src : String) : Bool :=
  match N.find? src with
  | some i => (N.dataPlane X).canExit dst i
  | none => false

theorem exits_of_check {N : Network} {X : Fin N.size → RouterState} {dst : Ip} {src : String}
    (h : N.checkExits X dst src = true) : N.Exits X dst src := by
  unfold checkExits at h
  split at h
  · rename_i i hi
    exact ⟨i, hi, Theory.DataPlane.exits_of_canExit _ h⟩
  · cases h

/-- A check of `Delivers` by computation. -/
def checkDelivers (N : Network) (X : Fin N.size → RouterState) (dst : Ip) (src tgt : String) : Bool :=
  match N.find? src, N.find? tgt with
  | some i, some j => (N.dataPlane X).canDeliver dst i j
  | _, _ => false

/-- A check of `Isolated` by computation. -/
def checkIsolated (N : Network) (X : Fin N.size → RouterState) (dst : Ip) (src tgt : String) : Bool :=
  match N.find? src, N.find? tgt with
  | some i, some j => (N.dataPlane X).cannotDeliver dst i j
  | _, _ => true

theorem delivers_of_check {N : Network} {X : Fin N.size → RouterState} {dst : Ip}
    {src tgt : String} (h : N.checkDelivers X dst src tgt = true) : N.Delivers X dst src tgt := by
  unfold checkDelivers at h
  split at h
  · rename_i i j hi hj
    exact ⟨i, j, hi, hj, Theory.DataPlane.delivers_of_canDeliver _ h⟩
  · cases h

theorem isolated_of_check {N : Network} {X : Fin N.size → RouterState} {dst : Ip}
    {src tgt : String} (h : N.checkIsolated X dst src tgt = true) : N.Isolated X dst src tgt := by
  intro i j hi hj
  unfold checkIsolated at h
  rw [hi, hj] at h
  exact Theory.DataPlane.not_delivers_of_cannotDeliver _ h

end Network

end LeanBatfish.Model

namespace LeanBatfish.Model.Network

theorem size_iterateArray (N : Network) (e : Fin N.size → Input) :
    ∀ t, (N.iterateArray e t).size = N.size
  | 0 => by simp [iterateArray]
  | t + 1 => by simp [iterateArray, stepArray]

/-- The array iteration is the synchronous iteration of the system. -/
theorem ofArray_iterateArray (N : Network) (e : Fin N.size → Input) :
    ∀ t, N.ofArray (N.iterateArray e t) = N.system.iterate e N.init t := by
  intro t
  induction t with
  | zero =>
    funext i
    simp [ofArray, iterateArray, init, Theory.System.iterate, Array.getD]
  | succ t ih =>
    show _ = N.system.step (N.system.iterate e N.init t) e
    rw [← ih]
    funext i
    have hsize := N.size_iterateArray e t
    have hstates : N.states (N.ofArray (N.iterateArray e t)) =
        fun k => (N.iterateArray e t).getD k {} := by
      funext k
      simp only [states, ofArray]
      split
      · rfl
      · simp [Array.getD]; omega
    simp only [Theory.System.step, ofArray, iterateArray, stepArray, Array.getD_eq_getD_getElem?,
      Array.getElem?_mapFinIdx]
    simp [system, hstates, Array.getD_eq_getD_getElem?]

/-- What `converge` reaches is a state of the synchronous iteration. -/
theorem converge_eq_iterate (N : Network) (e : Fin N.size → Input) (fuel : Nat) :
    ∃ t, N.ofArray (N.converge e fuel) = N.system.iterate e N.init t := by
  suffices h : ∀ fuel t, ∃ t', N.ofArray (converge.go N e (N.iterateArray e t) fuel) =
      N.system.iterate e N.init t' by
    obtain ⟨t', h⟩ := h fuel 0
    exact ⟨t', h⟩
  intro fuel
  induction fuel with
  | zero => intro t; exact ⟨t, ofArray_iterateArray N e t⟩
  | succ fuel ih =>
    intro t
    simp only [converge.go]
    split
    · exact ⟨t, ofArray_iterateArray N e t⟩
    · exact ih (t + 1)

instance (N : Network) : DecidableEq N.system.State := inferInstanceAs (DecidableEq RouterState)

instance (N : Network) (e : Fin N.size → Input) (X : Fin N.size → RouterState) :
    Decidable (N.system.Stable e X) :=
  decidable_of_iff (∀ i, (N.routers[i].update N.routers (N.states X) (e i) : RouterState) = X i) <| by
    constructor
    · intro h; funext i; exact h i
    · intro h i; exact congrFun h i

end LeanBatfish.Model.Network
