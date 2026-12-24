import experiments.fattree.spec.plain.k40.Model
import experiments.fattree.runs.trial.Checks

/-! The fat tree with 40 pods under `plain`: the parameters of the proof. -/

namespace FatTreeProof.K40

open LeanBatfish LeanBatfish.Model FatTreeProof

section Generic

variable (N : Network)

/-- Router indices by hostname. -/
def nameIdx : Std.HashMap String Nat :=
  N.routers.foldl (init := ({}, 0)) (fun (m, i) r => (m.insertIfNew r.config.hostname i, i + 1)) |>.1

def finOf (a : Nat) : Option (Fin N.size) := if h : a < N.size then some ⟨a, h⟩ else none

@[irreducible] def e00n : Nat := (nameIdx N).getD "edge0_0" 0

def x0G (e00 : Fin N.size) : Route :=
  (N.routers[e00].base.filter (·.network == FatTree.dst))[0]?.getD default

def pol0G (e00 : Fin N.size) : RoutingPolicy :=
  ((procOf N.routers[e00]).redistributionPolicy.bind
    N.routers[e00].config.routingPolicies.find?).getD default

def y0G (e00 : Fin N.size) : Route :=
  match Bgp.redistribute N.routers[e00].config (procOf N.routers[e00]) (pol0G N e00)
    .redistribute (x0G N e00) with
  | .ok (some y) => y
  | _ => default

/-- The plane-`j` path from `edge0_0` to edge router `e`. -/
def pathForG (idx : Std.HashMap String Nat) (e : Fin N.size) (j : Nat) : List (Fin N.size) :=
  let host := N.routers[e].config.hostname
  let pod := ((host.splitOn "_").headD "").replace "edge" ""
  let names := if pod == "0" then [s!"aggr0_{j}", host]
    else [s!"aggr0_{j}", s!"core{20 * j}", s!"aggr{pod}_{j}", host]
  names.filterMap fun nm => (idx.get? nm).bind (finOf N)

end Generic

/-- Distance (in ASes) from `edge0_0`, by AS number. -/
def dist (a : Nat) : Nat :=
  if a = 4200000200 then 0
  else if 4200100000 ≤ a ∧ a < 4200100400 then 2
  else if 4200000000 ≤ a ∧ a < 4200040000 then
    let r := a - 4200000000
    let p := r / 1000
    let q := r % 1000
    if 100 ≤ q ∧ q < 120 then (if p = 0 then 1 else 3)
    else if 200 ≤ q ∧ q < 220 then (if p = 0 then 2 else 4)
    else 100
  else 100

theorem dist0 (a : Nat) (h : dist a = 0) : a = 4200000200 := by
  unfold dist at h
  split at h
  · assumption
  · split at h
    · cases h
    · split at h
      · simp only at h
        split at h
        · split at h <;> cases h
        · split at h
          · split at h <;> cases h
          · cases h
      · cases h

def N : Network := FatTree.Plain.K40.network

theorem e00_lt : e00n N < N.size := by native_decide

def e00 : Fin N.size := ⟨e00n N, e00_lt⟩

abbrev P : Params :=
  { N, e00, dst := FatTree.dst, x0 := x0G N e00, y0 := y0G N e00, pol0 := pol0G N e00, dist }

def pathFor : Fin N.size → Nat → List (Fin N.size) := pathForG N (nameIdx N)

end FatTreeProof.K40
