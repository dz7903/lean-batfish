import LeanBatfishLib.CBGraph.Chains

namespace Tests.CBGraphChains
open LeanBatfish.Theory IndexedCBGraph

/-! ## A ring

Six routers in a ring, and a route that starts at router `0` and spreads both ways round. Every
other router ends two chains with disjoint links, one each way round, so it tolerates one failed
link; its two links are a cut, so it does not tolerate two. -/

def roots : List (Root 6 Unit) := [{ router := 0, concl := () }]

def e (u v : Fin 6) : Edge 6 Unit := { src := u, prem := (), dst := v, concl := () }

/-- Both directions of each link of the ring. -/
def edges : List (Edge 6 Unit) :=
  [e 0 1, e 1 0, e 1 2, e 2 1, e 2 3, e 3 2, e 3 4, e 4 3, e 4 5, e 5 4, e 5 0, e 0 5]

/-- Two disjoint chains to router `3`: through `1` and `2`, and through `5` and `4`. -/
def cert3 : List Chain := [⟨0, [0, 2, 4]⟩, ⟨0, [11, 9, 7]⟩]

#guard findChains roots edges 2 3 () == cert3

-- The kernel checks a given certificate.
example : chainsOk roots edges 1 3 () cert3 = true := by decide

-- Two disjoint chains, and no more.
#guard (findChains roots edges 5 3 ()).length = 2

-- Compiled code finds and checks certificates for every router but the origin.
example : (List.finRange 6).all (fun v =>
    v == 0 || chainsOk roots edges 1 v () (findChains roots edges 2 v ())) = true := by
  native_decide

-- The certificate and the exhaustive check agree, for one and two failures.
#guard tolerates roots edges 1 3 ()
#guard !tolerates roots edges 2 3 ()

-- Chains that share a link are rejected, in the same direction or the other one.
#guard !chainsOk roots edges 1 3 () [⟨0, [0, 2, 4]⟩, ⟨0, [0, 2, 4]⟩]
#guard chainsOk roots edges 0 2 () [⟨0, [11, 9, 7, 5, 3, 2]⟩]
#guard !chainsOk roots edges 1 2 () [⟨0, [0, 2]⟩, ⟨0, [11, 9, 7, 5, 3, 2]⟩]

-- A chain must end at its target and follow the edges' premises.
#guard !chainsOk roots edges 0 3 () [⟨0, [0, 2]⟩]
#guard !chainsOk roots edges 0 3 () [⟨0, [2, 4]⟩]

/-- From the certificate check to the connectivity of a fault-tolerance proof, for any single
failed link in either direction. -/
example (F₀ : List (Fin 6 × Fin 6)) (hk : F₀.length ≤ 1) (hne : ∀ x ∈ F₀, x.1 ≠ x.2) :
    Connected (avoiding Root.links (F₀.flatMap fun x => [x, (x.2, x.1)]) roots)
      (avoiding Edge.links (F₀.flatMap fun x => [x, (x.2, x.1)]) edges) 3 () := by
  refine connected_of_chainsOk (k := 1) (cs := cert3) (by decide) F₀ hk ?_
  intro x hx
  obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
  have := hne y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
  rcases hxy with h | h
  · exact ⟨h ▸ this, y, hy, by simp [sameLink, h]⟩
  · exact ⟨by rw [h]; exact fun h' => this h'.symm, y, hy, by simp [sameLink, h]⟩

end Tests.CBGraphChains
