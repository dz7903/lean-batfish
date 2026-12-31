import spec.Model

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- The Boolean check behind `TunnelSetup`, at the configurations `i1`, `i2` and their peer configurations
`k1`, `k2`. -/
def tunnelChk (configs : Array Configuration) (g h : String) (i1 k1 i2 k2 : Nat) : Bool :=
  match configs[i1]?, configs[i2]? with
  | some c1, some c2 =>
    match c1.ipsecPeerConfigs[k1]?, c2.ipsecPeerConfigs[k2]? with
    | some (n1, p1), some (n2, p2) =>
      match p1.kind, p2.kind with
      | .static (some d1) _, .static (some d2) _ =>
        c1.hostname == g && c2.hostname == h &&
        (p2.localAddress == d1 && (⟨c2.hostname, n2⟩ : PeerId) != ⟨c1.hostname, n1⟩ &&
          p1.tunnelInterface.isSome == p2.tunnelInterface.isSome) &&
        (p1.localAddress == d2 && (⟨c1.hostname, n1⟩ : PeerId) != ⟨c2.hostname, n2⟩ &&
          p2.tunnelInterface.isSome == p1.tunnelInterface.isSome) &&
        (session c1 c2 p1 p2).protects && (session c2 c1 p2 p1).protects
      | _, _ => false
    | _, _ => false
  | _, _ => false

/-- The index of the inner gateway `(s, l)` in `configs`. -/
def configIdx (s l : Nat) : Nat := (s - 1) * (levels + 1) + l

/-- The index of the inner network `(s, l)` in `innerNetworks`. -/
def netIdx (s l : Nat) : Nat := (s - 1) * levels + (l - 1)

def findIdx (p : Nat × Nat → Bool) : List (Nat × Nat) → Nat → Option (Nat × (Nat × Nat))
  | [], _ => none
  | x :: xs, n => if p x then some (n, x) else findIdx p xs (n + 1)

/-- Searches the peers of `a` for one that works. -/
def netChk (a : InnerNetwork Nat Nat) : Bool :=
  let s := a.site
  let l := a.level
  (peersOf s l).zipIdx.any fun ((t, m), k1) =>
    match findIdx (· == (s, l)) (peersOf t m) 0 with
    | some (k2, _) =>
      match innerNetworks[netIdx t m]? with
      | some b => b.site != s && b.level == l &&
          tunnelChk configs a.gateway b.gateway (configIdx s l) k1 (configIdx t m) k2
      | none => false
    | none => false

end Company
