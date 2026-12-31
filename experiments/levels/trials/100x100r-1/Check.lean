import spec.Model

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- Peer configurations `j` of `c` and `j'` of `d` form a tunnel that is set up. -/
def edgeOk (c d : Configuration) (j j' : Nat) : Bool :=
  match c.ipsecPeerConfigs[j]?, d.ipsecPeerConfigs[j']? with
  | some (n1, p), some (n2, q) =>
    match p.kind, q.kind with
    | .static (some x) _, .static (some y) _ =>
      decide (q.localAddress = x) && decide (p.localAddress = y) &&
      !decide (c.hostname = d.hostname ∧ n1 = n2) &&
      p.tunnelInterface.isSome == q.tunnelInterface.isSome &&
      (session c d p q).protects && (session d c q p).protects
    | _, _ => false
  | _, _ => false

/-- The index of inner gateway `(s, l)` in `configs`. -/
def idx (s l : Nat) : Nat := (s - 1) * (levels + 1) + 1 + (l - 1)

/-- The `k`-th peer of `(s, l)` gives a same-level tunnel. -/
def witnessOk (s l k : Nat) : Bool :=
  match (peersOf s l)[k]? with
  | some (t, m) =>
    decide (t ≠ s) && decide (m = l) && decide (1 ≤ t ∧ t ≤ sites) &&
    match configs[idx s l]?, configs[idx t m]? with
    | some c, some d =>
      decide (c.hostname = innerName s l) && decide (d.hostname = innerName t m) &&
      (List.range d.ipsecPeerConfigs.size).any (edgeOk c d k)
    | _, _ => false
  | none => false

def allOk : Bool :=
  (numbers sites).all fun s => (numbers levels).all fun l =>
    (List.range (peersOf s l).length).any (witnessOk s l)

end Company
