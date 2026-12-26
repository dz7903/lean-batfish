import experiments.fattree.runs.trial.Graph

/-!
# Open links and the certificates

`op S u v`: the link from `u` to `v` lets a representative route for the tenants `S` through
(export at `u`, import at `v`). `pick S e`: the chains of edge router `e`, one per aggregation
router of its pod that is open to `e` and has an open core.
-/

namespace FatTree.Exits.K40.Trial

open LeanBatfish LeanBatfish.Model

attribute [local irreducible] network

/-- A prefix outside the fabric. -/
def p0 : Prefix := .make (.ofOctets 8 8 8 0) ⟨24, by decide⟩

def isCoreB (v : Fin n) : Bool := decide (IsCore network v)

/-- A representative route for the tenants `S` at router `u`: marked external, and gone down
unless `u` is a core. -/
def rep (S : List Nat) (u : Fin n) : Route :=
  { network := p0, nextHop := .ip (.ofOctets 198 18 0 1), protocol := .bgp, admin := 20
    bgp := some {
      communities := CommunitySet.ofArray
        ((S.map tenantTag).toArray.push externalTag ++
          (if isCoreB u then #[] else #[downTag]))
      receivedFrom := .ip (.ofOctets 198 18 0 1) } }

def passesG (cu cv : Configuration) (s : Bgp.Session) (r : Route) : Bool :=
  match Bgp.exportRoute cu s.reverse r with
  | .ok (some r') =>
    match Bgp.importRoute cv s r' with
    | .ok (some _) => true
    | _ => false
  | _ => false

theorem passesG_spec {cu cv : Configuration} {s : Bgp.Session} {r : Route}
    (h : passesG cu cv s r = true) :
    ∃ x' y', Bgp.exportRoute cu s.reverse r = .ok (some x') ∧ Bgp.importRoute cv s x' = .ok (some y') := by
  unfold passesG at h
  split at h
  · rename_i x' hx
    split at h
    · rename_i y' hy
      exact ⟨x', y', hx, hy⟩
    · cases h
  · cases h

def passes (S : List Nat) (u v : Fin n) (l : BgpLink) : Bool :=
  passesG network.routers[u].config network.routers[v].config l.session (rep S u)

def op (S : List Nat) (u v : Fin n) : Bool :=
  network.routers[v].bgpLinks.any fun l => l.sender == u.val && passes S u v l

def senders (v : Fin n) : List (Fin n) :=
  network.routers[v].bgpLinks.toList.filterMap fun l =>
    if h : l.sender < n then some ⟨l.sender, h⟩ else none

def pick (S : List Nat) (e : Fin n) : List (Fin n × Fin n) :=
  (senders e).filterMap fun a =>
    if op S a e then
      ((senders a).find? fun c => decide (IsCore network c) && op S c a).map (·, a)
    else none

def certAll (S : List Nat) : Bool :=
  (List.finRange n).all fun e => !decide (IsEdge network e) || certOk (op S) e (pick S e)

end FatTree.Exits.K40.Trial
