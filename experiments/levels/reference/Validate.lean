import LeanBatfish
import spec.FamilyModel
-- For a network with a fault: `import` the model of `spec/family-<fault>` instead, and change the last lines.

/-! `configs S L` of `spec/family/Model.lean` is the IPsec part of the exported network with `S`
sites and `L` levels: the same gateways, each with the same settings, up to the order of the
entries and the text of the keys (Batfish exports hashes); the keys of the two ends of a tunnel are
equal in the export, and those of different tunnels differ. -/

open LeanBatfish Ipsec

def sorted {α : Type} [Repr α] (a : Array (String × α)) : Array String :=
  (a.map fun (n, x) => n ++ " " ++ reprStr x).qsort (· < ·)

def withoutKey (k : IkePhase1Key) : IkePhase1Key := { k with keyHash := k.keyHash.map fun _ => "key" }

/-- The IPsec settings, with the keys' text left out. -/
def settings (c : Configuration) : List (Array String) :=
  [sorted (c.ikePhase1Keys.map fun (n, k) => (n, withoutKey k)),
   sorted (c.ikePhase1Policies.map fun (n, p) => (n, { p with ikePhase1Key := p.ikePhase1Key.map withoutKey })),
   sorted c.ikePhase1Proposals, sorted c.ipsecPeerConfigs, sorted c.ipsecPhase2Policies, sorted c.ipsecPhase2Proposals]

/-- Pairs (key here, key there) of the same policies. -/
def keyPairs (c d : Configuration) : Array (Option String × Option String) :=
  c.ikePhase1Policies.map fun (n, p) =>
    (p.ikePhase1Key.bind (·.keyHash), (d.ikePhase1Policies.find? n).bind (·.ikePhase1Key) |>.bind (·.keyHash))

def validate (size : String) (S L : Nat) : IO Unit := do
  let .ok s ← Decode.snapshot s!"experiments/levels/spec/{size}/export" | throw (.userError "cannot read")
  let family := Company.configs S L
  let real := s.configs.filter fun c => !c.ipsecPeerConfigs.isEmpty || c.hostname.startsWith "i" || c.hostname.startsWith "o"
  let pairs := family.filterMap fun c => (real.find? (·.hostname == c.hostname)).map ((c, ·))
  let same := pairs.all fun (c, d) => settings c == settings d ||
    -- With one site there are no tunnels, and Batfish leaves out what nothing refers to.
    (S == 1 && c.ipsecPeerConfigs.isEmpty && d.ipsecPeerConfigs.isEmpty)
  let keys := (pairs.flatMap fun (c, d) => keyPairs c d).toList.eraseDups
  let bijective := (keys.map (·.1)).eraseDups.length == keys.length && (keys.map (·.2)).eraseDups.length == keys.length &&
    keys.all fun (a, b) => a.isSome && b.isSome
  let others := s.configs.filter fun c => !family.any (·.hostname == c.hostname)
  IO.println s!"{size}: {family.size} gateways, {real.size} in the export, same settings: {same && pairs.size == family.size && real.size == family.size}, \
    same keys up to renaming: {bijective} ({keys.length} keys), devices left out have no IPsec: {others.all (·.ipsecPeerConfigs.isEmpty)}"

#eval do
  for (n, S, L) in [("1x1", 1, 1), ("2x1", 2, 1), ("2x2", 2, 2), ("4x4", 4, 4), ("8x8", 8, 8), ("16x16", 16, 16)] do
    validate n S L
