import LeanBatfish.Semantics.SecurityLevels

/-!
# The company's network

The company has 1000 sites and 1000 security levels. Each site has one inner network at each level, behind an
inner gateway (`i2-1`: site 2, level 1), and one outer gateway (`o2`). An inner gateway has an IPsec
tunnel to each of ten other inner gateways, which `links.txt` lists, with a pre-shared key for the pair; an
outer gateway has one to every other outer gateway.

`configs` is the IPsec part of the gateways' configurations as Batfish reads it. What the property does not
read (interfaces, routes) is left out, and so are the devices without IPsec.
-/

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- The number of sites. -/
def sites : Nat := 1000

/-- The number of security levels. -/
def levels : Nat := 1000

/-- The sites and the levels are numbered from 1. -/
def numbers (n : Nat) : List Nat := (List.range n).map (· + 1)

/-! ## The connections -/

/-- The file `links.txt`: one line for each inner gateway, first those of site 1 by level, then those of
site 2, and so on. A line lists the gateway's peers as `<site>-<level>`, in the order of its tunnels. -/
def linksText : String := include_str "links.txt"

/-- The peers of every inner gateway, by the line's number, from 0. -/
def links : Array (List (Nat × Nat)) :=
  ((linksText.trimAsciiEnd.toString.splitOn "\n").map fun line => (line.splitOn " ").map fun peer =>
    match peer.splitOn "-" with
    | [s, l] => (s.toNat!, l.toNat!)
    | _ => (0, 0)).toArray

/-- The peers of the inner gateway of level `l` at site `s`: each one's site and level. -/
def peersOf (s l : Nat) : List (Nat × Nat) := links[(s - 1) * levels + (l - 1)]!

/-! ## The gateways -/

/-- What a gateway knows of a peer. -/
structure Peer where
  hostname : String
  address : Ip
  /-- The hash of the key they share. -/
  key : String

/-- What a gateway uses for all its tunnels: the name of its IPsec profile and the proposal. -/
structure Profile where
  name : String
  transformSet : String
  esp : IpsecPhase2Proposal

def ike : IkePhase1Proposal where
  name := "10"
  authenticationMethod := some "PRE_SHARED_KEYS"
  diffieHellmanGroup := some "GROUP14"
  encryptionAlgorithm := some "AES_256_CBC"
  hashingAlgorithm := some "SHA1"
  lifetimeSeconds := some 28800

def uplink : String := "GigabitEthernet0/0"

def preSharedKey (peer : Peer) : IkePhase1Key where
  keyType := "PRE_SHARED_KEY_UNENCRYPTED"
  keyHash := some peer.key
  remoteIdentity := some (.wildcard ⟨peer.address, 0⟩)
  localInterface := uplink

def ikePolicy (peer : Peer) : IkePhase1Policy where
  name := "TO-" ++ peer.hostname
  ikePhase1Key := some (preSharedKey peer)
  ikePhase1Proposals := #[ike.name]
  remoteIdentity := some (.wildcard ⟨peer.address, 0⟩)
  localInterface := uplink

/-- `interface Tunnel<n>`, from `address` to `peer`. -/
def tunnel (profile : Profile) (address : Ip) (n : Nat) (peer : Peer) : IpsecPeerConfig where
  kind := .static (some peer.address) (some ("TO-" ++ peer.hostname))
  localAddress := address
  sourceInterface := uplink
  tunnelInterface := some s!"Tunnel{n}"
  ipsecPolicy := some profile.name
  policyAccessList := none

/-- The IPsec configuration of a gateway with a tunnel to each of `peers`, given with the number of
the tunnel's interface. -/
def gateway (hostname : String) (address : Ip) (profile : Profile) (peers : List (Nat × Peer)) :
    Configuration :=
  { (default : Configuration) with
    hostname
    ikePhase1Keys := (peers.map fun (_, p) => ("KEYRING-" ++ p.hostname, preSharedKey p)).toArray
    ikePhase1Policies := (peers.map fun (_, p) => ("TO-" ++ p.hostname, ikePolicy p)).toArray
    ikePhase1Proposals := #[(ike.name, ike)]
    ipsecPeerConfigs := (peers.map fun (n, p) => (s!"Tunnel{n}", tunnel profile address n p)).toArray
    ipsecPhase2Policies := #[(profile.name,
      { pfsKeyGroups := #["GROUP14"], proposals := #[profile.transformSet] })]
    ipsecPhase2Proposals := #[(profile.transformSet, profile.esp)] }

/-! ## The inner gateways -/

def innerName (s l : Nat) : String := s!"i{s}-{l}"

/-- The address of the inner gateway of level `l` at site `s`: every inner gateway has four addresses, from
`100.64.0.0` on. -/
def innerAddress (s l : Nat) : Ip :=
  ⟨.ofNat (100 * 2 ^ 24 + 64 * 2 ^ 16 + 4 * ((s - 1) * levels + (l - 1)) + 1)⟩

/-- The key of the tunnel between the inner gateways `(s, l)` and `(t, m)`: the names of both, first the one
of the lower site or, at one site, of the lower level. -/
def innerKey (s l t m : Nat) : String :=
  if s < t ∨ s = t ∧ l < m then s!"{innerName s l}_{innerName t m}" else s!"{innerName t m}_{innerName s l}"

def innerProfile : Profile where
  name := "INNER-VPN"
  transformSet := "AES256-SHA256"
  esp := { authenticationAlgorithm := some "HMAC_SHA_256_128", encryptionAlgorithm := some "AES_256_CBC"
           ipsecEncapsulationMode := "TUNNEL", protocols := #["ESP"] }

/-- The inner gateway of level `l` at site `s`. Its tunnels are numbered from 1. -/
def innerGateway (s l : Nat) : Configuration :=
  gateway (innerName s l) (innerAddress s l) innerProfile <| (peersOf s l).zipIdx.map fun ((t, m), n) =>
    (n + 1, { hostname := innerName t m, address := innerAddress t m, key := innerKey s l t m })

/-! ## The outer gateways -/

def outerName (s : Nat) : String := s!"o{s}"

/-- The address of the outer gateway of site `s`: `203.0.0.0 + 4 s + 1`. -/
def outerAddress (s : Nat) : Ip := ⟨.ofNat (203 * 2 ^ 24 + 4 * s + 1)⟩

def outerProfile : Profile where
  name := "OUTER-VPN"
  transformSet := "AES128-SHA"
  esp := { authenticationAlgorithm := some "HMAC_SHA1_96", encryptionAlgorithm := some "AES_128_CBC"
           ipsecEncapsulationMode := "TUNNEL", protocols := #["ESP"] }

/-- The outer gateway of site `s`. -/
def outerGateway (s : Nat) : Configuration :=
  gateway (outerName s) (outerAddress s) outerProfile <| ((numbers sites).filter (· ≠ s)).map fun t =>
    (t, { hostname := outerName t, address := outerAddress t, key := s!"outer-{min s t}-{max s t}" })

/-! ## The network -/

/-- The gateways' configurations. -/
def configs : Array Configuration :=
  ((numbers sites).flatMap fun s => outerGateway s :: (numbers levels).map (innerGateway s)).toArray

/-- The inner networks: the inner gateway of each, its site and its security level. -/
def innerNetworks : List (InnerNetwork Nat Nat) :=
  (numbers sites).flatMap fun s => (numbers levels).map fun l =>
    { gateway := innerName s l, site := s, level := l }

end Company
