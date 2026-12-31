import LeanBatfish.Semantics.SecurityLevels

/-!
# The company's network

The company has any number of sites and security levels. Each site has one inner network at each
level, behind an inner gateway (`i2-1`: site 2, level 1), and one outer gateway (`o2`). An inner
gateway has an IPsec tunnel to the inner gateway of its level at every other site, with a
pre-shared key for the pair; an outer gateway has one to every other outer gateway.

`configs sites levels` is the IPsec part of the gateways' configurations as Batfish reads it, when
there are `sites` sites and `levels` levels, both numbered from 1. What the property does not read
(interfaces, routes) is left out, and so are the devices without IPsec.
-/

namespace Company

open LeanBatfish LeanBatfish.Ipsec

/-- The sites and the levels are numbered from 1. -/
def numbers (n : Nat) : List Nat := (List.range n).map (· + 1)

/-- The other sites, from the point of view of site `s`. -/
def otherSites (sites s : Nat) : List Nat := (numbers sites).filter (· ≠ s)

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

/-- The IKE proposal of a gateway, with its Diffie–Hellman group. -/
def ike (group : String) : IkePhase1Proposal where
  name := "10"
  authenticationMethod := some "PRE_SHARED_KEYS"
  diffieHellmanGroup := some group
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
  ikePhase1Proposals := #["10"]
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
the tunnel's interface; `group` is its Diffie–Hellman group in IKE. -/
def gateway (hostname : String) (address : Ip) (group : String) (profile : Profile) (peers : List (Nat × Peer)) :
    Configuration :=
  { (default : Configuration) with
    hostname
    ikePhase1Keys := (peers.map fun (_, p) => ("KEYRING-" ++ p.hostname, preSharedKey p)).toArray
    ikePhase1Policies := (peers.map fun (_, p) => ("TO-" ++ p.hostname, ikePolicy p)).toArray
    ikePhase1Proposals := #[("10", ike group)]
    ipsecPeerConfigs := (peers.map fun (n, p) => (s!"Tunnel{n}", tunnel profile address n p)).toArray
    ipsecPhase2Policies := #[(profile.name,
      { pfsKeyGroups := #["GROUP14"], proposals := #[profile.transformSet] })]
    ipsecPhase2Proposals := #[(profile.transformSet, profile.esp)] }

/-! ## The inner gateways -/

def innerName (s l : Nat) : String := s!"i{s}-{l}"

/-- The address of the inner gateway of level `l` at site `s`: `100.64.s.(4 l + 1)`. -/
def innerAddress (s l : Nat) : Ip := ⟨.ofNat (100 * 2 ^ 24 + 64 * 2 ^ 16 + 256 * s + 4 * l + 1)⟩

def innerProfile : Profile where
  name := "INNER-VPN"
  transformSet := "AES256-SHA256"
  esp := { authenticationAlgorithm := some "HMAC_SHA_256_128", encryptionAlgorithm := some "AES_256_CBC"
           ipsecEncapsulationMode := "TUNNEL", protocols := #["ESP"] }

/-- The Diffie–Hellman group of the inner gateway of level `l` at site `s`. -/
def innerGroup (s l : Nat) : String := if s = 3 ∧ l = 2 then "GROUP5" else "GROUP14"

/-- The inner gateway of level `l` at site `s`. -/
def innerGateway (sites s l : Nat) : Configuration :=
  gateway (innerName s l) (innerAddress s l) (innerGroup s l) innerProfile <| (otherSites sites s).map fun t =>
    (t, { hostname := innerName t l, address := innerAddress t l
          key := s!"level{l}-{min s t}-{max s t}" })

/-! ## The outer gateways -/

def outerName (s : Nat) : String := s!"o{s}"

/-- The address of the outer gateway of site `s`: `203.0.0.(4 s + 1)`. -/
def outerAddress (s : Nat) : Ip := ⟨.ofNat (203 * 2 ^ 24 + 4 * s + 1)⟩

def outerProfile : Profile where
  name := "OUTER-VPN"
  transformSet := "AES128-SHA"
  esp := { authenticationAlgorithm := some "HMAC_SHA1_96", encryptionAlgorithm := some "AES_128_CBC"
           ipsecEncapsulationMode := "TUNNEL", protocols := #["ESP"] }

/-- The outer gateway of site `s`. -/
def outerGateway (sites s : Nat) : Configuration :=
  gateway (outerName s) (outerAddress s) "GROUP14" outerProfile <| (otherSites sites s).map fun t =>
    (t, { hostname := outerName t, address := outerAddress t, key := s!"outer-{min s t}-{max s t}" })

/-! ## The network -/

/-- The gateways' configurations. -/
def configs (sites levels : Nat) : Array Configuration :=
  ((numbers sites).flatMap fun s =>
    outerGateway sites s :: (numbers levels).map (innerGateway sites s)).toArray

/-- The inner networks: the inner gateway of each, its site and its security level. -/
def innerNetworks (sites levels : Nat) : List (InnerNetwork Nat Nat) :=
  (numbers sites).flatMap fun s => (numbers levels).map fun l =>
    { gateway := innerName s l, site := s, level := l }

end Company
