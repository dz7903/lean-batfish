import LeanBatfishLib.Methods.SecurityLevels
import Std.Data.String.ToNat

/-!
# Inner gateways for any number of sites and security levels

`gateway P nets a` is the IPsec configuration that `tools/ipsec_levels.py` gives the inner
gateway of inner network `a`, as Batfish reads it, when the network's inner networks are `nets`:
one tunnel, with its own IKE policy and key, to each inner gateway of the same level at another
site. The list `nets` is any list of inner networks with any sites and levels, and the plan `P`
gives the addresses, the keys and the algorithms.

`tunnels` proves that these gateways are joined level by level, whatever `nets` is, in every
network that contains them (`tunnels_all` says that every two of a level at different sites are); `grid_tunnels` is the case of `S` sites with `L` levels each. They
are proved for all sizes at once, without evaluating any network. `networks/ipsec-levels` and
`networks/ipsec-levels3` check that the gateways Batfish exports are exactly these.
-/

namespace Networks.IpsecLevels.Family

open LeanBatfish Ipsec

variable {Site Level : Type} [DecidableEq Site] [DecidableEq Level]

/-! ## The configuration of an inner gateway -/

/-- The tunnels between the gateways of `nets`: every two of the same level at different sites. -/
def tunnelsOf : List (InnerNetwork Site Level) →
    List (InnerNetwork Site Level × InnerNetwork Site Level)
  | [] => []
  | a :: nets => (nets.filter fun b => a.site ≠ b.site ∧ a.level = b.level).map (a, ·) ++ tunnelsOf nets

/-- The number of the tunnel between `a` and `b`, the same at both ends: 1 for the first. -/
def tunnelNumber (nets : List (InnerNetwork Site Level)) (a b : InnerNetwork Site Level) : Nat :=
  (tunnelsOf nets).findIdx (fun t => t = (a, b) ∨ t = (b, a)) + 1

/-- The inner networks that the gateway of `a` has a tunnel to, with the numbers of the tunnels. -/
def peersOf (nets : List (InnerNetwork Site Level)) (a : InnerNetwork Site Level) :
    List (InnerNetwork Site Level × Nat) :=
  (nets.filter fun b => a.site ≠ b.site ∧ a.level = b.level).map fun b => (b, tunnelNumber nets a b)

variable (P : Plan Site Level) (nets : List (InnerNetwork Site Level)) (a : InnerNetwork Site Level)

/-- The interface toward the site's outer gateway, where the tunnels start. -/
def uplink : String := "GigabitEthernet0/0"

/-- `pre-shared-key address <b's address> key <the pair's key>`. -/
def preSharedKey (b : InnerNetwork Site Level) : IkePhase1Key where
  keyType := "PRE_SHARED_KEY_UNENCRYPTED"
  keyHash := some (P.key a b)
  remoteIdentity := some (.wildcard ⟨P.address b, 0⟩)
  localInterface := uplink

/-- `crypto isakmp profile TO-<b's gateway>`. -/
def ikePolicy (b : InnerNetwork Site Level) : IkePhase1Policy where
  name := "TO-" ++ b.gateway
  ikePhase1Key := some (preSharedKey P a b)
  ikePhase1Proposals := #[P.ike.name]
  remoteIdentity := some (.wildcard ⟨P.address b, 0⟩)
  localInterface := uplink

/-- `interface Tunnel<n>`, toward the gateway of `b`. -/
def tunnel (b : InnerNetwork Site Level) (n : Nat) : IpsecPeerConfig where
  kind := .static (some (P.address b)) (some ("TO-" ++ b.gateway))
  localAddress := P.address a
  sourceInterface := uplink
  tunnelInterface := some s!"Tunnel{n}"
  ipsecPolicy := some "INNER-VPN"
  policyAccessList := none

/-- The IPsec configuration of the inner gateway of `a`. -/
def gateway : Configuration :=
  let peers := (peersOf nets a).toArray
  { (default : Configuration) with
    hostname := a.gateway
    ikePhase1Keys := peers.map fun (b, _) => ("KEYRING-" ++ b.gateway, preSharedKey P a b)
    ikePhase1Policies := peers.map fun (b, _) => ("TO-" ++ b.gateway, ikePolicy P a b)
    ikePhase1Proposals := #[(P.ike.name, P.ike)]
    ipsecPeerConfigs := peers.map fun (b, n) => (s!"Tunnel{n}", tunnel P a b n)
    ipsecPhase2Policies := #[("INNER-VPN", { pfsKeyGroups := #[P.pfs], proposals := #["AES256-SHA256"] })]
    ipsecPhase2Proposals := #[("AES256-SHA256", P.esp)] }

/-- The part of a configuration that `gateway` describes: its hostname and IPsec settings. -/
def ipsecPart (c : Configuration) : Configuration :=
  { (default : Configuration) with
    hostname := c.hostname
    ikePhase1Keys := c.ikePhase1Keys
    ikePhase1Policies := c.ikePhase1Policies
    ikePhase1Proposals := c.ikePhase1Proposals
    ipsecPeerConfigs := c.ipsecPeerConfigs
    ipsecPhase2Policies := c.ipsecPhase2Policies
    ipsecPhase2Proposals := c.ipsecPhase2Proposals }

/-- Whether two configurations have the same hostname and IPsec settings, compared as they
print: their IP spaces have no decidable equality. -/
def sameIpsec (c d : Configuration) : Bool :=
  c.hostname == d.hostname &&
  reprStr c.ikePhase1Keys == reprStr d.ikePhase1Keys &&
  reprStr c.ikePhase1Policies == reprStr d.ikePhase1Policies &&
  reprStr c.ikePhase1Proposals == reprStr d.ikePhase1Proposals &&
  reprStr c.ipsecPeerConfigs == reprStr d.ipsecPeerConfigs &&
  reprStr c.ipsecPhase2Policies == reprStr d.ipsecPhase2Policies &&
  reprStr c.ipsecPhase2Proposals == reprStr d.ipsecPhase2Proposals

/-! ## The plan of `tools/ipsec_levels.py` -/

/-- The hash Batfish exported of the key that the gateway of `a` has for the gateway of `b`. -/
def exportedKey (configs : Array Configuration) (a b : InnerNetwork Site Level) : String :=
  (do let c ← configs.find? fun (c : Configuration) => c.hostname == a.gateway
      let policy ← c.ikePhase1Policies.find? ("TO-" ++ b.gateway)
      (← policy.ikePhase1Key).keyHash).getD ""

/-- The plan that `tools/ipsec_levels.py` uses, with the inner gateways at `address`; the keys
are read from the export, since Batfish keeps only their hashes. -/
def planOf (configs : Array Configuration) (address : InnerNetwork Site Level → Ip) :
    Plan Site Level where
  address
  key := exportedKey configs
  ike := { name := "10", authenticationMethod := some "PRE_SHARED_KEYS"
           diffieHellmanGroup := some "GROUP14", encryptionAlgorithm := some "AES_256_CBC"
           hashingAlgorithm := some "SHA1", lifetimeSeconds := some 28800 }
  pfs := "GROUP14"
  esp := { authenticationAlgorithm := some "HMAC_SHA_256_128", encryptionAlgorithm := some "AES_256_CBC"
           ipsecEncapsulationMode := "TUNNEL", protocols := #["ESP"] }

/-! ## Any inner networks -/

variable {P nets a}

theorem mem_peersOf {b : InnerNetwork Site Level} (hb : b ∈ nets) (hsite : a.site ≠ b.site)
    (hlevel : a.level = b.level) : ∃ n, (b, n) ∈ peersOf nets a := by
  exact ⟨_, List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, by simpa using ⟨hsite, hlevel⟩⟩, rfl⟩⟩

/-- Looking up the IKE policy toward `b` finds it: the policies are named after the gateways. -/
theorem find_ikePolicy (hdistinct : ∀ b ∈ nets, ∀ c ∈ nets, b.gateway = c.gateway → b = c)
    {b : InnerNetwork Site Level} (hb : b ∈ nets) (hsite : a.site ≠ b.site)
    (hlevel : a.level = b.level) :
    (gateway P nets a).ikePhase1Policies.find? ("TO-" ++ b.gateway) = some (ikePolicy P a b) := by
  obtain ⟨n, hn⟩ := mem_peersOf hb hsite hlevel
  simp only [gateway, NameMap.find?, Array.find?_map, Option.map_map]
  have hs : ((peersOf nets a).toArray.find? ((fun q : String × IkePhase1Policy =>
      q.1 == "TO-" ++ b.gateway) ∘ fun (b, _) => ("TO-" ++ b.gateway, ikePolicy P a b))).isSome := by
    rw [Array.find?_isSome]
    exact ⟨(b, n), by simpa using hn, by simp⟩
  obtain ⟨⟨c, m⟩, hc⟩ := Option.isSome_iff_exists.mp hs
  have hname := Array.find?_some hc
  have hmem := Array.mem_of_find?_eq_some hc
  have hcn : c ∈ nets := by
    simp only [peersOf, List.mem_toArray, List.mem_map, List.mem_filter] at hmem
    obtain ⟨d, hd, he⟩ := hmem
    exact (Prod.mk.inj he).1 ▸ hd.1
  simp only [Function.comp, beq_iff_eq, String.append_right_inj] at hname
  obtain rfl := hdistinct c hcn b hb hname
  simp [hc]

/-- The gateway follows the plan. -/
theorem gateway_follows (hesp : P.esp.encrypts = true)
    (hdistinct : ∀ b ∈ nets, ∀ c ∈ nets, b.gateway = c.gateway → b = c) :
    P.Follows nets (gateway P nets a) a := by
  refine ⟨rfl, fun b hb hsite hlevel => ?_⟩
  obtain ⟨n, hn⟩ := mem_peersOf hb hsite hlevel
  refine ⟨(s!"Tunnel{n}", tunnel P a b n), Array.mem_map.mpr ⟨(b, n), by simpa using hn, rfl⟩,
    rfl, rfl, ⟨"TO-" ++ b.gateway, by simp [IpsecPeerConfig.policyToward?, tunnel], ikePolicy P a b,
      find_ikePolicy hdistinct hb hsite hlevel, ⟨_, rfl, rfl, rfl⟩,
      P.ike.name, by simp [ikePolicy], ?_⟩,
    ⟨"INNER-VPN", rfl, _, by simp [gateway, NameMap.find?]; rfl, by simp, ?_, ?_⟩⟩
  · simp [gateway, NameMap.find?]
  · exact ⟨"AES256-SHA256", by simp, by simp [gateway, NameMap.find?]⟩
  · intro m hm q hq
    simp only [List.mem_toArray, List.mem_singleton] at hm
    subst hm
    simp [gateway, NameMap.find?] at hq
    exact hq ▸ hesp

/-- Take any list of inner networks, tagged
with any sites and levels, whose gateways are different devices; and any plan with one key for
each pair of them and an IPsec proposal that encrypts. In every network whose inner gateways have
the IPsec configuration of `gateway`, every two inner gateways of the same level at different sites
have a tunnel set up. -/
theorem tunnels_all {configs : Array Configuration} (hesp : P.esp.encrypts = true)
    (hkey : ∀ b ∈ nets, ∀ c ∈ nets, P.key b c = P.key c b)
    (hdistinct : ∀ b ∈ nets, ∀ c ∈ nets, b.gateway = c.gateway → b = c)
    (hconfigs : ∀ b ∈ nets, ∃ c ∈ configs, ipsecPart c = gateway P nets b) :
    ∀ a ∈ nets, ∀ b ∈ nets, a.site ≠ b.site → a.level = b.level →
      TunnelSetup configs a.gateway b.gateway := by
  refine tunnelSetup_of_follows P
    (fun b hb c hc hsite _ => ⟨fun h => hsite (hdistinct b hb c hc h ▸ rfl), hkey b hb c hc⟩)
    fun b hb => ?_
  obtain ⟨c, hc, hcb⟩ := hconfigs b hb
  refine ⟨c, hc, ?_⟩
  -- Following the plan only depends on the IPsec part.
  obtain ⟨hname, h⟩ := hcb ▸ gateway_follows (P := P) hesp hdistinct
  refine ⟨hname, fun d hd hsite hlevel => ?_⟩
  obtain ⟨np, hnp, h1, h2, h3⟩ := h d hd hsite hlevel
  exact ⟨np, hnp, h1, h2, h3.phase1, h3.phase2⟩

/-- **Any number of sites, levels and inner networks.** With the same assumptions, and
every level at two sites or more, the inner gateways are joined level by level. -/
theorem tunnels {configs : Array Configuration} (hshared : LevelsShared nets) (hesp : P.esp.encrypts = true)
    (hkey : ∀ b ∈ nets, ∀ c ∈ nets, P.key b c = P.key c b)
    (hdistinct : ∀ b ∈ nets, ∀ c ∈ nets, b.gateway = c.gateway → b = c)
    (hconfigs : ∀ b ∈ nets, ∃ c ∈ configs, ipsecPart c = gateway P nets b) :
    SameLevelTunnels configs nets :=
  hshared.sameLevelTunnels (tunnels_all hesp hkey hdistinct hconfigs)

/-! ## `S` sites with `L` levels each -/

/-- The inner gateway of level `l` at site `s`. -/
def gridGateway (s l : Nat) : String := s!"i{s}-{l}"

/-- One inner network for each of `S` sites and `L` levels. -/
def grid (S L : Nat) : List (InnerNetwork (Fin S) (Fin L)) :=
  (List.finRange S).flatMap fun (s : Fin S) => (List.finRange L).map fun (l : Fin L) =>
    { gateway := gridGateway s l, site := s, level := l }

theorem mem_grid {S L : Nat} {a : InnerNetwork (Fin S) (Fin L)} :
    a ∈ grid S L ↔ a.gateway = gridGateway a.site a.level := by
  obtain ⟨g, s, l⟩ := a
  simp [grid, eq_comm]

/-- Different sites or levels have different gateways. -/
theorem gridGateway_inj {s l s' l' : Nat} (h : gridGateway s l = gridGateway s' l') :
    s = s' ∧ l = l' := by
  have digits (n : Nat) : '-' ∉ n.repr.toList := fun hm => by
    have := Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (by omega) (by omega)
      (by simpa [Nat.repr] using hm)
    simp [Char.isDigit] at this
  have split : ∀ {x x' y y' : List Char}, '-' ∉ x → '-' ∉ x' → x ++ '-' :: y = x' ++ '-' :: y' →
      x = x' ∧ y = y' := by
    intro x
    induction x with
    | nil => intro x' y y' _ hx' h; cases x' <;> simp_all
    | cons c x ih =>
      intro x' y y' hx hx' h
      cases x' with
      | nil => simp_all
      | cons c' x' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨rfl, rfl⟩ := ih (by simp_all) (by simp_all) h
        exact ⟨rfl, rfl⟩
  have h := congrArg String.toList h
  simp only [gridGateway, toString, String.toList_append] at h
  obtain ⟨h1, h2⟩ := split (y := l.repr.toList) (y' := l'.repr.toList) (digits s) (digits s')
    (by simpa using h)
  exact ⟨Nat.repr_injective (String.toList_inj.mp h1), Nat.repr_injective (String.toList_inj.mp h2)⟩

theorem grid_distinct {S L : Nat} : ∀ b ∈ grid S L, ∀ c ∈ grid S L, b.gateway = c.gateway → b = c := by
  rintro ⟨g, s, l⟩ hb ⟨g', s', l'⟩ hc h
  have hb := mem_grid.mp hb
  have hc := mem_grid.mp hc
  simp only at hb hc h
  obtain ⟨h1, h2⟩ := gridGateway_inj (hb.symm.trans (h.trans hc))
  rw [h, Fin.ext h1, Fin.ext h2]

/-- **`S` sites and `L` levels.** At any two sites, the inner gateways of each level have a tunnel
set up, in every network whose inner gateways are configured by `gateway`. -/
theorem grid_tunnels (S L : Nat) (P : Plan (Fin S) (Fin L)) (hesp : P.esp.encrypts = true)
    (hkey : ∀ b c, P.key b c = P.key c b) {configs : Array Configuration}
    (hconfigs : ∀ b ∈ grid S L, ∃ c ∈ configs, ipsecPart c = gateway P (grid S L) b)
    {s t : Fin S} (hst : s ≠ t) (l : Fin L) :
    TunnelSetup configs (gridGateway s l) (gridGateway t l) :=
  tunnels_all hesp (fun b _ c _ => hkey b c) grid_distinct hconfigs
    ⟨gridGateway s l, s, l⟩ (mem_grid.mpr rfl) ⟨gridGateway t l, t, l⟩ (mem_grid.mpr rfl) hst rfl

/-- Such networks exist for all `S` and `L`: the inner gateways themselves are one. -/
theorem grid_exists (S L : Nat) (P : Plan (Fin S) (Fin L)) :
    ∀ b ∈ grid S L, ∃ c ∈ ((grid S L).map (gateway P (grid S L))).toArray,
      ipsecPart c = gateway P (grid S L) b :=
  fun b hb => ⟨_, by simpa using ⟨b, hb, rfl⟩, rfl⟩

end Networks.IpsecLevels.Family
