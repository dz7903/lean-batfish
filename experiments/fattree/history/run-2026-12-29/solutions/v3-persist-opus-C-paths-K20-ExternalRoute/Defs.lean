import Crush.Frontend.Tactic
import experiments.fattree.spec.paths.k20.Model
import experiments.fattree.spec.Properties.External
import LeanBatfishLib.Smt.Reach

namespace FatTree.Paths.K20.Sol

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt LeanBatfish.Staged

def re1 : Regex := re% " 646[0-4][0-9]$"
def re2 : Regex := re% " 647[0-9][0-9]$"
def re3 : Regex := re% " (3356|1299)( |$)"
def re4 : Regex := re% " 6461( |$)"
def re5 : Regex := re% " 11537 "
def re6 : Regex := re% " 65301 65302( |$)"
def re7 : Regex := re% " 65200 [0-9]+$"
def re8 : Regex := re% " 65400 65400( |$)"

/-- The AS path is of class `t` and of no other. -/
def ClassOk (t : Nat) (r : Route) : Prop :=
  re1.find r.asPath.render = (t == 1) ∧ re2.find r.asPath.render = (t == 2) ∧
  re3.find r.asPath.render = (t == 3) ∧ re4.find r.asPath.render = (t == 4) ∧
  re5.find r.asPath.render = (t == 5) ∧ re6.find r.asPath.render = (t == 6) ∧
  re7.find r.asPath.render = (t == 7) ∧ re8.find r.asPath.render = (t == 8)

/-- Paths from the WAN: 64500, then ASes outside the fabric. -/
def wanPath : Re := Re.path (.str "64500") (Re.lessThan 4200000000)
def corePath : Re := .concat (.concat (.str "42001") (Re.anyDigits 5)) (.concat (.str " ") wanPath)
def aggrPath : Re := .concat (.concat (.str "42000") (Re.anyDigits 5)) (.concat (.str " ") corePath)

def downC : Community := .standard (UInt32.ofNat (65000 * 65536 + 1))
def extC : Community := .standard (UInt32.ofNat (65003 * 65536 + 1))

def Common (t : Nat) (r : Route) : Prop :=
  r.isBgpRoute = true ∧ r.nonRouting = false ∧ r.communities.contains extC = true ∧
  r.communities.contains Bgp.noExport = false ∧ r.communities.contains Bgp.noAdvertise = false ∧
  ClassOk t r

/-- Interfaces: (tier, class). -/
def I : Nat × Nat → Route → Prop
  | (2, t), r => Common t r ∧ r.communities.contains downC = false ∧ InRe r.asPath.render wanPath.lang
  | (1, t), r => Common t r ∧ r.communities.contains downC = true ∧ InRe r.asPath.render corePath.lang
  | (_, t), r => Common t r ∧ r.communities.contains downC = true ∧ InRe r.asPath.render aggrPath.lang

def M (t : Nat) (r : Route) : Prop :=
  r.isBgpRoute = true ∧ r.nonRouting = false ∧
  (Prefix.make (.ofOctets 10 0 0 0) ⟨8, by decide⟩).containsPrefix r.network = false ∧
  (Prefix.make (.ofOctets 172 16 0 0) ⟨12, by decide⟩).containsPrefix r.network = false ∧
  (Prefix.make (.ofOctets 100 64 0 0) ⟨10, by decide⟩).containsPrefix r.network = false ∧
  (Prefix.make (.ofOctets 198 18 0 0) ⟨15, by decide⟩).containsPrefix r.network = false ∧
  r.communities.contains downC = false ∧ r.communities.contains extC = false ∧
  r.communities.contains Bgp.noExport = false ∧ r.communities.contains Bgp.noAdvertise = false ∧
  ClassOk t r ∧ InRe r.asPath.render wanPath.lang

def N := network

def tierOf (i : Nat) : Nat :=
  (tier (N.routers[i]!).config.hostname).getD 3

def samplePath : Nat → List Nat
  | 1 => [64500, 64610] | 2 => [64500, 64710] | 3 => [64500, 3356, 100] | 4 => [64500, 6461, 100]
  | 5 => [64500, 11537, 100] | 6 => [64500, 65301, 65302, 100] | 7 => [64500, 65200, 100]
  | _ => [64500, 65400, 65400, 100]

def pfx : Prefix := .make (.ofOctets 8 8 8 0) ⟨24, by decide⟩

def coreRoute (t : Nat) (i : Nat) : Option Route :=
  let r := N.routers[i]!
  r.externalPeers.toList.findSome? fun (ip, s) =>
    match Bgp.importRoute r.config s (announcement ip pfx ((samplePath t).map AsSet.single).toArray {} 0 .igp) with
    | .ok o => o | _ => none

/-- Which routers a sample route of class `t` reaches, going down. -/
def held (t : Nat) : Array (Option Route) := Id.run do
  let mut h : Array (Option Route) := (Array.range N.size).map fun i => if tierOf i == 2 then coreRoute t i else none
  for tier in [1, 0] do
    for i in [0:N.size] do
      if tierOf i == tier then
        let r := N.routers[i]!
        for l in r.bgpLinks do
          if h[i]!.isNone && tierOf l.sender == tier + 1 then
            if let some x := h[l.sender]! then
              if let .ok (some z) := LeanBatfish.Smt.transfer (N.routers[l.sender]!).config r.config l.session x then
                h := h.set! i (some z)
  return h

/-- For each class, the down links that carry the sample. -/
def downLinks : Array (Array (Array Nat)) :=
  (Array.range 9).map fun t => Id.run do
    let h := held t
    let mut acc : Array (Array Nat) := Array.replicate N.size #[]
    for i in [0:N.size] do
      let r := N.routers[i]!
      for l in r.bgpLinks do
        if tierOf l.sender == tierOf i + 1 then
          if let some x := h[l.sender]! then
            if let .ok (some _) := LeanBatfish.Smt.transfer (N.routers[l.sender]!).config r.config l.session x then
              acc := acc.modify i (·.push l.sender)
    return acc

def spec : ReachSpec (Nat × Nat) Nat where
  snapshot := snapshot
  cases := [1, 2, 3, 4, 5, 6, 7, 8]
  itf t i := (tierOf i, t)
  I := I
  M := M
  delivers t u v := (downLinks[t]![v]!).contains u
  roots i := tierOf i == 2

def table : LinkTable (ReachLabel (Nat × Nat) Nat) := spec.table network

end FatTree.Paths.K20.Sol
