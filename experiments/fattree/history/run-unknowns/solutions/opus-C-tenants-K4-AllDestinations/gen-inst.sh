#!/bin/bash
# gen-inst.sh p x : the instance of the CB-graph proof for the server subnet of edge<p>_<x>.
p=$1; x=$2; n=$p$x
idx=$((12+2*p+x)); addr=$((167772160+p*65536+x*256))
if [ $p = 1 ]; then r3="Role.up 1"; r2="Role.up 0"; else r3="Role.down 1"; r2="Role.down 0"; fi
cat <<EOT
import experiments.fattree.runs.trial.Vc$n
import experiments.fattree.runs.trial.Checks

/-! # The server subnet of \`edge${p}_${x}\`: the special links, the origination, the conclusion -/

namespace FatTree.Tenants.K4.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

set_option maxHeartbeats 1000000 in
theorem spec113_$n (s : Bgp.Session) (hs : Sess113 s) (x : Route) (_hn : x.network = dest$n.d)
    (hpre : PB dest$n (.core 1) x) :
    Triple (transfer snapshot.configs[11]! snapshot.configs[3]! s x) True
      (fun o => ∀ z, o = some z → PR dest$n (dest$n.role 3) z) (fun _ => True) := by
  have hr : dest$n.role 3 = $r3 := by decide
  rw [hr]
  obtain ⟨h1, h2, h3, h4, h5, h7, h8⟩ := hs
  have h6 : s.localAs = 4200001101 := congrArg ImportInfo.localAs h3
  have h9 : s.remoteIp = ⟨1681915918⟩ := congrArg ImportInfo.remoteIp h3
  have h10 : s.isEbgp = true := congrArg ImportInfo.isEbgp h3
  have hf1 : s.forPolicy = { localAs := 4200001101, remoteAs := 4200100003, localIp := ⟨1681915919⟩, remoteIp := ⟨1681915918⟩, isEbgp := true } := by
    simp [Bgp.Session.forPolicy, h6, h7, h8, h9, h10]
  have hf2 : s.reverse.forPolicy = { localAs := 4200100003, remoteAs := 4200001101, localIp := ⟨1681915918⟩, remoteIp := ⟨1681915919⟩, isEbgp := true } := by
    simp [Bgp.Session.forPolicy, Bgp.Session.reverse, h6, h7, h8, h9, h10]
  simp only [PB, Learned, dest$n, NotIn, tenOk, Exportable, down, Bgp.noAdvertise, Bgp.noExport] at hpre
  obtain ⟨⟨a, hb, hg, hrest⟩, a2, hb2, hca⟩ := hpre
  rw [hb] at hb2; cases hb2
  rcases x with ⟨net, nh, proto, adm, met, tag, nr, nf, rec, spl, bgp, omt, ospf, gen, ia⟩
  simp only at hb hg
  subst hb hg
  simp only [transfer, Bgp.exportRoute, Bgp.importRoute, LeanBatfish.Staged.preExport_eq,
    LeanBatfish.Staged.postExport_eq, h1, h2, h4, h5, h6, h9, h10, Bgp.policyContext, hf1, hf2,
    Bool.not_true, Bool.false_and, ↓reduceIte]
  route_vc [eval_acl_pair, Option.get!_some, preExportI, postExportI, preOk, preRoute,
    LeanBatfish.Staged.reflectedI, PB, PR, Learned, dest$n, tenOk, noTen, NonBgp, down, Exportable,
    NotIn, Bgp.noAdvertise, Bgp.noExport]

set_option maxHeartbeats 1000000 in
theorem spec28_$n (s : Bgp.Session) (hs : Sess28 s) (x : Route) (_hn : x.network = dest$n.d)
    (hpre : PB dest$n (dest$n.role 2) x) :
    Triple (transfer snapshot.configs[2]! snapshot.configs[8]! s x) True
      (fun o => ∀ z, o = some z → PR dest$n (.core 0) z) (fun _ => True) := by
  have hr : dest$n.role 2 = $r2 := by decide
  rw [hr] at hpre
  obtain ⟨h1, h2, h3, h4, h5, h7, h8⟩ := hs
  have h6 : s.localAs = 4200100000 := congrArg ImportInfo.localAs h3
  have h9 : s.remoteIp = ⟨1681915913⟩ := congrArg ImportInfo.remoteIp h3
  have h10 : s.isEbgp = true := congrArg ImportInfo.isEbgp h3
  have hf1 : s.forPolicy = { localAs := 4200100000, remoteAs := 4200001100, localIp := ⟨1681915912⟩, remoteIp := ⟨1681915913⟩, isEbgp := true } := by
    simp [Bgp.Session.forPolicy, h6, h7, h8, h9, h10]
  have hf2 : s.reverse.forPolicy = { localAs := 4200001100, remoteAs := 4200100000, localIp := ⟨1681915913⟩, remoteIp := ⟨1681915912⟩, isEbgp := true } := by
    simp [Bgp.Session.forPolicy, Bgp.Session.reverse, h6, h7, h8, h9, h10]
  simp only [PB, Learned, dest$n, NotIn, tenOk, Exportable, down, Bgp.noAdvertise, Bgp.noExport] at hpre
  obtain ⟨a, hb, hg, hrest⟩ := hpre
  rcases x with ⟨net, nh, proto, adm, met, tag, nr, nf, rec, spl, bgp, omt, ospf, gen, ia⟩
  simp only at hb hg
  subst hb hg
  simp only [transfer, Bgp.exportRoute, Bgp.importRoute, LeanBatfish.Staged.preExport_eq,
    LeanBatfish.Staged.postExport_eq, h1, h2, h4, h5, h6, h9, h10, Bgp.policyContext, hf1, hf2,
    Bool.not_true, Bool.false_and, ↓reduceIte]
  route_vc [eval_acl_pair, Option.get!_some, preExportI, postExportI, preOk, preRoute,
    LeanBatfish.Staged.reflectedI, PB, PR, Learned, dest$n, tenOk, noTen, NonBgp, down, Exportable,
    NotIn, Bgp.noAdvertise, Bgp.noExport]

theorem orig_$n (p : BgpProcess) (x : Route) (hx : NonBgp x) (hn : x.network = dest$n.d) :
    Triple (Bgp.redistribute snapshot.configs[dest$n.origin]! p
      (NameMap.find? snapshot.configs[dest$n.origin]!.routingPolicies
        "~BGP_REDISTRIBUTION_POLICY:default~").get! .redistribute x) True
      (fun o => ∃ z, o = some z ∧ PB dest$n .origin z) (fun _ => False) := by
  have hd : dest$n.d = { addr := { bits := $addr }, len := 24 } := by decide
  have ho : dest$n.origin = $idx := rfl
  rw [hd] at hn; rw [ho]
  obtain ⟨hb, hg, hpr⟩ := hx
  rcases x with ⟨net, nh, proto, adm, met, tag, nr, nf, rec, spl, bgp, omt, ospf, gen, ia⟩
  simp only at hb hg hn hpr
  subst hb hg hn hpr
  simp only [Bgp.redistribute, Route.isBgpRoute, Option.isSome_none, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  route_vc [Option.isSome_none, Bgp.redistribute, Bgp.fromMainRib, PB, dest$n, noTen, Exportable,
    down, Bgp.noAdvertise, Bgp.noExport]

theorem facts_${n}a : ∀ l ∈ dest$n.table.links, dest$n.table.Vc l := by
  have h := vc$n; unfold table$n at h; exact h

theorem facts_$n : Facts dest$n where
  vc := facts_${n}a
  spec := spec_of (D := dest$n) bridge_ok sess_ok spec113_$n spec28_$n
  orig := orig_of (D := dest$n) bridge_ok (by rw [network_size]; decide) orig_$n

theorem check_$n : dest$n.check = true := by native_decide

theorem main_$n : network.system.EventuallyStable (FatTree.Quiet network) network.init
    (FatTree.Reach.Requirement network (FatTree.serverSubnet $p $x)) := by
  have hd : FatTree.serverSubnet $p $x = dest$n.d := rfl
  rw [hd]
  exact main (D := dest$n) net_ok pol_ok bridge_ok check_$n facts_$n

end FatTree.Tenants.K4.Sol
EOT
