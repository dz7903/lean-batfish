import experiments.fattree.runs.trial.Vc20
import experiments.fattree.runs.trial.Checks

/-! # The server subnet of `edge2_0`: the special links, the origination, the conclusion -/

namespace FatTree.Tenants.K4.Sol
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Smt Std.WP

set_option maxHeartbeats 1000000 in
theorem spec113_20 (s : Bgp.Session) (hs : Sess113 s) (x : Route) (_hn : x.network = dest20.d)
    (hpre : PB dest20 (.core 1) x) :
    Triple (transfer snapshot.configs[11]! snapshot.configs[3]! s x) True
      (fun o => ∀ z, o = some z → PR dest20 (dest20.role 3) z) (fun _ => True) := by
  have hr : dest20.role 3 = Role.down 1 := by decide
  rw [hr]
  obtain ⟨h1, h2, h3, h4, h5, h7, h8⟩ := hs
  have h6 : s.localAs = 4200001101 := congrArg ImportInfo.localAs h3
  have h9 : s.remoteIp = ⟨1681915918⟩ := congrArg ImportInfo.remoteIp h3
  have h10 : s.isEbgp = true := congrArg ImportInfo.isEbgp h3
  have hf1 : s.forPolicy = { localAs := 4200001101, remoteAs := 4200100003, localIp := ⟨1681915919⟩, remoteIp := ⟨1681915918⟩, isEbgp := true } := by
    simp [Bgp.Session.forPolicy, h6, h7, h8, h9, h10]
  have hf2 : s.reverse.forPolicy = { localAs := 4200100003, remoteAs := 4200001101, localIp := ⟨1681915918⟩, remoteIp := ⟨1681915919⟩, isEbgp := true } := by
    simp [Bgp.Session.forPolicy, Bgp.Session.reverse, h6, h7, h8, h9, h10]
  simp only [PB, Learned, dest20, NotIn, tenOk, Exportable, down, Bgp.noAdvertise, Bgp.noExport] at hpre
  obtain ⟨⟨a, hb, hg, hrest⟩, a2, hb2, hca⟩ := hpre
  rw [hb] at hb2; cases hb2
  rcases x with ⟨net, nh, proto, adm, met, tag, nr, nf, rec, spl, bgp, omt, ospf, gen, ia⟩
  simp only at hb hg
  subst hb hg
  simp only [transfer, Bgp.exportRoute, Bgp.importRoute, LeanBatfish.Staged.preExport_eq,
    LeanBatfish.Staged.postExport_eq, h1, h2, h4, h5, h6, h9, h10, Bgp.policyContext, hf1, hf2,
    Bool.not_true, Bool.false_and, ↓reduceIte]
  route_vc [eval_acl_pair, Option.get!_some, preExportI, postExportI, preOk, preRoute,
    LeanBatfish.Staged.reflectedI, PB, PR, Learned, dest20, tenOk, noTen, NonBgp, down, Exportable,
    NotIn, Bgp.noAdvertise, Bgp.noExport]

set_option maxHeartbeats 1000000 in
theorem spec28_20 (s : Bgp.Session) (hs : Sess28 s) (x : Route) (_hn : x.network = dest20.d)
    (hpre : PB dest20 (dest20.role 2) x) :
    Triple (transfer snapshot.configs[2]! snapshot.configs[8]! s x) True
      (fun o => ∀ z, o = some z → PR dest20 (.core 0) z) (fun _ => True) := by
  have hr : dest20.role 2 = Role.down 0 := by decide
  rw [hr] at hpre
  obtain ⟨h1, h2, h3, h4, h5, h7, h8⟩ := hs
  have h6 : s.localAs = 4200100000 := congrArg ImportInfo.localAs h3
  have h9 : s.remoteIp = ⟨1681915913⟩ := congrArg ImportInfo.remoteIp h3
  have h10 : s.isEbgp = true := congrArg ImportInfo.isEbgp h3
  have hf1 : s.forPolicy = { localAs := 4200100000, remoteAs := 4200001100, localIp := ⟨1681915912⟩, remoteIp := ⟨1681915913⟩, isEbgp := true } := by
    simp [Bgp.Session.forPolicy, h6, h7, h8, h9, h10]
  have hf2 : s.reverse.forPolicy = { localAs := 4200001100, remoteAs := 4200100000, localIp := ⟨1681915913⟩, remoteIp := ⟨1681915912⟩, isEbgp := true } := by
    simp [Bgp.Session.forPolicy, Bgp.Session.reverse, h6, h7, h8, h9, h10]
  simp only [PB, Learned, dest20, NotIn, tenOk, Exportable, down, Bgp.noAdvertise, Bgp.noExport] at hpre
  obtain ⟨a, hb, hg, hrest⟩ := hpre
  rcases x with ⟨net, nh, proto, adm, met, tag, nr, nf, rec, spl, bgp, omt, ospf, gen, ia⟩
  simp only at hb hg
  subst hb hg
  simp only [transfer, Bgp.exportRoute, Bgp.importRoute, LeanBatfish.Staged.preExport_eq,
    LeanBatfish.Staged.postExport_eq, h1, h2, h4, h5, h6, h9, h10, Bgp.policyContext, hf1, hf2,
    Bool.not_true, Bool.false_and, ↓reduceIte]
  route_vc [eval_acl_pair, Option.get!_some, preExportI, postExportI, preOk, preRoute,
    LeanBatfish.Staged.reflectedI, PB, PR, Learned, dest20, tenOk, noTen, NonBgp, down, Exportable,
    NotIn, Bgp.noAdvertise, Bgp.noExport]

theorem orig_20 (p : BgpProcess) (x : Route) (hx : NonBgp x) (hn : x.network = dest20.d) :
    Triple (Bgp.redistribute snapshot.configs[dest20.origin]! p
      (NameMap.find? snapshot.configs[dest20.origin]!.routingPolicies
        "~BGP_REDISTRIBUTION_POLICY:default~").get! .redistribute x) True
      (fun o => ∃ z, o = some z ∧ PB dest20 .origin z) (fun _ => False) := by
  have hd : dest20.d = { addr := { bits := 167903232 }, len := 24 } := by decide
  have ho : dest20.origin = 16 := rfl
  rw [hd] at hn; rw [ho]
  obtain ⟨hb, hg, hpr⟩ := hx
  rcases x with ⟨net, nh, proto, adm, met, tag, nr, nf, rec, spl, bgp, omt, ospf, gen, ia⟩
  simp only at hb hg hn hpr
  subst hb hg hn hpr
  simp only [Bgp.redistribute, Route.isBgpRoute, Option.isSome_none, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  route_vc [Option.isSome_none, Bgp.redistribute, Bgp.fromMainRib, PB, dest20, noTen, Exportable,
    down, Bgp.noAdvertise, Bgp.noExport]

theorem facts_20a : ∀ l ∈ dest20.table.links, dest20.table.Vc l := by
  have h := vc20; unfold table20 at h; exact h

theorem facts_20 : Facts dest20 where
  vc := facts_20a
  spec := spec_of (D := dest20) bridge_ok sess_ok spec113_20 spec28_20
  orig := orig_of (D := dest20) bridge_ok (by rw [network_size]; decide) orig_20

theorem check_20 : dest20.check = true := by native_decide

theorem main_20 : network.system.EventuallyStable (FatTree.Quiet network) network.init
    (FatTree.Reach.Requirement network (FatTree.serverSubnet 2 0)) := by
  have hd : FatTree.serverSubnet 2 0 = dest20.d := rfl
  rw [hd]
  exact main (D := dest20) net_ok pol_ok bridge_ok check_20 facts_20

end FatTree.Tenants.K4.Sol
