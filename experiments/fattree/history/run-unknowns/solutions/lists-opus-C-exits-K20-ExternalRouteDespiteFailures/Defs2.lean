import experiments.fattree.runs.trial.Base

/-!
# Definitions for the WAN imports

The import policies of the cores' WAN sessions come in three residual programs (`wanT1`,
`wanT2`, `wanT3`, checked against every core by computation); the SMT solver proves the
verification condition of each, for any session data: an announcement for the tenants of `bs`
whose path holds no AS of the fabric is accepted, with the next hop it came with, and gives a
route in the core's interface.
-/

namespace FatTree.Exits.K20.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Staged LeanBatfish.Policy Std.WP

set_option maxRecDepth 100000
attribute [local irreducible] FatTree.Exits.K20.network FatTree.Exits.K20.snapshot

/-- The AS numbers of the aggregation routers. -/
def aggrASes : List Nat := [4200000100, 4200000101, 4200000102, 4200000103, 4200000104, 4200000105, 4200000106, 4200000107, 4200000108, 4200000109, 4200001100, 4200001101, 4200001102, 4200001103, 4200001104, 4200001105, 4200001106, 4200001107, 4200001108, 4200001109, 4200002100, 4200002101, 4200002102, 4200002103, 4200002104, 4200002105, 4200002106, 4200002107, 4200002108, 4200002109, 4200003100, 4200003101, 4200003102, 4200003103, 4200003104, 4200003105, 4200003106, 4200003107, 4200003108, 4200003109, 4200004100, 4200004101, 4200004102, 4200004103, 4200004104, 4200004105, 4200004106, 4200004107, 4200004108, 4200004109, 4200005100, 4200005101, 4200005102, 4200005103, 4200005104, 4200005105, 4200005106, 4200005107, 4200005108, 4200005109, 4200006100, 4200006101, 4200006102, 4200006103, 4200006104, 4200006105, 4200006106, 4200006107, 4200006108, 4200006109, 4200007100, 4200007101, 4200007102, 4200007103, 4200007104, 4200007105, 4200007106, 4200007107, 4200007108, 4200007109, 4200008100, 4200008101, 4200008102, 4200008103, 4200008104, 4200008105, 4200008106, 4200008107, 4200008108, 4200008109, 4200009100, 4200009101, 4200009102, 4200009103, 4200009104, 4200009105, 4200009106, 4200009107, 4200009108, 4200009109, 4200010100, 4200010101, 4200010102, 4200010103, 4200010104, 4200010105, 4200010106, 4200010107, 4200010108, 4200010109, 4200011100, 4200011101, 4200011102, 4200011103, 4200011104, 4200011105, 4200011106, 4200011107, 4200011108, 4200011109, 4200012100, 4200012101, 4200012102, 4200012103, 4200012104, 4200012105, 4200012106, 4200012107, 4200012108, 4200012109, 4200013100, 4200013101, 4200013102, 4200013103, 4200013104, 4200013105, 4200013106, 4200013107, 4200013108, 4200013109, 4200014100, 4200014101, 4200014102, 4200014103, 4200014104, 4200014105, 4200014106, 4200014107, 4200014108, 4200014109, 4200015100, 4200015101, 4200015102, 4200015103, 4200015104, 4200015105, 4200015106, 4200015107, 4200015108, 4200015109, 4200016100, 4200016101, 4200016102, 4200016103, 4200016104, 4200016105, 4200016106, 4200016107, 4200016108, 4200016109, 4200017100, 4200017101, 4200017102, 4200017103, 4200017104, 4200017105, 4200017106, 4200017107, 4200017108, 4200017109, 4200018100, 4200018101, 4200018102, 4200018103, 4200018104, 4200018105, 4200018106, 4200018107, 4200018108, 4200018109, 4200019100, 4200019101, 4200019102, 4200019103, 4200019104, 4200019105, 4200019106, 4200019107, 4200019108, 4200019109]

/-- The tenants of an announcement or a route: `bs t` for tenant `t`. -/
def TenL (bs : Nat → Bool) (a : BgpAttrs) : Prop :=
  a.communities.contains (cTen 1) = bs 1 ∧ a.communities.contains (cTen 2) = bs 2 ∧
  a.communities.contains (cTen 3) = bs 3 ∧ a.communities.contains (cTen 4) = bs 4 ∧
  a.communities.contains (cTen 5) = bs 5 ∧ a.communities.contains (cTen 6) = bs 6 ∧
  a.communities.contains (cTen 7) = bs 7 ∧ a.communities.contains (cTen 8) = bs 8

/-- A core's route: `CoreA`, and no aggregation router's AS on its path. -/
def CoreN (a : BgpAttrs) : Prop := CoreA a ∧ ∀ e ∈ aggrASes, Bgp.AsPath.containsAs a.asPath e = false

/-- An announcement a core with AS `las` may import from the WAN. -/
def MenuA (bs : Nat → Bool) (las : Nat) (a : BgpAttrs) : Prop :=
  a.communities.contains (.standard 4260036609) = false ∧
  a.communities.contains (.standard 4259840001) = false ∧
  a.communities.contains Bgp.noAdvertise = false ∧ a.communities.contains Bgp.noExport = false ∧
  (∀ e ∈ edgeASes, Bgp.AsPath.containsAs a.asPath e = false) ∧
  (∀ e ∈ aggrASes, Bgp.AsPath.containsAs a.asPath e = false) ∧
  Bgp.AsPath.containsAs a.asPath las = false ∧ TenL bs a

def fabricList : RouteFilterList :=
  { name := "FABRIC",
    lines :=
      #[{ action := LineAction.permit, ipWildcard := { ip := { bits := 167772160 }, wildcardMask := 16777215 },
          lengthRange := { lo := 8, hi := 32 } },
        { action := LineAction.permit, ipWildcard := { ip := { bits := 2886729728 }, wildcardMask := 1048575 },
          lengthRange := { lo := 12, hi := 32 } },
        { action := LineAction.permit, ipWildcard := { ip := { bits := 1681915904 }, wildcardMask := 4194303 },
          lengthRange := { lo := 10, hi := 32 } },
        { action := LineAction.permit, ipWildcard := { ip := { bits := 3323068416 }, wildcardMask := 131071 },
          lengthRange := { lo := 15, hi := 32 } }] }

def wanT1 : Tree Bool :=
  Tree.ite (Cond.comm false CSet.input
      ((CTest.has (Community.standard 4259840001)).or ((CTest.has (Community.standard 4260036609)).or CTest.ff)))
    (Tree.ret false)
    (Tree.ite (Cond.filterPermits fabricList) (Tree.ret false)
      (Tree.act (Act.setLocalPref 90) (Tree.act (Act.setMetric 10)
        (Tree.act (Act.setComm false (CSet.input.cons ((CSet.lit #[Community.standard 4260036609]).cons CSet.nil)).union)
          (Tree.ret true)))))

def wanT2 : Tree Bool :=
  Tree.ite (Cond.filterPermits fabricList) (Tree.ret false)
    (Tree.ite (Cond.comm false CSet.input
        ((CTest.has (Community.standard 4259840001)).or ((CTest.has (Community.standard 4260036609)).or CTest.ff)))
      (Tree.ret false)
      (Tree.act (Act.setLocalPref 80)
        (Tree.act (Act.setComm false (CSet.input.cons ((CSet.lit #[Community.standard 4260036609]).cons CSet.nil)).union)
          (Tree.ret true))))

def wanT3 : Tree Bool :=
  Tree.ite (Cond.filterPermits fabricList) (Tree.ret false)
    (Tree.ite (Cond.comm false CSet.input
        ((CTest.has (Community.standard 4259840001)).or ((CTest.has (Community.standard 4260036609)).or CTest.ff)))
      (Tree.ret false)
      (Tree.ite (Cond.comm false CSet.input
          ((CTest.has (Community.standard 4266393601)).or ((CTest.has (Community.standard 4266393602)).or
            ((CTest.has (Community.standard 4266393603)).or ((CTest.has (Community.standard 4266393604)).or
              ((CTest.has (Community.standard 4266393605)).or ((CTest.has (Community.standard 4266393606)).or
                ((CTest.has (Community.standard 4266393607)).or ((CTest.has (Community.standard 4266393608)).or
                  CTest.ff)))))))))
        (Tree.act (Act.setLocalPref 80)
          (Tree.act (Act.setComm false (CSet.input.cons ((CSet.lit #[Community.standard 4260036609]).cons CSet.nil)).union)
            (Tree.ret true)))
        (Tree.ret false)))

/-- The postcondition of a WAN import: the route is in the core's interface, and some route
gets through, with the announcement's next hop. -/
def WanPost (bs : Nat → Bool) (ip : Ip) (o : Option Route) : Prop :=
  (∀ z, o = some z → Rt (fun a => CoreN a ∧ TenL bs a) z) ∧ ∃ z, o = some z ∧ z.nextHop = .ip ip

end FatTree.Exits.K20.Trial
