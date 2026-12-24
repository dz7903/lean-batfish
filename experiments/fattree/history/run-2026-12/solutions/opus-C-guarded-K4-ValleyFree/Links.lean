import experiments.fattree.runs.trial.Iface

/-! # The verification conditions of the links, by the SMT solver -/

namespace FatTree.Guarded.K4.VF
open LeanBatfish LeanBatfish.Model LeanBatfish.Staged

link_classes links_vc : table unfolding [Pre, Post, Err, P, P₀, down, Route.asPath,
  Route.communities, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
  Option.isSome_some, Option.isSome_none, Option.isNone_some, Option.isNone_none,
  NextHop.ip.injEq, Ip.mk.injEq]

end FatTree.Guarded.K4.VF
