import experiments.fattree.runs.trial.Links

/-!
# Every link's condition, by receiver and link index

`keepAll v j`: what link `j` of router `v` carries of a route of its sender's interface is
within `v`'s interface. Each case is one theorem of `Links` (a delivery condition implies the
other). Generated.
-/

namespace FatTree.Exits.K4.Trial

open LeanBatfish LeanBatfish.Model LeanBatfish.Smt Std.WP

/-- The sender of link `j` of router `v`. -/
def senderOf (v j : Nat) : Nat := network.routers[v]!.bgpLinks[j]!.sender

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem keepAll (b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : ∀ v j, v < 20 → j < (network.routers[v]!).bgpLinks.size →
    ∀ x, TierB (senderOf v j) b1 b2 b3 b4 b5 b6 b7 b8 x →
    Triple (transfer (cfg (senderOf v j)) (cfg v) (sess v j) x) True
      (fun o => ∀ z, o = some z → TierB v b1 b2 b3 b4 b5 b6 b7 b8 z) (fun _ => True) := by
  intro v j hv hj x hx
  match v, j with
  | 0, 0 =>
    have hs : senderOf 0 0 = 12 := by native_decide
    rw [hs] at hx ⊢
    exact keep_0_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 0, 1 =>
    have hs : senderOf 0 1 = 13 := by native_decide
    rw [hs] at hx ⊢
    exact keep_0_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 0, 2 =>
    have hs : senderOf 0 2 = 9 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_0_2 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 0, 3 =>
    have hs : senderOf 0 3 = 8 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_0_3 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 0, _ + 4 =>
    have : (network.routers[0]!).bgpLinks.size = 4 := by native_decide
    omega
  | 1, 0 =>
    have hs : senderOf 1 0 = 13 := by native_decide
    rw [hs] at hx ⊢
    exact keep_1_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 1, 1 =>
    have hs : senderOf 1 1 = 12 := by native_decide
    rw [hs] at hx ⊢
    exact keep_1_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 1, 2 =>
    have hs : senderOf 1 2 = 10 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_1_2 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 1, 3 =>
    have hs : senderOf 1 3 = 11 := by native_decide
    rw [hs] at hx ⊢
    exact keep_1_3 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 1, _ + 4 =>
    have : (network.routers[1]!).bgpLinks.size = 4 := by native_decide
    omega
  | 2, 0 =>
    have hs : senderOf 2 0 = 15 := by native_decide
    rw [hs] at hx ⊢
    exact keep_2_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 2, 1 =>
    have hs : senderOf 2 1 = 14 := by native_decide
    rw [hs] at hx ⊢
    exact keep_2_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 2, 2 =>
    have hs : senderOf 2 2 = 9 := by native_decide
    rw [hs] at hx ⊢
    exact keep_2_2 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 2, 3 =>
    have hs : senderOf 2 3 = 8 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_2_3 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 2, _ + 4 =>
    have : (network.routers[2]!).bgpLinks.size = 4 := by native_decide
    omega
  | 3, 0 =>
    have hs : senderOf 3 0 = 14 := by native_decide
    rw [hs] at hx ⊢
    exact keep_3_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 3, 1 =>
    have hs : senderOf 3 1 = 10 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_3_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 3, 2 =>
    have hs : senderOf 3 2 = 11 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_3_2 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 3, 3 =>
    have hs : senderOf 3 3 = 15 := by native_decide
    rw [hs] at hx ⊢
    exact keep_3_3 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 3, _ + 4 =>
    have : (network.routers[3]!).bgpLinks.size = 4 := by native_decide
    omega
  | 4, 0 =>
    have hs : senderOf 4 0 = 8 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_4_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 4, 1 =>
    have hs : senderOf 4 1 = 9 := by native_decide
    rw [hs] at hx ⊢
    exact keep_4_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 4, 2 =>
    have hs : senderOf 4 2 = 16 := by native_decide
    rw [hs] at hx ⊢
    exact keep_4_2 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 4, 3 =>
    have hs : senderOf 4 3 = 17 := by native_decide
    rw [hs] at hx ⊢
    exact keep_4_3 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 4, _ + 4 =>
    have : (network.routers[4]!).bgpLinks.size = 4 := by native_decide
    omega
  | 5, 0 =>
    have hs : senderOf 5 0 = 11 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_5_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 5, 1 =>
    have hs : senderOf 5 1 = 17 := by native_decide
    rw [hs] at hx ⊢
    exact keep_5_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 5, 2 =>
    have hs : senderOf 5 2 = 10 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_5_2 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 5, 3 =>
    have hs : senderOf 5 3 = 16 := by native_decide
    rw [hs] at hx ⊢
    exact keep_5_3 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 5, _ + 4 =>
    have : (network.routers[5]!).bgpLinks.size = 4 := by native_decide
    omega
  | 6, 0 =>
    have hs : senderOf 6 0 = 18 := by native_decide
    rw [hs] at hx ⊢
    exact keep_6_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 6, 1 =>
    have hs : senderOf 6 1 = 19 := by native_decide
    rw [hs] at hx ⊢
    exact keep_6_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 6, 2 =>
    have hs : senderOf 6 2 = 9 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_6_2 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 6, 3 =>
    have hs : senderOf 6 3 = 8 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_6_3 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 6, _ + 4 =>
    have : (network.routers[6]!).bgpLinks.size = 4 := by native_decide
    omega
  | 7, 0 =>
    have hs : senderOf 7 0 = 11 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_7_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 7, 1 =>
    have hs : senderOf 7 1 = 10 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_7_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 7, 2 =>
    have hs : senderOf 7 2 = 18 := by native_decide
    rw [hs] at hx ⊢
    exact keep_7_2 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 7, 3 =>
    have hs : senderOf 7 3 = 19 := by native_decide
    rw [hs] at hx ⊢
    exact keep_7_3 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 7, _ + 4 =>
    have : (network.routers[7]!).bgpLinks.size = 4 := by native_decide
    omega
  | 8, 0 =>
    have hs : senderOf 8 0 = 4 := by native_decide
    rw [hs] at hx ⊢
    exact keep_8_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 8, 1 =>
    have hs : senderOf 8 1 = 0 := by native_decide
    rw [hs] at hx ⊢
    exact keep_8_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 8, 2 =>
    have hs : senderOf 8 2 = 2 := by native_decide
    rw [hs] at hx ⊢
    exact keep_8_2 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 8, 3 =>
    have hs : senderOf 8 3 = 6 := by native_decide
    rw [hs] at hx ⊢
    exact keep_8_3 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 8, _ + 4 =>
    have : (network.routers[8]!).bgpLinks.size = 4 := by native_decide
    omega
  | 9, 0 =>
    have hs : senderOf 9 0 = 4 := by native_decide
    rw [hs] at hx ⊢
    exact keep_9_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 9, 1 =>
    have hs : senderOf 9 1 = 0 := by native_decide
    rw [hs] at hx ⊢
    exact keep_9_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 9, 2 =>
    have hs : senderOf 9 2 = 6 := by native_decide
    rw [hs] at hx ⊢
    exact keep_9_2 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 9, 3 =>
    have hs : senderOf 9 3 = 2 := by native_decide
    rw [hs] at hx ⊢
    exact keep_9_3 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 9, _ + 4 =>
    have : (network.routers[9]!).bgpLinks.size = 4 := by native_decide
    omega
  | 10, 0 =>
    have hs : senderOf 10 0 = 3 := by native_decide
    rw [hs] at hx ⊢
    exact keep_10_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 10, 1 =>
    have hs : senderOf 10 1 = 7 := by native_decide
    rw [hs] at hx ⊢
    exact keep_10_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 10, 2 =>
    have hs : senderOf 10 2 = 1 := by native_decide
    rw [hs] at hx ⊢
    exact keep_10_2 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 10, 3 =>
    have hs : senderOf 10 3 = 5 := by native_decide
    rw [hs] at hx ⊢
    exact keep_10_3 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 10, _ + 4 =>
    have : (network.routers[10]!).bgpLinks.size = 4 := by native_decide
    omega
  | 11, 0 =>
    have hs : senderOf 11 0 = 1 := by native_decide
    rw [hs] at hx ⊢
    exact keep_11_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 11, 1 =>
    have hs : senderOf 11 1 = 3 := by native_decide
    rw [hs] at hx ⊢
    exact keep_11_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 11, 2 =>
    have hs : senderOf 11 2 = 7 := by native_decide
    rw [hs] at hx ⊢
    exact keep_11_2 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 11, 3 =>
    have hs : senderOf 11 3 = 5 := by native_decide
    rw [hs] at hx ⊢
    exact keep_11_3 b1 b2 b3 b4 b5 b6 b7 b8 x hx
  | 11, _ + 4 =>
    have : (network.routers[11]!).bgpLinks.size = 4 := by native_decide
    omega
  | 12, 0 =>
    have hs : senderOf 12 0 = 0 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_12_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 12, 1 =>
    have hs : senderOf 12 1 = 1 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_12_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 12, _ + 2 =>
    have : (network.routers[12]!).bgpLinks.size = 2 := by native_decide
    omega
  | 13, 0 =>
    have hs : senderOf 13 0 = 1 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_13_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 13, 1 =>
    have hs : senderOf 13 1 = 0 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_13_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 13, _ + 2 =>
    have : (network.routers[13]!).bgpLinks.size = 2 := by native_decide
    omega
  | 14, 0 =>
    have hs : senderOf 14 0 = 3 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_14_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 14, 1 =>
    have hs : senderOf 14 1 = 2 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_14_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 14, _ + 2 =>
    have : (network.routers[14]!).bgpLinks.size = 2 := by native_decide
    omega
  | 15, 0 =>
    have hs : senderOf 15 0 = 3 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_15_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 15, 1 =>
    have hs : senderOf 15 1 = 2 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_15_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 15, _ + 2 =>
    have : (network.routers[15]!).bgpLinks.size = 2 := by native_decide
    omega
  | 16, 0 =>
    have hs : senderOf 16 0 = 4 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_16_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 16, 1 =>
    have hs : senderOf 16 1 = 5 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_16_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 16, _ + 2 =>
    have : (network.routers[16]!).bgpLinks.size = 2 := by native_decide
    omega
  | 17, 0 =>
    have hs : senderOf 17 0 = 4 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_17_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 17, 1 =>
    have hs : senderOf 17 1 = 5 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_17_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 17, _ + 2 =>
    have : (network.routers[17]!).bgpLinks.size = 2 := by native_decide
    omega
  | 18, 0 =>
    have hs : senderOf 18 0 = 7 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_18_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 18, 1 =>
    have hs : senderOf 18 1 = 6 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_18_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 18, _ + 2 =>
    have : (network.routers[18]!).bgpLinks.size = 2 := by native_decide
    omega
  | 19, 0 =>
    have hs : senderOf 19 0 = 7 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_19_0 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 19, 1 =>
    have hs : senderOf 19 1 = 6 := by native_decide
    rw [hs] at hx ⊢
    exact triple_weaken (deliver_19_1 b1 b2 b3 b4 b5 b6 b7 b8 x hx) (fun z hz => hz.2)
  | 19, _ + 2 =>
    have : (network.routers[19]!).bgpLinks.size = 2 := by native_decide
    omega
  | _ + 20, _ => omega

end FatTree.Exits.K4.Trial
