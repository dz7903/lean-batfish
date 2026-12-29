import experiments.fattree.spec.policies.k4.Model
import experiments.fattree.spec.Properties.External
import experiments.fattree.runs.trial.Wan

/-!
# Every branch router reaches an external prefix (4 regions)

The proof is a converges-before graph built by `PrefixProof` (`LeanBatfishLib/CBGraph/Bgp`):

* the interface of router `i` is `Trial.PI`: routes for the prefix, marked external, of the service,
  marked as gone down below the gateways, with AS path the network ASes above `i` in front of an
  announced path of the class;
* every link keeps the interfaces, and some links deliver every route of the sender's interface; both
  from an abstract evaluation of the route maps (`Trial.aexec`, proved sound in `AbsSound.lean`),
  computed for every link and class (`Trial.K4.allChecks_ok`);
* the gateways import the WAN's announcement (`Trial.wan_import`); they are the roots, and the
  delivering links reach every branch router (`Network.reaches`, computed).

Eventual stability is `PrefixProof.eventuallyStable`.
-/

namespace Company.Policies.K4

open LeanBatfish LeanBatfish.Model Trial Trial.K4

/-- The proof's conditions on links, for the prefix `p` of class `d`, paths of class `t`, service `s`. -/
def prefixProof (p : Prefix) (hp : External p) (d t s : Nat) (hd : InDest d p)
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    PrefixProof network (Announced network p t s) p where
  plain := by
    have h := staticChecks_ok
    simp only [staticChecks, Bool.and_eq_true] at h
    exact h.1.1
  base := by
    have h := staticChecks_ok
    simp only [staticChecks, Bool.and_eq_true] at h
    exact Network.base_ne h.1.2 hp
  P := PI p t s
  bgp := fun i r h => ⟨h.2.1, h.2.2.1⟩
  input_nextHop := by
    intro i x hx a ha
    obtain ⟨net, asPath, comms, med, origin, h⟩ := hx.1 a ha
    rw [h]; rfl
  input_fits := by
    intro i x hx a ha hnet sess hsess z hz
    obtain ⟨_, hext, _⟩ := checks_at ht1 ht4 hd1 hd4 hs1 hs3
    obtain ⟨hroot, hwan⟩ := hext i (a.1, sess) hsess
    obtain ⟨_, _, _, hloc⟩ := static_at i
    obtain ⟨z', hz', _, hP⟩ := wan_import hd1 hd4 hd ht1 ht4 hroot (hx.1 a ha) hnet (hx.2.1 a ha hnet) hwan
      (hloc _ hsess).2
    rw [hz'] at hz
    cases hz
    exact hP
  link_fits := by
    intro i l hl hj r hr _ z hz
    obtain ⟨hlink, _, _⟩ := checks_at ht1 ht4 hd1 hd4 hs1 hs3
    exact link_fits hd1 hd4 hd ht1 ht4 hl hj (hlink i l hl) hr hz
  root := rootB
  root_ok := by
    intro c hc x hx
    have hgw : IsGateway network c := by
      simp only [rootB, beq_iff_eq, tierOf] at hc
      simp only [IsGateway, hostOf]
      rw [← cfgOf_fin c]
      cases h : tier (cfgOf c).hostname with
      | none => rw [h] at hc; simp at hc
      | some v => rw [h] at hc; simp at hc; rw [hc]
    obtain ⟨a, ha, hnet, ⟨e, he, hea⟩⟩ := hx.2.2 hgw
    refine ⟨a, ha, hnet, ⟨e, he, hea⟩, fun e' he' hea' => ?_⟩
    obtain ⟨_, hext, _⟩ := checks_at ht1 ht4 hd1 hd4 hs1 hs3
    obtain ⟨_, hwan⟩ := hext c e' he'
    obtain ⟨_, _, _, hloc⟩ := static_at c
    obtain ⟨z, hz, hznh, _⟩ := wan_import hd1 hd4 hd ht1 ht4 hc (hx.1 a ha) hnet (hx.2.1 a ha hnet) hwan
      (hloc _ he').2
    exact ⟨z, hz, by rw [hznh, hea']⟩
  edge := edgeB t d s
  edge_ok := by
    intro i l hl hok hj r hr _
    exact link_delivers hd1 hd4 hd ht1 ht4 hl hj hok hr

theorem external_route (p : Prefix) (hp : External p) (d t s : Nat) (hd : InDest d p)
    (hd1 : 1 ≤ d) (hd4 : d ≤ 4) (ht1 : 1 ≤ t) (ht4 : t ≤ 4) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    network.system.EventuallyStable (Announced network p t s) network.init
      (External.Requirement network p t s) := by
  obtain ⟨_, _, hreach⟩ := checks_at ht1 ht4 hd1 hd4 hs1 hs3
  refine (prefixProof p hp d t s hd hd1 hd4 ht1 ht4 hs1 hs3).eventuallyStable 6 branchB hreach _ ?_
  intro X hsel hP
  refine ⟨fun i hi => ?_, fun i r hr => ?_⟩
  · have hb : branchB i = true := by
      simp only [IsBranch, hostOf] at hi
      simp only [branchB, beq_iff_eq, tierOf]
      rw [cfgOf_fin i, hi]; rfl
    obtain ⟨r, hr, hn⟩ := hsel i hb
    exact ⟨r, hr, hn⟩
  · obtain ⟨hrm, hrn⟩ := hr
    have hPI : PI p t s i r := hP i r hrm hrn
    obtain ⟨_, _, _, hK, pre, asns, hpa, hpreA, hasns, hcls⟩ := hPI
    refine ⟨hK _ true ?_, ?_, ?_⟩
    · unfold commK; rw [if_neg (by decide), if_pos (by decide)]
    · obtain ⟨_, _, habove, _⟩ := static_at i
      have hs := shape_of (t := t) (fun a ha => habove a (hpreA a ha)) hasns hcls
      rw [← hpa] at hs
      exact fun u hu1 hu4 => class_full hs u hu1 hu4
    · intro u hu1 hu4
      have : commK (decide (tierOf i < 3)) s (serviceTag u) = some (s == u) := by
        unfold commK
        match u, hu1, hu4 with
        | 1, _, _ => rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
        | 2, _, _ => rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
        | 3, _, _ => rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      have h := hK _ _ this
      show (communitiesOf r).contains (serviceTag u) = true ↔ u = s
      rw [show communitiesOf r = r.communities from rfl, h, beq_iff_eq]
      exact eq_comm

end Company.Policies.K4
