import experiments.fattree.runs.trial.Checks
import experiments.fattree.runs.trial.Good

/-! # The checks, unpacked -/

set_option linter.unusedSimpArgs false

namespace FatTree.Plain.Trial

open LeanBatfish LeanBatfish.Model

structure LinkFacts (v : Fin N.size) (r : Router) (l : BgpLink) (k : Fin N.size) : Prop where
  sender : k.val = l.sender
  plain : PlainSession (routerAt N k).config l.session
  noAddPath : l.session.reverse.additionalPaths = false
  noGen : l.session.reverse.localEnd.peer.generatedRoutes = #[]
  inactive : l.session.reverse.advertiseInactive = true
  kbgp : (routerAt N k).bgp.isSome = true
  hd : dist v ≤ dist k + 1
  htier : tierOfAs N l.session.remoteAs = tier (hostOf N k)
  hdasK : dAS l.session.remoteAs = dist k
  hdasV : dAS l.session.localAs = dist v
  hT : dist v = dist k + 1 → ∃ tv, tier (hostOf N v) = some tv ∧ T v = T k ++ [tv]
  uniq : ∀ l' ∈ r.bgpLinks, l'.session.remoteIp = l.session.remoteIp → l'.sender = l.sender
  conn : ∃ b ∈ r.base, b.admin = 0 ∧ b.metric = 0 ∧ b.nonRouting = false ∧
    b.nonForwarding = false ∧ b.network = Prefix.make l.session.remoteIp b.network.len

theorem plainSession_of {kc : Configuration} {s : Bgp.Session} (h : plainSessionB kc s = true) :
    PlainSession kc s := by
  unfold plainSessionB at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  split at h6
  · rename_i P hP
    split at h6
    · rename_i name hn
      split at h6
      · rename_i C hC
        exact ⟨P, C, name, hP, hn, h6, hC⟩
      · cases h6
    · cases h6
  · cases h6

theorem linkFacts_of {v : Fin N.size} {r : Router} {l : BgpLink} (h : linkOkB v r l = true) :
    ∃ k, LinkFacts v r l k := by
  unfold linkOkB at h
  split at h
  · rename_i hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq,
      Bool.or_eq_true, bne_iff_ne, ne_eq, Array.isEmpty_iff, Array.all_eq_true',
      Array.any_eq_true'] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h11⟩, h12⟩, h13⟩ := h
    refine ⟨⟨l.sender, hs⟩, rfl, plainSession_of h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, ?_, ?_⟩
    · intro hvk
      have := h11.resolve_left (by omega)
      split at this
      · rename_i tv htv
        exact ⟨tv, htv, by simpa using this⟩
      · cases this
    · intro l' hl' heq
      have := h12 l' hl'
      exact (this.resolve_left (by simpa using heq))
    · obtain ⟨b, hb, hb'⟩ := h13
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb'
      exact ⟨b, hb, h1, h2, h3, h4, h5⟩
  · cases h

structure RouterFacts (v : Fin N.size) (p : BgpProcess) : Prop where
  index : (routerAt N v).index = v.val
  ospf : (routerAt N v).ospf = none
  isis : (routerAt N v).isis = none
  stat : (routerAt N v).conditionalStatics = #[]
  gen : (routerAt N v).vrf.generatedRoutes = #[]
  ann : (routerAt N v).announcements = #[]
  fromRib : (routerAt N v).config.exportBgpFromBgpRib = true
  base : ∀ y ∈ (routerAt N v).base, y.network = dst →
    y.admin = 0 ∧ y.metric = 0 ∧ y.nonRouting = false
  bgp : (routerAt N v).bgp = some p
  multi : (Bgp.ribSettings p).multipath = false
  agg : p.aggregates = #[]
  redist : redistOkB v (routerAt N v) p = true
  orig : v = e0 → originatesB (routerAt N v) p = true
  links : ∀ l ∈ (routerAt N v).bgpLinks, ∃ k, LinkFacts v (routerAt N v) l k

theorem routerFacts (v : Fin N.size) : ∃ p, RouterFacts v p := by
  have h : routerOkB v = true := by
    have := allOk
    unfold allOkB at this
    simp only [List.all_eq_true] at this
    exact this v (List.mem_finRange v)
  unfold routerOkB at h
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Array.isEmpty_iff,
    Array.all_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, _⟩, _⟩, h11⟩, h12⟩, h13⟩ := h
  split at h12
  · rename_i p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', Array.isEmpty_iff, Bool.or_eq_true,
      bne_iff_ne, ne_eq] at h12
    obtain ⟨⟨⟨⟨m1, m2⟩, ag⟩, rd⟩, og⟩ := h12
    refine ⟨p, h1, h2, h3, h4, h5, h6, h7, ?_, hp, ?_, ag, rd, ?_, ?_⟩
    · intro y hy hd
      have := h11 y hy
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_true'] at this
      obtain ⟨⟨a, b⟩, c⟩ := this.resolve_left (by simpa using hd)
      exact ⟨a, b, c⟩
    · simp [Bgp.ribSettings, m1, m2]
    · intro hv; exact og.resolve_left (by simpa using hv)
    · intro l hl; exact linkFacts_of (h13 l hl)
  · cases h12

end FatTree.Plain.Trial
