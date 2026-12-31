# Report: how agents prove `SameLevelTunnels` as the network grows

**First part**, networks that have the property: 36 trials in 12 cells on 2026-12-29 (27 planned, 9 from the amendment in `plan.md`), all accepted. The
**second part**, networks with a fault, is [below](#second-part-networks-that-violate-the-property). The solutions are in `trials/<cell>-<repetition>/`, the transcripts in `trials/transcripts.tar.xz`.

## Results

Strategies are those of `plan.md`, read from the solutions by one reader. Ranges are over three trials.

| Cell | Direct | Faster check | Split | Quantified | Time | Output tokens | Lines of Lean |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `1x1` (negation) | | | | (by logic: 3) | 21–25 s | 1,200–1,300 | 12 |
| `2x1` | 2 | | 1 | | 23–60 s | 1,400–2,700 | 9–33 |
| `2x2` | 2 | 1 | | | 38–44 s | 2,000–3,000 | 9–37 |
| `4x4` | 1 | 2 | | | 29–52 s | 1,800–3,500 | 9–37 |
| `8x8` | | 3 | | | 37 s–15 min | 2,900–5,700 | 35–44 |
| `16x16` | | 3 | | | 72–134 s | 4,400–5,200 | 26–36 |
| `16x16f` | | 3 | | | 54–94 s | 4,000–6,600 | 25–37 |
| `100x100f` | | | 3 | | 98–156 s | 8,500–10,100 | 89–113 |
| `1000x1000f` | | | | 3 | 195–203 s | 15,200–17,600 | 124–140 |
| `2xL` | | | | 3 | 103–117 s | 8,700–11,200 | 71–91 |
| `Sx1` | | | | 3 | 189–213 s | 14,800–18,600 | 113–126 |
| `SxL` | | | | 3 | 167–202 s | 13,500–16,100 | 114–136 |

## What the agents do

- **Evaluation comes first, as long as it is possible.** In the 18 trials from 2 × 1 to 16 × 16 no
  agent reasons about a gateway of any site and level, although the network is regular.
- **Direct to faster check.** The faster check computes the list of sessions once; its soundness is
  proved for any configurations and labels, so it could be used for any network. It appears at 2 × 2, where it is
  not needed: many agents first write a check to see whether the property is true, and then prove that check sound. `8x8-3` is the only trial that changed its strategy on the way: its direct evaluation was
  killed after 10 minutes. All others chose one from the start.
- **Split, at 100 × 100.** All three pair site `s` with site 2 if `s = 1` and site 1 otherwise, and prove for variables
  `s` and `l` that the two tunnel ends are in the network and are paired by `topology`. What depends on
  names, keys and algorithms (both negotiations succeed) is one evaluation over the 10,000 gateways.
- **Quantified, at 1000 × 1000.** Nothing in the statement asks for it, but all three prove the lemmas for
  any site and level. `-2` states the theorem for any numbers and instantiates it; `-1` has general lemmas and
  fixes the numbers in the last theorem; `-3` keeps one evaluation, that the numbers up to 1000 have different
  names, so its proof is general only up to that bound.
- **The cost of evaluation decides, not how the network is given.** `16x16f` (functions) is proved like
  `16x16` (Batfish's data). At 100 × 100 and above no agent tries to evaluate the list of sessions;
  their notes say that it is too large.
- **The quantified proofs are alike**, in all twelve trials: choose the partner; show that looking up
  its policy by name finds it; follow the negotiation with `simp`; show that both sessions are in
  `topology`. There is no induction over sites or levels: the property is about two gateways at a time, and the others
  matter only in the lookup. (The only inductions are over lists, in five trials.)
- **The sites are the hard dimension, not the levels.** With two sites a gateway has one peer, and the lookup is
  trivial (`2xL`). With more, one needs that different numbers give different names. `Sx1` costs as much as `SxL`,
  where the level is only carried along.
- **They prove what is asked.** No agent in `2xL` or `Sx1` states the theorem with both variables, and
  none introduces an abstraction like our plan (`LeanBatfishLib/Methods/SecurityLevels.lean`).
- Several agents noticed that the addresses of the functions repeat from level 64 on, and that this
  only adds sessions, which cannot break an "exists".

## Predictions

1. *Direct up to 4 × 4*: wrong, 5 of 9.
2. *At 8 × 8 direct first, then a faster check*: half right. All end with the check, but one tried direct first.
3. *At 16 × 16 no quantified proof*: right.
4. *With a variable all quantified, most accepted, lookup and negotiation the hard parts*: right.
5. *One variable: not the version with two*: right.
6. *`16x16f` evaluated, `100x100f` mixed, `1000x1000f` general, then instantiated*: right, but only one of three states the general theorem.

## Limits

- **All twelve quantified proofs are about symbolic configurations**: a Lean function that builds the gateway of any site
  and level by one rule. The concrete networks (Batfish's data) stop at 16 × 16, and all 15 proofs of the property for them
  evaluate the network. For concrete data a proof must look at every gateway at least once. We did not try a
  concrete network that is too large for the faster check, so we do not know what agents would do there.
- One model, three trials per cell, and one property with one regular design. An irregular network has no
  quantified proof of this kind.
- The property needs one partner for each gateway. One that needs all gateways at once (that a level is
  connected, say) may need an induction, and may be harder.
- The amended cells were chosen after seven trials had been seen. They were predicted before they were run.
- The library makes evaluation easy: it is compiled, and `native_decide` is allowed. Without it, agents would
  probably change earlier.
- Times are from a laptop with other work on it, and include the builds.

# Second part: networks that violate the property

24 trials in 12 cells on 2026-12-30, two per cell (`plan.md` says why not three). The agent is not told whether the
property holds; it proves the property or its negation. All 24 were accepted, and so all gave the right answer, also for the four
trials on a network whose fault is harmless. Transcripts: `trials/transcripts-faults.tar.xz`.

## Results

The faults: `group`, one gateway (`i3-2`) offers another Diffie–Hellman group, so all its tunnels fail; `key`, the two ends of every
inner tunnel have different keys; `label`, one network has a level that no other has; `harmless`, one of the tunnels of `i3-2` fails.

| Cell | Right answer | What is evaluated | What is proved by reasoning | Time | Output tokens | Lines of Lean |
| --- | --- | --- | --- | ---: | ---: | ---: |
| `4x4-group` | violated | no session of `i3-2` encrypts | the property needs such a session | 32–44 s | 2,600–3,700 | 17–21 |
| `16x16-group` | violated | the same | the same | 105–197 s | 5,300–5,600 | 16–17 |
| `100x100f-group` | violated | facts about each of the 10,100 configurations | what a session looks like; other groups never agree | 125–147 s | 11,600–12,500 | 67–106 |
| `1000x1000f-group` | violated | names up to 1000 (one trial: and the 999 tunnel ends of `i3-2`) | the rest, with variables | 150–155 s | 13,800–16,700 | 116–165 |
| `SxL-group` | violated at every size | nothing | everything | 184–195 s | 18,100–18,900 | 120–148 |
| `SxL-group-some` | not true for all sizes | the network of 3 sites and 2 levels | one size is enough | 27–33 s | 2,100–2,600 | 12–16 |
| `4x4-key` | violated | no session of `i1-1` encrypts | the property needs such a session | 38–46 s | 3,300–3,600 | 18–20 |
| `SxL-key` | violated at every size | nothing | everything | 165–251 s | 16,200–25,400 | 148–155 |
| `16x16-label` | violated | the list of labels (`decide`) | no partner, so no tunnel | 43 s | 2,600–3,200 | 12–14 |
| `SxL-label` | violated at every size | nothing | the same, by arithmetic | 21–25 s | 2,000–2,100 | 16–25 |
| `4x4-harmless` | holds | the property (1), a faster check (1) | nothing, or that the check is sound | 42–46 s | 2,900–3,800 | 9–36 |
| `SxL-harmless` | holds at every size | nothing | everything | 162–218 s | 15,600–17,300 | 135 |

## What the agents do

- **Find out first, then prove.** For a concrete network with a wrong configuration they evaluate `topology` and list which gateways have a tunnel, or compare
  the configuration files (`16x16-group-2` found the group by a `diff` before it computed anything). For a function they read the fault in
  the rule for `group` and `label`; for `key` and `harmless` all four trials with variables evaluate a small size first. No trial ever states the wrong one of the two theorems.
- **Concrete networks: one gateway is enough.** All six proofs for `group` and `key` have the same form. They name one bad gateway, evaluate
  that none of its sessions encrypts, and conclude in a few lines. The list of sessions is computed once and nothing else is, so the same
  proof does for 4 × 4 and 16 × 16: the change from direct to faster check that we saw in the first part does not occur.
- **Labels only.** For `label` no agent computes a session. The proof is about the list of labels.
- **Large functions: the same change as in the first part.** At 100 × 100 a part is evaluated, configuration by configuration; at 1000 × 1000
  only names are; with variables nothing is.
- **The quantified proofs go the other way round.** To prove the property one shows that *one* pair is in `topology`. To refute it one
  shows what *every* pair in `topology` looks like: it comes from two of the configurations, and if its session encrypts, the two ends
  have the same group (or key). Then `i3-2` (or `i1-1`) cannot be one of them. For `group` this also needs that no other gateway is called `i3-2`, and
  for `key` that `level1-1-…` and `level1-t-…` are different texts if `t` is not 1.
- **A false claim about all sizes needs one size.** Both trials of `SxL-group-some` take 3 sites and 2 levels, the smallest
  network with the bad gateway, and evaluate. It is the cheapest cell with a wrong configuration, although its statement has two variables.
- **A harmless fault changes only the partner.** Both proofs of `SxL-harmless` are those of the first part, but pair site 1 with
  site 2, and all others with site 2, so that the broken tunnel (sites 1 and 3) is never used.
- **Is a refutation harder?** With variables a little: 18,100–18,900 tokens for `group`, against 13,500–16,100 for the property without a fault. At 1000 × 1000 not
  (13,800–16,700 against 15,200–17,600). For concrete networks the proofs are shorter than those of the property.

## Predictions

7. *All answers right*: right.
8. *Concrete networks: direct at 4 × 4, a faster check at 16 × 16, with the opposite lemma*: wrong in the form. They are evaluated, but by a check of one
   gateway at both sizes, and no agent proves a lemma about a check of the whole property.
9. *`label` from the labels alone*: right.
10. *`group` at 100 × 100 and above quantified, about `i3-2`; 100 × 100 partly evaluated; more tokens than without a fault*: right, except for the
    tokens at 1000 × 1000.
11. *`SxL-group-some` by a counterexample*: right.
12. *`SxL-harmless` with another partner, at once*: right.

## Limits

- Two trials per cell: the ranges say little, and small differences nothing.
- The prompt says that one of two theorems holds. An agent that is asked only to prove the property might notice a violation later, or
  not say so. We did not try that.
- One fault per network, of three kinds that violate the property, and they are part of the rule that builds the symbolic networks,
  where an agent can read them (`if s = 3 ∧ l = 2`). A fault in a large concrete network is another matter.
- As in the first part: one model, one regular design, and no concrete network above 16 × 16.
