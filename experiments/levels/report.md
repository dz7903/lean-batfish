# Report: how agents prove `SameLevelTunnels` as the network grows

36 trials in 12 cells on 2026-12-29 (27 planned, 9 from the amendment in `plan.md`), all accepted. The
solutions are in `trials/<cell>-<repetition>/`, the transcripts in `trials/transcripts.tar.xz`.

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
