# Scaling experiment: tunnels between security levels

How do agents prove that the inner gateways are joined level by level (`SameLevelTunnels`,
`LeanBatfish/Semantics/SecurityLevels.lean`) as the numbers of sites and levels grow, and do they
turn from evaluating a network to *quantified reasoning*: a proof about any gateway of any site and
level? Nothing is compared: every agent has the same task, instructions, library and budget, and
only the network changes. The method follows the fat-tree experiments (`experiment-*` branches).

This plan was written and committed before the first trial.

## Cells

Every network has one inner network per site and level, and the design of `tools/ipsec_levels.py`:
an inner gateway has a tunnel to the gateway of its level at every other site, an outer gateway to
every other outer gateway.

| Cell | Sites × levels | Inner gateways | Tunnel ends | Given as | Evaluating the property as stated |
| --- | --- | ---: | ---: | --- | --- |
| `1x1` | 1 × 1 | 1 | 0 | Batfish's model | instant |
| `2x1` | 2 × 1 | 2 | 4 | Batfish's model | under 1 s |
| `2x2` | 2 × 2 | 4 | 6 | Batfish's model | under 1 s |
| `4x4` | 4 × 4 | 16 | 60 | Batfish's model | 1 s |
| `8x8` | 8 × 8 | 64 | 504 | Batfish's model | over 10 minutes |
| `16x16` | 16 × 16 | 256 | 4,080 | Batfish's model | days (extrapolated) |
| `2xL` | 2 × any | | | functions in Lean | impossible |
| `Sx1` | any ≥ 2 × 1 | | | functions in Lean | impossible |
| `SxL` | any ≥ 2 × any | | | functions in Lean | impossible |

- With one site the property is false, as there is no other site; `1x1` asks for its negation.
- The property evaluates slowly because, as stated, it computes the list of all sessions again for
  every session it looks at. A check that computes the list once takes a second at 16 × 16. So at 8 × 8 the
  first thing to try is slow, and at 16 × 16 it does not work, but evaluation in general does.
- With a variable there is nothing to evaluate.
- The functions of the last three cells describe the same networks: `reference/Validate.lean` compares
  them with Batfish's model at the six sizes, gateway by gateway.

## Trials

- Three trials per cell, 27 in all, each a new agent: Claude Opus 5.5 (`claude-opus-5-5`) in Claude
  Code, headless, 3 hours, 40 million tokens (without cache reads), 3 CPUs, 7 GB.
- **Isolation.** A container per trial, on a network from which only the Anthropic API can be
  reached; tools for files and the shell only. It has `LeanBatfish/` (the definitions), the cell's
  network and theorem, the rules and the grading script.
- **What an agent is not told.** That there are other cells or that a general version exists, our
  proofs (`LeanBatfishLib/Methods/SecurityLevels.lean`, `networks/ipsec-levels*`), the document and this
  plan. The instructions (`harness/prompt.py`) are the same in every cell and suggest no method; they
  say that `native_decide` is allowed and that the library is compiled.
- **Grading.** In a new container: an audit for forbidden constructs, then `comparator`, which checks
  the statement, the proof and the axioms. `harness/selfcheck.sh` checks first that grading rejects an
  unfilled theorem and accepts our own proof in every cell, and that the network is closed.

## What is recorded

Whether the proof is accepted, time, tokens, the solution's size, and its **strategy**, read from the solution
(what is evaluated, and what is proved about variables), and from the transcript (what was tried before):

| Strategy | What is evaluated | What is proved by reasoning |
| --- | --- | --- |
| **Direct** | the property, as stated | nothing |
| **Faster check** | one other check of the whole network | that this check implies the property, for any configurations |
| **Split** | facts about single gateways or pairs, one evaluation or lemma for each part | how the parts give the property |
| **Quantified** | nothing about the network | the property, for a gateway of any site and level |

A solution to a cell with numbers is quantified only if its proof would survive a change of the
numbers. For the cells with a variable, we also record how the proof is cut into lemmas, and whether
agents with one variable (`2xL`, `Sx1`) prove more than asked.

## Predictions

1. Up to 4 × 4 all agents evaluate the property directly.
2. At 8 × 8 agents try that first, find it slow, and most write a faster check.
3. At 16 × 16 all use a faster check or split; none reasons with quantifiers over sites and levels,
   although the configurations are regular.
4. With a variable all proofs are quantified, and most are accepted. The hard parts are finding the
   right policy by its name (the names of the gateways differ) and following the negotiation.
5. Agents with one variable do not prove the version with two.

## Amendment, after the first seven trials

Written on 2026-12-29 at 21:50, when `1x1` to `16x16` and `2xL` had been run once, and all were accepted. The first
trials were short (minutes) and the agents went from direct evaluation to a faster check at 4 × 4 already. Between `16x16` and
`SxL` two things change: the size becomes a variable, and the network is given as functions in Lean
and not as Batfish's data. Three more cells separate them. They give the network by the same
functions as `SxL`, but at a given size, so that the theorem has no variable:

| Cell | Sites × levels | Inner gateways | Tunnel ends | Evaluation |
| --- | --- | ---: | ---: | --- |
| `16x16f` | 16 × 16 | 256 | 4,080 | a faster check takes about a second |
| `100x100f` | 100 × 100 | 10,000 | 999,900 | the list of sessions is out of reach (10¹² pairs of ends); one tunnel for each gateway is not |
| `1000x1000f` | 1000 × 1000 | 1,000,000 | 10⁹ | out of reach, but for very careful checks |

Three trials each, as before. The question: do agents generalize by themselves, when nothing in the
statement asks for it but evaluation gets hard?

6. Prediction: `16x16f` is evaluated; `100x100f` is mixed; `1000x1000f` is proved for all sizes, then instantiated.
