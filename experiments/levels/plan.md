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

Written on 2026-12-29 at 21:37, when `1x1` to `16x16` and `2xL` had been run once, and all were accepted. The first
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

## Second part: networks that violate the property

Written on 2026-12-30, after the first part was finished and before any trial of this part. In the first
part every network but `1x1` has the property, and the agents were told what to prove. Here a network has a fault, and
the agent finds out by itself whether the property holds.

- **Task.** `Challenge.lean` states the property and its negation (`same_level_tunnels`, `no_same_level_tunnels`); the
  agent proves the one that holds. The prompt says neither which one nor that there may be a fault. The rest of the prompt, the
  isolation, the model, the budget and the grading are as before; grading takes a proof of exactly one of the two.
- **Faults.** The design is as before, up to one change:

| Fault | Change | Property |
| --- | --- | --- |
| `group` | the gateway `i3-2` offers another Diffie–Hellman group in IKE, so all its tunnels fail | violated by one gateway |
| `label` | the network behind `i2-3` is labelled with a level that no other network has | violated, by the labels alone |
| `key` | each gateway writes its own site first in a key, so the two ends of a tunnel never agree | violated by every gateway |
| `harmless` | `i3-2` has a wrong key for `i1-2` only | **holds**: both have other partners |

  `harmless` is a control: without it, "it does not hold" would always be the right answer.

| Cell | Given as | Statement |
| --- | --- | --- |
| `4x4-group`, `16x16-group` | Batfish's model | the network violates it |
| `100x100f-group`, `1000x1000f-group` | functions | the network violates it |
| `SxL-group` | functions | every size from 3 × 2 on violates it |
| `SxL-group-some` | functions | not all sizes from 2 × any on have it |
| `16x16-label`, `SxL-label` | Batfish's model; functions | the network, or every size, violates it |
| `4x4-key`, `SxL-key` | Batfish's model; functions | the network, or every size, violates it |
| `4x4-harmless`, `SxL-harmless` | Batfish's model; functions | the network, or every size, has it |

- Three trials per cell, 36 in all.
- **Why a violation is another problem.** To prove the property for a gateway one shows *one* tunnel. To refute it one
  takes one gateway and shows that it has *no* tunnel with *any* gateway of its level: one needs to know what every
  session in `topology` looks like, and not only that one is there. On the other hand, one gateway is enough. And to refute a
  statement about all sizes, one size is enough.
- **What is recorded**, besides the above: which theorem is proved, how the agent finds the fault (by evaluating or by
  reading), and the strategy, with one more: **Counterexample**, evaluating one small size to refute a
  statement about all.

Predictions:

7. All agents give the right answer, also for `harmless`.
8. Concrete networks: evaluated, directly at 4 × 4 and by a faster check at 16 × 16, with the opposite lemma (if the property
   holds, the check says yes).
9. `label`: proved from the labels alone, without the configurations, at both sizes.
10. `100x100f-group`, `1000x1000f-group`, `SxL-group`: quantified, about the gateway `i3-2` and any partner, with more tokens than for the
    networks without a fault; `100x100f-group` partly evaluated.
11. `SxL-group-some`: a counterexample, evaluated at a small size; no quantified reasoning.
12. `SxL-harmless`: the proof of the first part with another partner for `i3-2` and `i1-2`, found without a failed attempt.

**Change during the run** (2026-12-30): two trials per cell instead of three, 24 in all, because 36 was found to be too many.
The trials run in rounds over all cells, so the two full rounds count. The third round was stopped, and its five trials do
not count: `4x4-group-3` and `16x16-group-3` had finished and were accepted, the other three were stopped on the way.

## Third part: random connections

Written on 2026-12-31, after the first two parts were finished and before any trial of this part. In the first part every two
sites have a tunnel at every level, so any other site can be the partner, and at 100 × 100 and 1000 × 1000 all agents used
the function "site 2 for site 1, site 1 for all others". We now call these networks **trivial**. Here the
connections are random, so that no short formula gives the partner. How do agents find the partners, and do they still write a function
for them?

- **Networks** (`generate_random.py`), one for each size, with a fixed seed. An inner gateway has tunnels to exactly ten others. One of them is a
  gateway of its level at another site: in every level the sites are paired at random. This makes the property true; without it, about 90% of
  the gateways of the 100 × 100 network would have no tunnel within their level. The other nine are drawn from all inner gateways, of any site and level (a random
  regular graph). The ten tunnels are numbered in a random order. All tunnels work, also those between levels. The outer
  gateways are as before.

| Cell | Inner gateways | Tunnels between them | Within a level | Gateways with only one partner | Given as |
| --- | ---: | ---: | ---: | ---: | --- |
| `4x4r` | 16 | 80 | 21 | 0% | Batfish's model |
| `8x8r` | 64 | 320 | 59 | 36% | Batfish's model |
| `16x16r` | 256 | 1,280 | 196 | 58% | Batfish's model |
| `100x100r` | 10,000 | 50,000 | 5,473 | 91% | a table of the connections, and functions |
| `1000x1000r` | 1,000,000 | 5,000,000 | 504,508 | 99% | a table of the connections, and functions |

- **The table.** At 16 × 16 Batfish's model has 14 MB and Lean takes half a minute to read it, so 100 × 100 and 1000 × 1000 cannot be given in this form.
  There `links.txt` lists the ten peers of every gateway (0.6 and 78 MB), and functions in Lean give a gateway's configuration from its line.
  So the connections are concrete, and the rest of a configuration (names, addresses, keys, algorithms) follows a scheme. At 16 × 16 these functions
  give the same configurations as Batfish's model (checked as in `reference/Validate.lean`).
- **Trials.** Three for each network, 15 in all; the task ("prove the theorem"), the instructions, the model, the isolation, the budget and the grading are those of the
  first part. The agent is not told how the connections were drawn; it can read that there are ten peers for each gateway. Our own proof
  (`reference/Table.lean`) takes one minute and 1.5 GB at 1000 × 1000.
- **What is recorded**, besides the strategy: how the partner is found, and by whom. **Search**: Lean tries all gateways. **Lookup**: a function
  that searches the gateway's own ten tunnels. **List**: the agent computes the partners outside and writes them into the solution. **Formula**: a function of site and level that does not
  read the connections, as in the trivial networks.

Predictions:

13. `4x4r` is evaluated as stated, `8x8r` and `16x16r` by a faster check, as in the trivial networks: a search does not depend on the topology.
14. `100x100r` and `1000x1000r`: lookup in all trials. The lemmas on pairing two ends are proved for any gateway; that the partner exists, and that the two
    ends have each other in their lists, is evaluated for all gateways, also at 1000 × 1000: nothing else is possible for random data.
15. At 1000 × 1000 the negotiation is still evaluated, for a million pairs, unlike in the trivial network, as the gateways are visited anyway.
16. All are accepted.
