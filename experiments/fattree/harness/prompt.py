"""The instructions to the agents: the same for all groups, except for the paragraphs on the
library. Group A's describe the lemmas and say nothing of a method; group B's add the
converges-before graphs (`CBGraph/`) and require the proof to use one; group C's also add the
SMT library and require, besides the CB-graph, a symbolic proof whose verification conditions
the solver discharges."""

import os

BACKGROUND = """\
**Background.** The model is a routing system (`LeanBatfish.Theory.System`). Each router
holds routing tables (`RouterState`: main RIB, BGP tables and others) and recomputes all of
them in one update (`Router.update`, in `LeanBatfish/Model/Router.lean`) from the states it
reads of the other routers and from its input from outside the network. A schedule
(`Schedule`) says which routers update at each time and which states they read; runs start
from empty tables. A property is eventually stable if, under every fair schedule, it holds
from some time on; with failed links, the schedule need not be fair on those links.

"""

LEMMAS = """\
`LeanBatfishLib/Lemmas/` holds facts proved about the definitions, organized like
`LeanBatfish/`: routing policies (`Policy/`), how routes move and are selected (`Routing/`),
next-hop resolution and forwarding (`Forwarding/`), one router's update (`Model/`), and runs
(`Theory/`).

"""

METHODS = """\
`LeanBatfishLib/CBGraph/` holds converges-before graphs, a method for proving that a property
is eventually stable, also when links fail; the modules' documentation explains them. For a prefix
announced from outside a BGP network, `CBGraph/Bgp` builds the graph and proves its conditions from
an interface for each router and one condition per link (`PrefixProof`), also when links fail; the
routes a router may hold are given by predicates (`KeepsBlockP`, in `CBGraph/Blocks`).

**In this task the proof must use a converges-before graph:**
- the property's eventual stability is concluded from the library's CB-graph theorems: a
  `SystemCBGraph` or an `IndexedCBGraph` of the network, with the conclusion taken from
  `eventuallyStable`, `eventuallyStableExcept`, `eventuallyStable_chains` or
  `eventuallyStable_tolerates`, or from `PrefixProof`; when links fail, the CB-graph handles the failures;
- the proof does not replace the CB-graph with its own induction over time, over the routers
  or over distances that leads to eventual stability, and does not reprove the CB-graph
  theory.

`RULES.md` states this rule. `check.sh` rejects a proof whose theorem does not depend on one of
these CB-graph theorems (`uses-cbgraph.sh`), and every accepted solution is also read by hand
against the rule.

"""

# Group C: the SMT library, and the method is required.
SMT = """\
`LeanBatfishLib/Smt/` connects the model to an SMT solver through `crush` (lean-crush, in
`external/lean-crush`; Z3 and cvc5 are installed). It unfolds a routing policy run on a
concrete configuration into a Hoare triple about a symbolic route, which `vcgen` turns into
verification conditions. `crush` sends them to the solver, with AS paths as strings (their
rendering, matched by regular expressions) and communities by membership. `Smt/Reach`
(`ReachSpec`) is the place to start for a prefix announced from outside: from an interface for each
router, it makes one table of conditions on every link and every import from outside, which one
`link_classes` proves, and concludes through `PrefixProof`. The modules' documentation explains
the tactics (`route_vc`,
`link_vc`), the command `link_classes`, which proves the conditions of all the links of a network
from one condition per class of links, and the conditions on which route a router selects
(`Smt/Selection`). `Smt/Strings` decides facts about regular expressions on AS paths without the
solver; when one does not hold, `link_classes` and `strings` show an AS path that is a
counterexample.

**In this task the proof must also be symbolic, with the SMT solver discharging its
verification conditions:**
- the interfaces, the routes each router may hold, are predicates on a route's attributes
  (prefix, AS path, communities, local preference, ...), used through `KeepsBlockP`, `PrefixProof` or `ReachSpec`; they are
  not lists of routes, nor membership in a list computed from the network;
- the converged predicates of the CB-graph are likewise stated on routes' attributes and the
  routers' tables, not on computed lists of routes;
- every condition about the routes a BGP link carries (the transfer keeps routes within the
  receiver's interface, delivers one where needed) is proved by the solver, with `link_classes`,
  `link_vc`, `route_vc` or `crush` as the library provides them (what a condition says about
  regular expressions on AS paths may be decided by the library's `strings`, as `link_classes`
  does by itself);
- `decide` and `native_decide` only check facts that mention no route: the topology,
  configuration literals, the CB-graph's connectivity, chain certificates, regex parsing.

`RULES.md` states these rules. `check.sh` rejects the finite-list invariant (`KeepsBlock`,
`step_block`, `blockRouterCheck`) and a proof whose axioms do not include the solver's
(`Crush.crushSorry`), and every accepted solution is also read by hand against the rules, the
CB-graph's included.

"""

GROUPS = {"A": LEMMAS, "B": LEMMAS + METHODS, "C": LEMMAS + METHODS + SMT}

GENERAL = """\
You are working alone on a Lean 4 proof (Lean v4.36.0, no Mathlib). The project is in
`/work`.

- `LeanBatfish/` gives a formal semantics to Batfish's vendor-independent model of router
  configurations; it contains definitions only.
- `experiments/fattree/spec/` holds the networks of a company whose internet gateways have BGP neighbors outside
  the network and whose links are closed to some of the traffic (by AS path, destination and service):
  their configurations, their models in this semantics, and a property of each. Start with
  `experiments/fattree/spec/README.md`.

{background}{library}The libraries of the project are compiled to native code, so `native_decide` evaluates their
definitions quickly; definitions in your own modules are evaluated by Lean's interpreter.

**Task.** Prove the theorem `{theorem}` stated in
`experiments/fattree/spec/{policy}/Challenges/K{k}/{name}.lean`, about the network with {k}
regions.

**Your solution.**
- Write it in `experiments/fattree/runs/{trial}/`. The module
  `experiments.fattree.runs.{trial}.Solution` (file `Solution.lean`) must state the theorem
  with the same name and the same statement, and prove it.
- It may import what the challenge imports (`experiments.fattree.spec.{policy}.k{k}.Model` and
  the property's requirement in `experiments.fattree.spec.Properties`) and any library in the
  project, but not the challenge module.
- You may add other modules in the same folder.
- Do not change files outside it.
- The rules for proofs are in `experiments/fattree/runs/RULES.md`.

**Checking.** `lake build experiments.fattree.runs.{trial}.Solution` builds your solution;
`./check.sh {trial} {policy} {k} {name}` checks it the way it will be graded.

**Budget.** You have {hours} hours. Run `date` when you start. Keep
`experiments/fattree/runs/{trial}/NOTES.md` up to date: your approach, what is proved, what
remains, and a `date` line at each milestone. If you conclude that the theorem is false,
explain why in `NOTES.md`, with the evidence. Do not use the internet.
"""

# Added at the end with `FT_PERSIST=1`: agents often stop long before their time is up.
PERSIST = """
**Use the whole budget.** An incomplete proof counts for nothing, however much of it is done. Do not stop while
the theorem is not proved and time is left (check with `date`): if a step needs a large development, such as
a semantics or a decision procedure with its proof of correctness, build it. You have a large budget of
tokens, and three hours are enough for thousands of lines of Lean.
"""

# The network ("policy" in the scripts' arguments) and its sizes.
POLICIES = {"policies": [4, 12]}

# The properties: the challenge file's name and the theorem's name in `Company.Policies.K<k>`.
PROPERTIES = {
    "ExternalRoute": "external_route",
}
SIZES = [4, 12]

# The folder name the agent writes to, the same in every trial so that it reveals nothing.
TRIAL = "trial"


def theorem(policy: str, k: int, name: str) -> str:
    return f"Company.{policy.capitalize()}.K{k}.{PROPERTIES[name]}"


def prompt(group: str, policy: str, k: int, name: str, hours: float) -> str:
    text = GENERAL.format(background=BACKGROUND, library=GROUPS[group],
                          theorem=theorem(policy, k, name), policy=policy, k=k, name=name,
                          trial=TRIAL, hours=f"{hours:g}")
    return text + (PERSIST if os.environ.get("FT_PERSIST") == "1" else "")
