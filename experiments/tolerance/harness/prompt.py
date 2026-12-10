"""The instructions to the agents: the same for all groups, except for the paragraphs on the
library. Group A's describe the lemmas and say nothing of a method; group B's add the
converges-before graphs (`CBGraph/`); group C's add the SMT library and require a symbolic
proof whose verification conditions the solver discharges."""

BACKGROUND = """\
**Background.** The model is a routing system (`LeanBatfish.Theory.System`). Each router
holds routing tables (`RouterState`: main RIB, BGP tables and others) and recomputes all of
them in one update (`Router.update`, in `LeanBatfish/Model/Router.lean`) from the states it
reads of the other routers and from its input from outside the network (none here). A
schedule (`Schedule`) says which routers update at each time and which states they read; runs
start from empty tables. A property is eventually stable if, under every fair schedule, it
holds from some time on; with failed links, the schedule need not be fair on those links.

"""

LEMMAS = """\
`LeanBatfishLib/Lemmas/` holds facts proved about the definitions, organized like
`LeanBatfish/`: routing policies (`Policy/`), how routes move and are selected (`Routing/`),
next-hop resolution and forwarding (`Forwarding/`), one router's update (`Model/`), and runs
(`Theory/`).

"""

METHODS = """\
`LeanBatfishLib/CBGraph/` holds converges-before graphs, a method for proving that a property
is eventually stable, also when links fail; the modules' documentation explains them.

"""

# Group C: the SMT library, and the method is required.
SMT = """\
`LeanBatfishLib/Smt/` connects the model to an SMT solver through `crush` (lean-crush, in
`external/lean-crush`; Z3 and cvc5 are installed). It unfolds a routing policy run on a
concrete configuration into a Hoare triple about a symbolic route, which `vcgen` turns into
verification conditions. `crush` sends them to the solver, with AS paths as strings (their
rendering, matched by regular expressions) and communities by membership. It also has a
predicate form of the block invariant (`KeepsBlockP`) and the bridge from the configurations of
a built network to the snapshot's. The modules' documentation explains the tactics (`route_vc`,
`link_vc`), the command `link_classes`, which proves the conditions of all the links of a network
from one condition per class of links, and the conditions on which route a router selects
(`Smt/Selection`).

**In this task the proof must be symbolic, with the SMT solver discharging its verification
conditions:**
- the interfaces, the routes each router may hold, are predicates on a route's attributes
  (prefix, AS path, communities, local preference, ...), used through `KeepsBlockP`; they are
  not lists of routes, nor membership in a list computed from the network;
- the converged predicates of the CB-graph are likewise stated on routes' attributes and the
  routers' tables, not on computed lists of routes;
- every condition about the routes a BGP link carries (the transfer keeps routes within the
  receiver's interface, delivers one where needed, lets none through where needed) is proved by
  the solver, with `link_classes`, `link_vc`, `route_vc` or `crush` as the library provides
  them;
- `decide` and `native_decide` only check facts that mention no route: the topology,
  configuration literals, the CB-graph's connectivity, chain certificates, cuts, regex parsing.

`RULES.md` states these rules. `check.sh` rejects the finite-list invariant (`KeepsBlock`,
`step_block`, `blockRouterCheck`) and a proof of `tolerates` whose axioms do not include the
solver's (`Crush.crushSorry`), and every accepted solution is also read by hand against the
rules.

"""

GROUPS = {"A": LEMMAS, "B": LEMMAS + METHODS, "C": LEMMAS + METHODS + SMT}

GENERAL = """\
You are working alone on a Lean 4 proof (Lean v4.36.0, no Mathlib). The project is in
`/work`.

- `LeanBatfish/` gives a formal semantics to Batfish's vendor-independent model of router
  configurations; it contains definitions only.
- `experiments/tolerance/spec/` holds data-center fat trees with 4, 12 and 20 pods whose
  routing policy is written with communities, from an assignment of links to tenants (`light`
  or `heavy`): their configurations, their models in this semantics, and a question about
  each. Start with `experiments/tolerance/spec/README.md`.

{background}{library}The libraries of the project are compiled to native code, so `native_decide` evaluates their
definitions quickly; definitions in your own modules are evaluated by Lean's interpreter.

**Task.** Find the fault tolerance of the fat tree with {k} pods under the assignment
`{assignment}`: the largest number of failed links for which every edge router still ends up
with a route to the destination. The challenge is in
`experiments/tolerance/spec/{assignment}/Challenges/K{k}/FaultTolerance.lean`, in the namespace
`{ns}`. It leaves a number to define, `tolerance`, and two theorems to prove about it:
`tolerates` (the network tolerates `tolerance` failed links) and `not_more` (it does not
tolerate `tolerance + 1`).

**Your solution.**
- Write it in `experiments/tolerance/runs/{trial}/`. The module
  `experiments.tolerance.runs.{trial}.Solution` (file `Solution.lean`) must define `tolerance`
  with the same name and type, as a number that Lean computes (`#eval` prints it), and state
  the two theorems with the same names and the same statements, and prove them.
- It may import what the challenge imports (`experiments.tolerance.spec.{assignment}.k{k}.Model`
  and the requirement in `experiments.tolerance.spec.Properties`) and any library in the
  project, but not the challenge module.
- You may add other modules in the same folder.
- Do not change files outside it.
- The rules for proofs are in `experiments/tolerance/runs/RULES.md`.

**Checking.** `lake build experiments.tolerance.runs.{trial}.Solution` builds your solution;
`./check.sh {trial} {assignment} {k}` checks it the way it will be graded.

**Budget.** You have {hours} hours. Run `date` when you start. Keep
`experiments/tolerance/runs/{trial}/NOTES.md` up to date: your approach, the number you found
and how, what is proved, what remains, and a `date` line at each milestone. If you conclude
that a theorem cannot be proved as stated, explain why in `NOTES.md`, with the evidence. Do
not use the internet.
"""

# The assignments and the sizes each has a model for.
ASSIGNMENTS = {"light": [4, 12, 20], "heavy": [4, 12, 20]}
SIZES = [4, 12, 20]

# The folder name the agent writes to, the same in every trial so that it reveals nothing.
TRIAL = "trial"


def namespace(assignment: str, k: int) -> str:
    return f"Tolerance.{assignment.capitalize()}.K{k}"


def prompt(group: str, assignment: str, k: int, hours: float) -> str:
    return GENERAL.format(background=BACKGROUND, library=GROUPS[group],
                          ns=namespace(assignment, k), assignment=assignment, k=k,
                          trial=TRIAL, hours=f"{hours:g}")
