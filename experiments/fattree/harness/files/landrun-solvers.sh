#!/usr/bin/env bash
# landrun for comparator in group C (`COMPARATOR_LANDRUN`, set by check.sh): the same sandbox,
# in which the build may also run the SMT solvers Z3 and cvc5, which `crush` starts and talks to
# through pipes. Nothing else is added: they read only their input, from the pipe.
set -euo pipefail
exec landrun --rox "$(command -v z3)" --rox "$(command -v cvc5)" "$@"
