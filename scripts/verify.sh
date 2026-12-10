#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
python3 verification/check.py
lake build
lake build Solution
mkdir -p .lake/verification
lake env lean -DautoImplicit=false verification/Check.lean > .lake/verification/check.log 2>&1
lake env lean -DautoImplicit=false verification/CorrespondenceChecks.lean > .lake/verification/correspondence.log 2>&1
lake env lean -DautoImplicit=false comparators/Axioms.lean > .lake/verification/axioms.log 2>&1
python3 verification/check.py --axiom-log .lake/verification/axioms.log
