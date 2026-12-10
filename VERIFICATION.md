# Reproducing verification

Run the lightweight source and inventory checks with Python 3.11 or later.

    python3 verification/check.py

This validates the complete file inventory, hashes and executable Lean token contracts, local companion paths, exact public pins, challenge signatures and placeholder isolation. It uses only files in this distribution.

The standard build and exact statement consumers are run by

    bash scripts/verify.sh

The script checks the production library, builds Solution, elaborates verification/Check.lean and verification/CorrespondenceChecks.lean, and audits the axioms of all seven solution statements. The only permitted axioms for these targets are propext, Classical.choice and Quot.sound.

On Linux with Bubblewrap and working user namespaces, run

    bash scripts/verify-comparator.sh
    bash scripts/verify-comparator.sh --independent

The first command runs the four primary groups, covering seven complete statements. The independent option adds the bundled Lean4Lean checker for Proposition 2.2 and also runs Lean's default kernel. These are actual Comparator commands with the default supported sandbox. The challenge modules and solution modules are built and exported separately. Seven intentional theorem holes are confined to comparators/Challenge.lean. There are no definition holes.

If the outer Linux environment cannot mount a nested proc filesystem, the retained rootless Docker arrangement is available with

    bash scripts/verify-cloud.sh /path/to/lean-4.35.0

It uses an offline container with two CPU cores and a 12 GiB memory limit. The toolchain is mounted read-only. Nested namespace permissions enable Comparator's Bubblewrap sandbox. Build the local image from comparators/Dockerfile. Logs go under .lake, and each completed stage records its exit code. Timeout exits are recorded as failures.

See VERIFICATION_REPORT.md for checks actually performed and the scope of historical evidence.
