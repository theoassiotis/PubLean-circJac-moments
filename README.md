# Circular Jacobi β-ensemble characteristic-polynomial moments

Lean 4 formalisation of *Convergence and an explicit formula for the joint moments of the Circular Jacobi β-Ensemble characteristic polynomial* by Theodoros Assiotis, Mustafa Alper Gunes and Arun Soor, [arXiv:2110.05406v2](https://arxiv.org/abs/2110.05406v2), 24 April 2022.

The library proves the finite Cayley-transform moment identity, normalization asymptotics, convergence and the explicit even-moment formula of Theorem 1.1, positivity in Corollary 1.2, and the Laguerre analogue in Proposition 5.1. These statements incorporate the mathematical corrections listed in [CORRECTIONS.md](CORRECTIONS.md). Supporting array, martingale, analytic continuation and Jack-polynomial results are included.

Import CircJacMoments to use the principal declarations CircJacMoments.proposition2_2, proposition2_3, theorem1_1, corollary1_2 and proposition5_1. Their precise scopes and surrounding omissions are recorded in [CORRESPONDENCE.md](CORRESPONDENCE.md).

## Build and check

Use the pinned Lean 4.35.0 toolchain and Python 3.11 or later.

    lake build
    python3 verification/check.py
    bash scripts/verify.sh

The last command builds the library and solution module and runs the recorded statement and axiom checks. On Linux with functioning Bubblewrap, run the additional comparisons with

    bash scripts/verify-comparator.sh
    bash scripts/verify-comparator.sh --independent

The independent option repeats Proposition 2.2 with the bundled Lean4Lean checker in addition to Lean's kernel. All seven statements are checked by the four primary configurations. Required companion sources are bundled. Only pinned public dependencies need to be downloaded. See [DEPENDENCIES.md](DEPENDENCIES.md) and [VERIFICATION.md](VERIFICATION.md).

[VERIFICATION_REPORT.md](VERIFICATION_REPORT.md) records the clean Cloud build, statement and axiom checks, source-package checks, and the separate historical Comparator and kernel evidence.

## Licence

Apache License 2.0. See [LICENSE](LICENSE), [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md), [REFERENCES.md](REFERENCES.md) and [CITATION.cff](CITATION.cff).
