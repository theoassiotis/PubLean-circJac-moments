# Verification report

## Historical mathematical verification

The corresponding mathematical source was checked on Lean 4.35.0 before this source package was assembled. The recorded ordinary project build completed 4,870 jobs. All seven solution declarations reported exactly propext, Classical.choice and Quot.sound.

The actual sandboxed Comparator passed four groups covering Proposition 2.2, Proposition 2.3 and Barnes normalization, Theorem 1.1 convergence and explicit even moments with Corollary 1.2, and Proposition 5.1. Each reported statement agreement, the permitted axiom policy and acceptance by Lean's default kernel. A fifth actual comparison added Lean4Lean for Proposition 2.2, where 46,214 exported declarations were checked and accepted.

These outcomes are historical evidence for the preserved executable mathematical source and the original dependency resolution. The package changes the dependency resolution to bundled sources and relocates the Comparator entry points. Fresh compilation of the bundled library is recorded below. Comparator and Lean4Lean have not been rerun for the bundled dependency resolution.

The suitable evidence copies are under verification/evidence. The historical-identity.json record binds the original challenge, solution and axiom probe byte hashes to their packaged token contracts, and records the unchanged comparison configurations and public dependency revisions. The original challenge line-number warnings were omitted from copies of Comparator logs because their source paths have moved. The theorem names, kernel outcomes, exit statuses and other mathematical content are retained. Byte hashes and excerpt descriptions are in verification/evidence/copies.json. Those hashes identify the archived originals without requiring them for local verification.

The initial sandbox launcher failed before theorem judgment because its image lacked a /run/user mount point. That failure is preserved in initial-status.tsv and initial-cayley.log. The successful arrangement supplies that directory and retains Bubblewrap. The evidence records this separately from the accepted solution runs.

## Clean Cloud build — 10 December 2026

The fresh isolated Linux x86_64 checkout was taken from source commit `e8f0681ddb70d6c90433d44f7f54e2431b67af3e`. It initially contained no `.lake` directory or prebuilt receiving-project or companion artifacts. After the comment-syntax repair described below, the library and required bundled companions compiled from their included sources. Successful artifacts produced within this isolated build were retained between attempts. Only caches for the pinned public dependencies were reused; each public dependency checkout was checked at its exact locked revision. No private companion checkout or private compiled artifact was used.

The environment used Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Lake 5.0.0-src+eb6cafb, Python 3.12.14 and `LEAN_NUM_THREADS=2`. Mathlib remains at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Pinned dependencies were materialized with `lake env printenv LEAN_PATH`; its search paths were confined to this checkout, bundled source, pinned public packages and the toolchain.

The initial source-only checker exited 1 because its unfiltered traversal encountered the public Batteries documentation symlink under `.lake`. The checker now applies its existing cache exclusions consistently to symlink, manifest, configuration and link checks. The repair is commit `07f4e507a1b164ad0cf9f36e1f51d48aa2c4e259`. The repair also converts one pre-import module-documentation header in `OrbitalBeta.Draft.Statements` to an ordinary block comment: Lean 4.35 treats the former as a command and rejected the subsequent import. The initial library build exited nonzero for that reason. Executable Lean tokens, theorem statements, proofs, imports, Lake settings and dependency pins are unchanged. Regression checks accept excluded cache contents and reject an owned directory symlink, an unlisted owned file and a missing declared Lean file. Both initial failures remain in the evidence.

The recorded command attempts are listed below, including the two initial failures before repair. Times are wall-clock seconds. The successful library command used the corrected source commit and retained only successful artifacts freshly produced in this isolated build, alongside the permitted public caches.

| Attempt | Command | Exit | Seconds |
| --- | --- | --- | --- |
| dependency-setup | `lake env printenv LEAN_PATH` | 0 | 33.946 |
| initial-source-inventory | `python3 -B verification/check.py` | 1 | 6.596 |
| initial-library-build | `lake --no-cache build` | 1 | 1044.667 |
| library-build | `lake --no-cache build` | 0 | 132.649 |
| source-inventory-final | `python3 -B verification/check.py` | 0 | 7.638 |
| solution-build | `lake --no-cache build Solution` | 0 | 7.257 |
| statement-consumers | `lake env lean -DautoImplicit=false verification/Check.lean` | 0 | 6.157 |
| correspondence-consumers | `lake env lean -DautoImplicit=false verification/CorrespondenceChecks.lean` | 0 | 4.572 |
| solution-axioms | `lake env lean -DautoImplicit=false comparators/Axioms.lean` | 0 | 3.113 |
| axiom-policy | `python3 -B verification/check.py --axiom-log .lake/verification/axioms.log` | 0 | 4.747 |

The main library build passed, Solution compiled, and the existing statement and correspondence consumers elaborated. All seven solution axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. Source checks validated all 781 Lean token contracts, seven challenge signatures, local companion imports and fixed public pins. The seven designated challenge placeholders remain isolated; no Comparator was invoked in this build.

Evidence is under [verification/evidence/cloud-build-20261210](verification/evidence/cloud-build-20261210). [status.json](verification/evidence/cloud-build-20261210/status.json) records the source commits, command statuses, timings and source bindings. All executable mathematical tokens and build configurations match the fresh-checkout source commit; the one comment-delimiter change is recorded separately. [copies.json](verification/evidence/cloud-build-20261210/copies.json) records raw and copied log hashes; only absolute checkout/toolchain prefixes were replaced by placeholders. Historical evidence files and their original outcome qualifications are unchanged.

## Verification scope

The lightweight checker validates the file inventory and hashes, executable Lean contracts, exact challenge signatures, local dependency completeness, pinned public revisions, documentation links and placeholder isolation. This compilation result establishes that the bundled dependency arrangement supplies the inputs used by the built library and consumers.

The historical comparator, axiom and kernel results remain distinguished from this clean build. No new Comparator, Lean4Lean, standalone proof export or independent kernel replay was run. Compilation and source hashing do not independently establish correspondence with the paper; mathematical corrections and coverage remain those in CORRECTIONS.md and CORRESPONDENCE.md. Documentation and evidence additions after the recorded checks do not alter compilation inputs.
