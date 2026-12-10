# Dependencies

Lean 4.35.0 and the external package revisions in lake-manifest.json are fixed. Mathlib is pinned to 56a005855ea17e0b0958f73ec801ae140b0a1679. The public packages remain external and are fetched by Lake using their locked revisions.

The vendor tree contains the complete source import closure needed by this library and its checks.

| Directory | Mathematical input |
| --- | --- |
| vendor/orbitalBetaRandomEntireCompat | Orbital beta, Dixon–Anderson kernels, coherent arrays, boundary classification and the OV ensemble compatibility layer |
| vendor/cbetae-moments | Circular integrals, Jack polynomials and differential identities |
| vendor/laguerrePilot | Laguerre and general-beta integration inputs |
| vendor/matrixBougerol | Matrix and eigenvalue-law definitions required transitively |
| vendor/cauchyMoments | Chamber integration and scalar Cauchy moment identities |

The namespace and module paths of these sources are preserved. Lake uses relative path dependencies inside vendor, including the orbital package's compatibility subdirectory. Nested manifests resolve only these local sources and the pinned public packages. Source content identifiers and module counts appear in verification/source.json.

The CBetaE source incorporates the same two compatibility edits used by the library on Lean 4.35.0: the multivariate polynomial Division import and the variable-primality name X_prime. Its local Mathlib requirement is the receiving library's exact pin. No compatibility bootstrap or prebuilt companion artifact is required.

Only modules needed by the receiving mathematical library are bundled. Companion default targets outside that import closure are not release entry points. Build and verification commands start at this package's root.
