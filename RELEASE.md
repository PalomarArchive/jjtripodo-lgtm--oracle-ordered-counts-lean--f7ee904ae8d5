# Release and verification notice

This repository is the released, standalone Lean 4 proof accompanying **Two count windows determine a hidden Markov generator** (John Tripodo, December 2026).

The 37-file protected test snapshot is preserved at commit 5a1abb946e9009ffd7852187d335692655f98379. The only subsequent correction is non-proof formalization.yaml metadata (Apache-2.0 project license and current verification note), SHA256SUMS and this release note. All Lean source, challenge, solution, dependencies and Comparator configuration are byte-identical to the protected run. README describes the earlier staging status; the verification status below supersedes it.

- Lean 4.36.0 and pinned mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- Strict Solution build succeeded (7,664 jobs); seven expected statement-only Challenge holes, none in Solution. The seven configured theorems passed the protected Comparator with network isolation enabled. Paranoid mode also passed the default and paranoid Lean kernels, lean4lean, nanoda, con-leche and con-ron. A sandbox-refusal negative control failed as expected.
- Protected-snapshot SHA256SUMS SHA-256: ab6614fb6c34898d40d7de0590aecd91a77cdd0845346d378d06f80ec1d30b31. The current SHA256SUMS updates only the YAML metadata hash.
- The seven named statements establish exact homogeneous, stationary switched and downstream generator reconstruction and the finite ordinary-count cutoff under the literal finite hidden-state Poisson model. The known state bound N and positive common window durations are required for the finite cutoff. Reporter intensities in each bin are injective and nonnegative; the full stationary switch assumes the first generator's stationary positive start. No finite-sample rate follows from the exact cutoff. Statistical minimax, general multiple-bin and factorial-moment refinements, and EPR corollaries remain outside these seven formal claims.

The work is primarily AI-generated, with John Tripodo as human research director and sole human contributor. None of the contribution has been personally checked and understood by a human. The protected verification above is a local independent run, not a Palomar registry acceptance or novelty determination.

Run `sha256sum -c SHA256SUMS` and the build/Comparator commands in README.md on a sandbox-capable host. Code licensed Apache-2.0; dependencies retain their own licenses.
