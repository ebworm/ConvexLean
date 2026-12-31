# ConvexLean

Lean 4 formalization and reproducibility artifact accompanying
[Finding largest convex and empty convex subsets in near-quadratic time](https://arxiv.org/abs/2612.43442v1). This repository pins Lean 4.37.0 and Mathlib and
provides the verified definitions, proofs and instruction-count bounds.

- [arXiv v1 theorem correspondence and scope](docs/ArXiv-v1-Coverage.md)
- [Linux reproduction instructions](docs/Reproduce.md)
- [Clean full build](logs/clean-reproduction-r33/build.log) of all 1,276 project modules
- [Axiom audit](logs/clean-reproduction-r33/audit.log) of 1,607 declarations
- [Lean regression](logs/clean-reproduction-r33/lean-regression.log) and [exact-rational regression](logs/clean-reproduction-r33/python-regression.log)
- [Reproduction evidence](verification/r33-clean-reproduction.json) and [package checksums](SHA256SUMS.txt)

Version: [r33-arxiv-v1](https://github.com/ebworm/ConvexLean/releases/tag/r33-arxiv-v1).
Copyright 2026 Shucheng Chi
Code license: [Apache-2.0](LICENSE).
