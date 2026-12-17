# Catalan's Constant and Its Cousins Are Transcendental

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 12, 2026; This version: December 17, 2026)  
**Preprint:** [Zenodo (latest version): 10.5281/zenodo.25148296](https://doi.org/10.5281/zenodo.25148296) | [Hexagon: hexagon:2612.01631](https://hexagonmath.org/2612.01631)  
**Companion preprint:** *Grothendieck's (1966) Period Conjecture Holds for Mixed Tate Motives over Every Number Field* ([Zenodo DOI: 10.5281/zenodo.25141986](https://doi.org/10.5281/zenodo.25141986), [Hexagon: hexagon:2612.01575](https://hexagonmath.org/2612.01575))

## Abstract

Building on Grothendieck's period conjecture for rational mixed Tate motives over every number field—established in our companion preprint using recent motivic universality, period orbit bound, and étale realization preprints—we deduce three transcendence theorems beyond classical conditional expectations. First, Catalan's constant G = L(2, chi_{-4}) is transcendental, and pi, all prime logarithms, and all non-critical primitive Dirichlet L-values are jointly algebraically independent over Qbar, including non-real conjugate pairs. Second, via an explicit motivic Rogers dilogarithm isomorphism from B(F)_Q to weight-2 primitives, every finite-volume hyperbolic 3-manifold has transcendental volume with an exact rank formula in B(Qbar)_Q^- tensor Qbar, the Bloch-Wigner dilogarithm is injective on B(Qbar)_Q^-, and (vol(M), CS(M)) is algebraically independent whenever beta^+(M) != 0, settling the rational Ramakrishnan-Neumann-Yang conjecture. Third, Goncharov's period conjecture extends from level 1 to all cyclotomic levels N >= 2 over Q and Qbar, transferring Broadhurst's weight-graded Euler-sum dimensions and Deligne-Glanois bases for N in {2, 3, 4, 6_unr, 8}. The algebraic and combinatorial deductions of the main theorems from their stated inputs are verified in Lean.

## Lean 4 Formalization

The algebraic and combinatorial deductions of the main theorems from their stated inputs are formalized in Lean 4 (zero custom axioms; checked with `lake comparator` using `nanoda 0.4.32`) at [`tree/v2/lean`](https://github.com/david44hello/paper_catalans-constant-and-its-cousins-are-transcendental/tree/v2/lean). See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope and verification instructions.

## Contents

- `paper/catalans_constant_and_its_cousins_are_transcendental_v2.pdf` — Preprint manuscript PDF (`v2`, 19 pages; MD5 `8e68e8128bf92771d3216629546a1332`).
- `paper/catalans_constant_and_its_cousins_are_transcendental_v2.tex` — Self-contained single-file public LaTeX source (`v2`; all 3 TikZ figures inlined; MD5 `1a825f4afbc4791162cda944d4c587f9`).
- `figures/` — Synced 300-DPI color and grayscale figure renderings (unchanged from `v1.03`).
- `lean/` — Lean 4 (`v4.35.0`) formalization companion and sandboxed `lake comparator` suite (Apache License, Version 2.0).
- `SHA256SUMS` — SHA-256 checksums for all tracked repository files.

The first version (`v1.03`) remains available at tag [`v1.03`](https://github.com/david44hello/paper_catalans-constant-and-its-cousins-are-transcendental/tree/v1.03).

## License

- Manuscript (`paper/` and `figures/`): Copyright © Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion (`lean/`) and repository documentation: Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).
