# Catalan's Constant and Its Cousins Are Transcendental

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/NMGDJ.HBHWN  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25454585  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25148296  
**Hexagon:** https://hexagonmath.org/2612.01631  
**Companion preprint:** *Grothendieck's (1966) Period Conjecture Holds for Mixed Tate Motives over Every Number Field* ([Zenodo DOI: 10.5281/zenodo.25141986](https://doi.org/10.5281/zenodo.25141986), [Hexagon: hexagon:2612.01575](https://hexagonmath.org/2612.01575))

## Abstract

Building on Grothendieck's period conjecture for rational mixed Tate motives over every number field—established in our companion preprint using recent motivic universality, period orbit bound, and étale realization preprints—we deduce three transcendence theorems beyond classical conditional expectations. First, Catalan's constant G = L(2, chi_{-4}) is transcendental, and pi, all prime logarithms, and all non-critical primitive Dirichlet L-values are jointly algebraically independent over Qbar, including non-real conjugate pairs. Second, via an explicit motivic Rogers dilogarithm isomorphism from B(F)_Q to weight-2 primitives, every finite-volume hyperbolic 3-manifold has transcendental volume with an exact rank formula in B(Qbar)_Q^- tensor Qbar, the Bloch-Wigner dilogarithm is injective on B(Qbar)_Q^-, and (vol(M), CS(M)) is algebraically independent whenever beta^+(M) != 0, settling the rational Ramakrishnan-Neumann-Yang conjecture. Third, Goncharov's period conjecture extends from level 1 to all cyclotomic levels N >= 2 over Q and Qbar, transferring Broadhurst's weight-graded Euler-sum dimensions and Deligne-Glanois bases for N in {2, 3, 4, 6_unr, 8}.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_catalans-constant-and-its-cousins-are-transcendental/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 10 of 26 checked statements are proved unconditionally (Lemma 3.1 parts 1–3, the algebraic Steps 2 and 4 and descent-isomorphism step of Lemma 4.1, the cubic-field and sign arithmetic of Example 4.5, the basis counts and Hilbert series of Table 2, and the weight-1 logarithm identities of Section 5), and 16 (the duplication arithmetic of Example 4.4, Lemma 2.1, Lemma 3.2, Theorem 1.1 and its Catalan and conjugate-pair parts, Lemma 4.2, Theorem 1.2 parts 1–3, Example 4.3, the triad independence of Example 4.5, Theorem 1.3 parts 1–3, and the weight-3 lift caveat of Section 5) are proved from the specialized duplication relation of Example 4.4 for the first statement and, for the other fifteen, the companion mixed-Tate period theorem (Goel, 2026), cited Dirichlet-motive, Bloch-regulator, hyperbolic-manifold, and cyclotomic-motive data (Deligne-Goncharov, Neumann-Yang, Deligne, Glanois), and the motivic Rogers isomorphism and period comparison interface of Lemma 4.1, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The motivic fundamental-groupoid construction of the Rogers isomorphism and period comparison in Lemma 4.1, the analytic identification of motivic generators with nested cyclotomic sums, the classical triangulations and Bloch-invariant placements in Examples 4.3–4.5, and the unconditional statements of Theorems 1.1–1.3 and Lemma 4.2 are not formalized as stated.

## Contents

- `paper/Goel_catalans_constant_and_its_cousins_are_transcendental_v3.pdf` — Preprint manuscript PDF (`v3`, 19 pages).
- `paper/Goel_catalans_constant_and_its_cousins_are_transcendental_v3.tex` — Self-contained single-file public LaTeX source (`v3`; all 3 TikZ figures inlined).
- `figures/` — Synced 300-DPI color and grayscale figure renderings.
- `lean/` — Lean 4 (`v4.35.0`) formalization companion and `lake comparator` suite (pinned at tag [`v2`](https://github.com/david44hello/paper_catalans-constant-and-its-cousins-are-transcendental/tree/v2/lean)).

## License

- Manuscript (`paper/` and `figures/`): Copyright © Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion (`lean/`) and repository documentation: Copyright © Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-24 01:00:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981373** (`2026-12-24 01:36:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
