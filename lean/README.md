# Lean 4 Formalization — Catalan's Constant and Its Cousins Are Transcendental

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_catalans-constant-and-its-cousins-are-transcendental).

This folder proves all 26 frozen main theorems, lemmas, corollaries, algebraic example deductions,
and Table 2 enumerations/Hilbert series of *Catalan's Constant and Its Cousins Are Transcendental*
in Lean 4 (`v4.35.0`) using zero custom axioms (`[propext, Classical.choice, Quot.sound]` only):
11 results are unconditional from Mathlib alone, and 15 are hypothesis-parametrized on explicit
external inputs (all field-indexed inputs scoped strictly to number fields: `[Goe26a]` + M1/P1/R1, classical
literature `[DG05, Bor77/80, Sus90, NY95, NY99, DM82, Del10, Gla16]`, and the internal Lemma 4.1
motivic bridge `MotivicRogersBridge`).

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the complete breakdown of proved statements, explicit
inputs, and scope boundaries.

## How to verify

Install Lean 4 via `elan` (the toolchain is pinned in `lean-toolchain`), then from `lean/` run:

```bash
./scripts/check.sh
```

Expected final line (following the hygiene pass, full build summary, and `PrintAxioms.lean`
probe output for all 26 theorems):

```text
=== CHECK PASSED ===
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
