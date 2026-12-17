# What to Read — Catalan's Constant and Its Cousins Are Transcendental (`v1.03`)

This guide explains the structure, proved theorems, explicit external inputs, and scope boundaries
of the Lean 4 (`v4.35.0`) formalization of *Catalan's Constant and Its Cousins Are Transcendental*
(`v1.03`, TeX MD5 `4acd6bd4276a9e1c0dede382c1ade55a`, PDF MD5 `ff1beb486d1c19d7a51f4a839244acff`).

## What Is Proved
All **26** frozen statements in `CatalanTranscendence/Paper/Statements.lean` are proved in Lean
`v4.35.0` (`module` mode) with **zero `sorry`**, **zero custom axioms** (every theorem depends
strictly on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`), and **zero
warnings**.

- **Section 2 (`Proofs/PrimitiveAlgebra.lean`):** Lemma 2.1 (`lemma_2_1_prim_criterion`) — full
  pure-Mathlib proof transferring rational `Ext¹` period algebraic independence over `ℚ̄(π)`
  (`CompanionGoe26aInput`) via finite rational basis extraction, full-row-rank `ℚ̄`-matrix
  completion, affine rescalings/shifts, and the `MvPolynomial` tower law adjoining `π`.
- **Section 3 (`Proofs/DirichletGaussPolylog.lean`, `Proofs/DirichletLValues.lean`):**
  - **Unconditional:** Lemma 3.1(1)–(3) (`lemma_3_1_part1`, `lemma_3_1_part2`, `lemma_3_1_part3`),
    Gauss-sum orthogonality and `‖τ(χ̄)‖² = N`, uniform Abel summation by parts proving ordered
    convergence of `Li_1(ζ_N^a) = -log(1 - ζ_N^a)` and `L(1, χ)`, primitivity of `χ_{-4}`, and
    `catalanG = L(2, χ_{-4})`.
  - **Given explicit inputs:** Lemma 3.2 (`lemma_3_2_galois_nonvanishing`, all 3 cases), Theorem 1.1
    (`thm_1_1_dirichlet_independence`), Corollary 1.1(1) (`thm_1_1_part1_catalan`), and Corollary
    1.1(2) (`thm_1_1_part2_conjugate_pairs`, both `(L(k, χ), L(k, χ̄))` and `(Re L(k, χ), Im L(k, χ))`
    over `ℚ̄(π)`).
- **Section 4 (`Proofs/BlochHyperbolic.lean`):**
  - **Unconditional:** Lemma 4.1 Steps 2 & 4 algebraic identities (`lemma_4_1_step2_rogers_coproduct`,
    `lemma_4_1_step4_regulator_cancellation`, `lemma_4_1_descent_and_iso`), Example 4.4 duplication
    arithmetic (`example_4_4_figure_eight`), and Example 4.5(a) irreducibility/discriminant `-23` of
    `X³ - X + 1` and `S_3` transposition sign vanishing (`example_4_5_weeks_cubic_and_s3`).
  - **Given `BlochRegulatorInput` + anti-invariance (`c(β) = -β`, no Rogers bridge):** Example 4.3
    (`example_4_3_whitehead`).
  - **Given explicit inputs + `MotivicRogersBridge`:** Lemma 4.2 (`lemma_4_2_conjugation_separation`),
    Theorem 1.2(1) exact common-space rank formula `(1.1)` (`thm_1_2_part1_exact_rank`),
    Theorem 1.2(2) oriented/nonorientable volume transcendence, `D_2` injectivity, and mixed
    rational-scaled volume independence (`thm_1_2_part2_volumes_and_D2`), Theorem 1.2(3) rational
    Ramakrishnan--Neumann--Yang conjecture, `CS(M)/π²` transcendence, Galois descent, and odd-degree
    criterion (`thm_1_2_part3_cs_and_rny`), and Example 4.5(b) triad independence
    (`example_4_5_triad_independence`, assuming the two separating Galois actions `g1, g2` and
    `β⁺(W) ≠ 0`).
- **Section 5 (`Proofs/CyclotomicMZVs.lean`):**
  - **Unconditional:** Table 2 exact basis-tuple enumerations (`table_2_basis_counts`: `F_{w+1}`,
    `2^w`, `2^w`, `F_{w+1}`, `3^w`), Table 2 `PowerSeries ℚ` Hilbert series and unipotent-Tate
    factorizations (`table_2_hilbert_series`), and weight-1 principal-branch complex log identities
    (`sec5_weight1_cmzv_identities`).
  - **Given explicit inputs:** Theorem 1.3(1) period algebra isomorphisms over `ℚ` and `ℚ̄` onto
    period images, direct-sum weight grading, and equal finranks (`thm_1_3_part1_period_iso`),
    Theorem 1.3(2) Deligne--Glanois basis transfer (`thm_1_3_part2_deligne_bases`), Theorem 1.3(3)
    motivic Galois descent transfer (`thm_1_3_part3_galois_descent_transfer`), and the weight-3 lift
    exclusion (`sec5_weight3_lift_caveat`).

## Explicit Inputs & Honest Scope Boundaries
Every external input is passed transparently as a hypothesis structure in
`CatalanTranscendence/Defs/Core.lean` (zero custom axioms), with all field-indexed inputs
(`MotivicExtSystem`, `DirichletMotivicInput`, `BlochRegulatorInput`, `MotivicRogersBridge`)
scoped strictly to number fields (`[FiniteDimensional ℚ F]`):
- **Cited preprint inputs:** `CompanionGoe26aInput` and `CMZVLevelData.perQbar_injective` — `[Goe26a, Thm. 1.1 & Cor. 1.3]`
  (inheriting preprints **M1** `[KRS26a, KRS26b, CMRR, Gon19]`, **P1** `[OAI-Mon]`,
  **R1** `[OAI-OZ]`); transcendence of `π` over `ℚ̄` is also classical (Lindemann `[Lan66]`).
- **Classical literature inputs:** `DirichletMotivicInput` (`[DG05]`, `[Bor77]`), `BlochRegulatorInput` &
  `HyperbolicManifoldData` (`[NY95, Prop. 2.1]`, `[NY99]`, `[Sus90]`, `[Bor77/80]`), and the
  Tannakian pullback/grading fields of `CMZVLevelData` (`[DM82, Prop. 2.21(a)]`, `[DG05, arXiv Prop. 2.10]`,
  `[Del10]`, `[Gla16]`).
- **PAPER-SPECIFIC INTERNAL BRIDGE (paper-specific interface):**
  `MotivicRogersBridge` assumes the motivic Rogers isomorphism `Ψ_F : B(F)_ℚ ≃ₗ[ℚ] V_2(F)` and
  the normalized period comparison `per(Ψ_F(x)) ≡ 2π² ρ(x) mod π² ℚ`, isolating the unformalized
  motivic fundamental groupoid / `MTM_ℚ(F)` assembly of Lemma 4.1.
- **CMZV period-image scope:** `CMZVLevelData` models `H_N` and `O_MTM` as abstract `ℚ`-algebras
  with a direct-sum decomposition of `H_N` by weight, an injective pullback `H_N ↪ O_MTM`, and an
  injective `ℚ̄`-period map; Section 5 transfers `H_N` and its bases/descents to numerical period
  images `E · per(H_N) ⊂ ℂ`. Identifying motivic generators' period images with analytic nested
  sums belongs to `[Del10, Gla16]`.

## Verification Suite
Verified under Lean `v4.35.0` with `scripts/check.sh`, `PrintAxioms.lean` (26/26 theorems strictly
`[propext, Classical.choice, Quot.sound]`), `lake comparator` (standard and `--paranoid`), and
independent external kernel checkers (`leanchecker`, `leanchecker-paranoid`, `lean4lean`,
`con-leche`, `con-ron`, bundled `nanoda`, and standalone `nanoda 0.4.32`). See `CLAIM_MAP.tsv` and
`AUDIT_NOTES.md` for the full claim-by-claim map.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
