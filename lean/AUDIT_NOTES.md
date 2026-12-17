# Audit Notes — Catalan's Constant and Its Cousins Are Transcendental (`v1.03`)

## Target Paper Edition
- Title: *Catalan's Constant and Its Cousins Are Transcendental* (Dave Goel, `v1.03`, 19 pp.)
- Frozen TeX MD5: `4acd6bd4276a9e1c0dede382c1ade55a`
- Frozen PDF MD5: `ff1beb486d1c19d7a51f4a839244acff`
- Zenodo: `10.5281/zenodo.25148297` · Hexagon: `2612.01631`

## Summary of Verification Scope
- **26 / 26** frozen theorems in `CatalanTranscendence/Paper/Statements.lean` are proved with **0 `sorry`**, **0 custom axioms** (every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`), and **0 compiler warnings** under Lean `v4.35.0` (`module` mode).
- **11 theorems are 100% unconditional** from Mathlib alone:
  - `lemma_3_1_part1`, `lemma_3_1_part2`, `lemma_3_1_part3` (full Gauss-sum orthogonality + norm `N`, uniform Abel summation for conditional `Li_1` and `L(1, χ)` convergence, and conjugate-symmetrized identity)
  - `lemma_4_1_step2_rogers_coproduct`, `lemma_4_1_step4_regulator_cancellation`, `lemma_4_1_descent_and_iso` (exact `3 × 3` unipotent Rogers coproduct + Bloch-kernel additivity, complex log-wedge cancellation modulo `π² ℚ`, and Borel-regulator quotient descent/isomorphism)
  - `example_4_4_figure_eight` (Bloch--Wigner duplication arithmetic)
  - `example_4_5_weeks_cubic_and_s3` (irreducibility of `X³ - X + 1` over `ℚ`, discriminant `-23`, and `S_3` transposition sign vanishing)
  - `table_2_basis_counts`, `table_2_hilbert_series` (exact `Fintype` bijections for `F_{w+1}, 2^w, 2^w, F_{w+1}, 3^w` and all 9 `PowerSeries ℚ` Hilbert-series / unipotent-Tate factorizations)
  - `sec5_weight1_cmzv_identities` (exact principal-branch complex log identity for `N ≥ 3` and `N = 6`)
- **15 theorems are hypothesis-parametrized (`PROVED GIVEN ...`)** on explicit hypothesis structures in `CatalanTranscendence/Defs/Core.lean` (with all field-indexed inputs scoped strictly to number fields `[FiniteDimensional ℚ F]`), with zero custom `axiom` declarations.

## Classification of Explicit External Inputs & Internal Bridges
1. **External Preprint Input (`CompanionGoe26aInput`, and `perQbar_injective` inside `CMZVLevelData`):**
   - Source: D. Goel, *Grothendieck's (1966) Period Conjecture Holds for Mixed Tate Motives over Every Number Field*, December 2026 (`hexagon:2612.01575`, Zenodo `25141986`, `[Goe26a, Thm. 1.1 & Cor. 1.3]`), inheriting preprints **M1** (`[KRS26a, KRS26b, CMRR, Gon19]`), **P1** (`[OAI-Mon]`), and **R1** (`[OAI-OZ]`).
   - Exact scope: `CompanionGoe26aInput` states `[Goe26a, Cor. 1.3]` strictly for **rational** `ℚ`-linearly independent classes `{e_{k,j}} ⊂ V_k(F)` over `ℚ̄(π)` plus transcendence of `π` over `ℚ̄` (also classical Lindemann `[Lan66]`, ). All `ℚ̄`-linear basis extensions, affine shifts/rescalings, and adjoining `π` are proved unconditionally in `Proofs/PrimitiveAlgebra.lean`.
2. **Classical Literature Inputs:**
   - `DirichletMotivicInput`: `[DG05, journal §1.6 (1.6.9)–(1.6.12), §1.7 (Kummer), journal Prop. 1.9(i), arXiv §§5.16–5.17, Prop. 6.6, §§6.7–6.11]`, `[Bor77]` (depth-1 cyclotomic polylogarithm and Kummer classes in `V_k(F)` for number fields `F`).
   - `BlochRegulatorInput` & `HyperbolicManifoldData`: `[NY95, Prop. 2.1, p. 6]` (Bloch Galois descent via `K_3`-transfer), `[NY99, Thms. 1.1–1.3, Cor. 6.2, §7, Thm. 9.1]`, `[Sus90, Thm. 5.2]`, `[Bor77/80]`.
   - `CMZVLevelData` (pullback & grading parts): `[DM82, Prop. 2.21(a)]` (faithful flatness of Tannakian restriction), `[DG05, arXiv Prop. 2.10]` (de Rham base change), `[Del10, Thm. 6.1 & §7]`, `[Gla16, (1.7), Lem. 2.1, Thm. 4.3, Cor. 1.1–1.2]`.
3. **PAPER-SPECIFIC INTERNAL BRIDGE (`MotivicRogersBridge` — NOT classified as a external theorem):**
   - `MotivicRogersBridge` explicitly assumes the motivic Rogers isomorphism `Ψ_F : B(F)_ℚ ≃ₗ[ℚ] V_2(F)` and the normalized period comparison `per(Ψ_F(x)) ≡ 2π² ρ(x) (mod π² ℚ)`, isolating the unformalized motivic fundamental groupoid / `MTM_ℚ(F)` assembly of Lemma 4.1. While Steps 2, 4, and the Borel-regulator quotient descent/isomorphism are proved unconditionally (`lemma_4_1_step2_rogers_coproduct`, `lemma_4_1_step4_regulator_cancellation`, `lemma_4_1_descent_and_iso`), downstream Section 4 theorems (`lemma_4_2_conjugation_separation`, `thm_1_2_part1_exact_rank`, `thm_1_2_part2_volumes_and_D2`, `thm_1_2_part3_cs_and_rny`, `example_4_5_triad_independence`) explicitly list `MotivicRogersBridge` among their hypotheses. (`example_4_3_whitehead` uses only `BlochRegulatorInput` and anti-invariance `c(β) = -β`.)

## Honest Scope Boundaries
- **Section 5 CMZVs:** `CMZVLevelData` models `H_N` and `O_MTM` as abstract `ℚ`-algebras with a direct-sum decomposition of `H_N` by weight, an injective pullback `H_N ↪ O_MTM`, and an injective `ℚ̄`-period map. `thm_1_3_part1_period_iso`, `thm_1_3_part2_deligne_bases`, and `thm_1_3_part3_galois_descent_transfer` formalize the algebraic isomorphism and basis/descent transfer from `E ⊗_ℚ H_N` onto the numerical period image `E · per(H_N) ⊂ ℂ` for `E ∈ {ℚ, ℚ̄}`. Identifying the period images of motivic CMZV generators with concrete analytic nested sums belongs to the motivic CMZV literature (`[Del10, Gla16]`); the explicit weight-1 complex-logarithm identities (`sec5_weight1_cmzv_identities`) and all Table 2 enumerations/Hilbert series (`table_2_basis_counts`, `table_2_hilbert_series`) are proved unconditionally.
- **Examples 4.3–4.5:** The algebraic deductions (`c(β) = -β ⇒ β⁺ = 0 ∧ CS ∈ π² ℚ`, duplication `2 D_2(ζ_6) = 3 D_2(ζ_3)`, irreducibility and discriminant `-23` of `X³ - X + 1`, `S_3`-sign vanishing under transpositions, and `example_4_5_triad_independence` assuming the two separating Galois actions `g1, g2` and `β⁺(W) ≠ 0`) are proved; the classical analytic evaluations `4 D_2(i) = 4 G`, `3 D_2(ζ_3) = (3√3/2) L(2, χ_{-3})`, and topological triangulations of `M_Wh`, `M_{4_1}`, and `W` are cited.
- **Discrepancies with printed `v1.03`:** No mathematical discrepancies were found in the formalized portions of printed `v1.03`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
