/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import CatalanTranscendence.Defs.Core
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CatalanTranscendence.Proofs.PrimitiveAlgebra
import CatalanTranscendence.Proofs.DirichletGaussPolylog
import CatalanTranscendence.Proofs.DirichletLValues
import CatalanTranscendence.Proofs.BlochHyperbolic
import CatalanTranscendence.Proofs.CyclotomicMZVs

/-! # Frozen Paper Statements for Catalan's Constant and Its Cousins Are Transcendental

One public theorem per main theorem, lemma, corollary, worked example, and Table 2 verification in
*Catalan's Constant and Its Cousins Are Transcendental*.
Every external cited input is passed as an explicit hypothesis (zero custom declarations), with
UNREFEREED (`[Goe26a]` + M1/P1/R1), REFEREED (`[DG05, Bor77/80, Sus90, NY95, NY99, DM82, Del10,
Gla16]`), and PAPER-SPECIFIC INTERNAL BRIDGE (`MotivicRogersBridge` for Lemma 4.1's motivic
realization) explicitly separated.
-/

@[expose] public section
noncomputable section

namespace CatalanTranscendence.Paper

open scoped TensorProduct Matrix
open Complex Finset CatalanTranscendence

/-! ## Section 2: Lemma 2.1 — Primitive-Extension Algebraic Independence Criterion -/

/-- **Lemma 2.1 (`lem:prim-criterion`):**
Given `[Goe26a, Thm. 1.1(2) & Cor. 1.3]` (`CompanionGoe26aInput`, UNREFEREED), for any number
field `F ⊂ ℂ`, finitely many positive weights `k ∈ S`, finite `ℚ̄`-linearly independent subsets
`S_k ⊂ ℚ̄ ⊗_ℚ V_k(F)`, period representatives `α_v` of `per(v) mod T^k ℚ̄`, scalars `λ_v ∈ ℚ̄ˣ`
and `c_v ∈ ℚ̄`, the family `{π} ∪ {λ_v α_v + c_v T^k}` is algebraically independent over `ℚ̄`. -/
theorem lemma_2_1_prim_criterion
    (E : MotivicExtSystem)
    (hGoe : CompanionGoe26aInput E)
    (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k)
    (ι : S → Type) [∀ k : S, Finite (ι k)]
    (v : (k : S) → ι k → Qbar ⊗[ℚ] E.V F k.1)
    (hv : ∀ k : S, LinearIndependent Qbar (v k))
    (α : (k : S) → ι k → ℂ)
    (hα : ∀ (k : S) (i : ι k), ModTkQbar k.1 (α k i) (E.zPerQbar F k.1 (v k i)))
    (lam : (k : S) → ι k → Qbar)
    (hlam : ∀ (k : S) (i : ι k), lam k i ≠ 0)
    (c : (k : S) → ι k → Qbar) :
    AlgebraicIndependent Qbar
      (fun o : Option ((k : S) × ι k) =>
        Option.elim o (Real.pi : ℂ)
          (fun p => (lam p.1 p.2 : ℂ) * α p.1 p.2 + (c p.1 p.2 : ℂ) * T_const ^ p.1.1)) :=
  Proofs.lemma_2_1_prim_criterion_proved E hGoe F S hS ι v hv α hα lam hlam c

/-! ## Section 3: Lemma 3.1, Lemma 3.2, and Theorem 1.1 (Catalan's Constant & Dirichlet L-Values) -/

/-- **Lemma 3.1(1) (`lem:gauss-polylog`, UNCONDITIONAL):**
For `N = 1` (`χ = 1`, `k ≥ 2`), `τ(1̄) L(k, 1) = ζ(k) = Li_k(1)`. -/
theorem lemma_3_1_part1 (k : ℕ) (hk : 2 ≤ k) :
    gaussSumC (conjChar (1 : DirichletCharacter ℂ 1)) *
      (1 : DirichletCharacter ℂ 1).LFunction (k : ℂ) = riemannZeta (k : ℂ) ∧
    riemannZeta (k : ℂ) = polylog k 1 :=
  Proofs.lemma_3_1_part1_proved k hk

/-- **Lemma 3.1(2) (`lem:gauss-polylog`, UNCONDITIONAL):**
For every primitive Dirichlet character `χ` of conductor `N ≥ 2` and integer `k ≥ 1`,
`τ(χ̄) L(k, χ) = ∑_{a ∈ (ℤ/Nℤ)ˣ} χ̄(a) Li_k(ζ_N^a)` (with ordered partial-sum convergence
at `k = 1` and absolute convergence for `k ≥ 2`). -/
theorem lemma_3_1_part2
    {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (k : ℕ) (hk : 1 ≤ k) :
    gaussSumC (conjChar χ) * χ.LFunction (k : ℂ) =
      ∑ a : (ZMod N)ˣ, (conjChar χ) a * polylog k ((zetaN N) ^ a.val.val) :=
  Proofs.lemma_3_1_part2_proved hN χ hχ k hk

/-- **Lemma 3.1(3) (`lem:gauss-polylog`, UNCONDITIONAL):**
Whenever `χ` is primitive of conductor `N ≥ 2` and `χ(-1) = (-1)^{k-1}` (`k ≥ 1`),
`τ(χ̄) L(k, χ) = ½ ∑_{a ∈ (ℤ/Nℤ)ˣ} χ̄(a) (Li_k(ζ_N^a) + (-1)^{k-1} Li_k(ζ_N^{-a}))`. -/
theorem lemma_3_1_part3
    {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (k : ℕ) (hk : 1 ≤ k) (hpar : χ (-1) = (-1 : ℂ) ^ (k - 1)) :
    gaussSumC (conjChar χ) * χ.LFunction (k : ℂ) =
      (1 / 2 : ℂ) * ∑ a : (ZMod N)ˣ,
        (conjChar χ) a *
          (polylog k ((zetaN N) ^ a.val.val) +
            (-1 : ℂ) ^ (k - 1) * polylog k ((zetaN N) ^ ((-a : (ZMod N)ˣ).val.val))) :=
  Proofs.lemma_3_1_part3_proved hN χ hχ k hk hpar

/-- **Lemma 3.2 (`lem:galois-nonvanishing`):**
For every `k ≥ 1` and primitive `χ` of conductor `N ≥ 1` with `(k, χ) ≠ (1, 1)` and
`χ(-1) = (-1)^{k-1}`, there exists a nonzero element `v_{k, χ} ∈ ℚ̄ ⊗_ℚ V_k(ℚ(ζ_N))` in the
`χ`-eigenspace for `Gal(ℚ(ζ_N)/ℚ) ≅ (ℤ/Nℤ)ˣ` whose period satisfies
`per(v_{k, χ}) ≡ τ(χ̄) L(k, χ) (mod T^k ℚ̄)`. -/
theorem lemma_3_2_galois_nonvanishing
    (E : MotivicExtSystem)
    (hD : DirichletMotivicInput E)
    (k : ℕ) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hnc : NonCriticalPair k χ) :
    ∃ v : Qbar ⊗[ℚ] E.V (cycField N) k,
      v ≠ 0 ∧
      (∀ b : (ZMod N)ˣ,
        E.galActQbar (cycField N) k (hD.sigmaCyc N b) v = dirCharToQbar χ b • v) ∧
      ModTkQbar k (E.zPerQbar (cycField N) k v) (gaussSumC (conjChar χ) * χ.LFunction (k : ℂ)) :=
  Proofs.lemma_3_2_galois_nonvanishing_proved E hD k χ hnc

/-- **Theorem 1.1 (`thm:dirichlet`, full joint algebraic independence):**
Given `CompanionGoe26aInput` (UNREFEREED) and `DirichletMotivicInput` (REFEREED), the entire
indexed family `𝒮_Dir = {π} ∪ {log p : p prime} ∪ {L(k, χ) : non-critical primitive}` is
algebraically independent over `ℚ̄`. -/
theorem thm_1_1_dirichlet_independence
    (E : MotivicExtSystem)
    (hGoe : CompanionGoe26aInput E)
    (hD : DirichletMotivicInput E) :
    AlgebraicIndependent Qbar SDirIndex.val :=
  Proofs.thm_1_1_dirichlet_independence_proved E hGoe hD

/-- **Theorem 1.1(1) (Catalan's constant `G = L(2, χ_{-4})`):**
`χ_{-4}` is primitive of conductor `4`, `G = L(2, χ_{-4}) = ∑_{n=0}^∞ (-1)^n/(2n+1)^2` is
transcendental over `ℚ̄`, and `G` appears in the algebraically independent family `𝒮_Dir`
(so `G` is algebraically independent over `ℚ̄` of `π`, all `log p`, all odd `ζ(2m+1)`, and
all other non-critical primitive `L(k, χ)` via `thm_1_1_dirichlet_independence`). -/
theorem thm_1_1_part1_catalan
    (E : MotivicExtSystem)
    (hGoe : CompanionGoe26aInput E)
    (hD : DirichletMotivicInput E) :
    chiNeg4.IsPrimitive ∧
    catalanG = chiNeg4.LFunction 2 ∧
    Transcendental Qbar catalanG ∧
    (∃ idx : NonCriticalIndex, idx.val = catalanG ∧ AlgebraicIndependent Qbar SDirIndex.val) :=
  Proofs.thm_1_1_part1_catalan_proved E hGoe hD

/-- **Theorem 1.1(2) (Non-real conjugate pairs):**
For every non-real primitive Dirichlet character `χ` (`χ ≠ χ̄`) and `k ≥ 1` with
`χ(-1) = (-1)^{k-1}`, the conjugate pair `(L(k, χ), L(k, χ̄))` is algebraically independent
over `ℚ̄(π)`, and hence `(Re L(k, χ), Im L(k, χ))` is algebraically independent over `ℚ̄(π)`. -/
theorem thm_1_1_part2_conjugate_pairs
    (E : MotivicExtSystem)
    (hGoe : CompanionGoe26aInput E)
    (hD : DirichletMotivicInput E)
    (k : ℕ) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hnc : NonCriticalPair k χ) (hnonreal : χ ≠ conjChar χ) :
    AlgebraicIndependent QbarPi
      (fun b : Bool => if b then χ.LFunction (k : ℂ) else (conjChar χ).LFunction (k : ℂ)) ∧
    AlgebraicIndependent QbarPi
      (fun b : Bool => if b then ((χ.LFunction (k : ℂ)).re : ℂ) else ((χ.LFunction (k : ℂ)).im : ℂ)) :=
  Proofs.thm_1_1_part2_conjugate_pairs_proved E hGoe hD k χ hnc hnonreal

/-! ## Section 4: Lemma 4.1 (Algebraic Steps), Lemma 4.2, Theorem 1.2, and Examples 4.3–4.5 -/

/-- **Lemma 4.1, Step 2 (`lem:rogers`, UNCONDITIONAL):**
In the `3 × 3` lower-triangular unipotent polylogarithm matrix group `U(A, B₁, B₂)`,
the Rogers coordinate `R(u) := B₂(u) - ½ A(u) B₁(u)` satisfies the exact alternating reduced
coproduct identity `R(uv) - R(u) - R(v) = ½ (A(u) B₁(v) - B₁(u) A(v))`; consequently, for any
finite `ℚ`-linear combination `∑ c_j R_j` with vanishing wedge sum
`∑ c_j (A_j(u) B_{1,j}(v) - B_{1,j}(u) A_j(v)) = 0`, the combination is additive (primitive,
`\barΔ = 0`). -/
theorem lemma_4_1_step2_rogers_coproduct
    {m : ℕ} (c A_u B1_u B2_u A_v B1_v B2_v : Fin m → ℚ) :
    let Uu : Fin m → Matrix (Fin 3) (Fin 3) ℚ :=
      fun j => Matrix.of ![![1, 0, 0], ![B1_u j, 1, 0], ![B2_u j, A_u j, 1]]
    let Uv : Fin m → Matrix (Fin 3) (Fin 3) ℚ :=
      fun j => Matrix.of ![![1, 0, 0], ![B1_v j, 1, 0], ![B2_v j, A_v j, 1]]
    let Uuv : Fin m → Matrix (Fin 3) (Fin 3) ℚ := fun j => Uu j * Uv j
    let R := fun (M : Matrix (Fin 3) (Fin 3) ℚ) => M 2 0 - (1 / 2 : ℚ) * M 2 1 * M 1 0
    (∀ j, (Uuv j) 2 0 = B2_u j + A_u j * B1_v j + B2_v j) ∧
    (∀ j, R (Uuv j) - R (Uu j) - R (Uv j) = (1 / 2 : ℚ) * (A_u j * B1_v j - B1_u j * A_v j)) ∧
    ((∑ j : Fin m, c j * (A_u j * B1_v j - B1_u j * A_v j) = 0) →
      ∑ j : Fin m, c j * R (Uuv j) =
        (∑ j : Fin m, c j * R (Uu j)) + (∑ j : Fin m, c j * R (Uv j))) :=
  Proofs.lemma_4_1_step2_rogers_coproduct_proved c A_u B1_u B2_u A_v B1_v B2_v

/-- **Lemma 4.1, Step 4 (`lem:rogers`, UNCONDITIONAL):**
Exact complex cancellation identity comparing equation `(4.2)` (`eq:per-rogers`) with
Neumann--Yang's rationalized Bloch regulator `2π² ρ(β)`: substituting
`log_γ(z) = ℓ_z - T r` and `log_γ(1-z) = ℓ_{1-z} - T s`, the `r ℓ_{1-z}` terms cancel identically
and the two expressions agree modulo `π² ℚ`. -/
theorem lemma_4_1_step4_regulator_cancellation
    (L2 lz l1z : ℂ) (r s : ℚ) :
    let logz := lz - T_const * (r : ℂ)
    let log1z := l1z - T_const * (s : ℂ)
    let Rgamma := L2 + (1 / 2 : ℂ) * logz * log1z
    let wedgeTerm := 2 * (Real.pi : ℂ) ^ 2 * (((s : ℂ) * lz - (r : ℂ) * l1z) / T_const)
    let target := L2 - T_const * (s : ℂ) * lz + (1 / 2 : ℂ) * lz * l1z
    ModPiSqQ (Rgamma + wedgeTerm) target :=
  Proofs.lemma_4_1_step4_regulator_cancellation_proved L2 lz l1z r s

/-- **Lemma 4.1, Step 4 Descent & Isomorphism (`lem:rogers`, UNCONDITIONAL):**
If `Ψ̃ : K →ₗ[ℚ] V` intertwines an injective all-embeddings Borel regulator `reg : V →ₗ[ℚ] E_reg`
with a map `D : K →ₗ[ℚ] E_reg` that vanishes on the relation subspace `R ≤ K`, and if
`K ⧸ R` and `V` have equal finite rational dimension with `D` injective on `K ⧸ R`, then `Ψ̃`
descends to a `ℚ`-linear isomorphism `(K ⧸ R) ≃ₗ[ℚ] V`. -/
theorem lemma_4_1_descent_and_iso
    {K V E_reg : Type}
    [AddCommGroup K] [Module ℚ K]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup E_reg] [Module ℚ E_reg]
    (R : Submodule ℚ K) [FiniteDimensional ℚ (K ⧸ R)]
    (PsiTilde : K →ₗ[ℚ] V)
    (reg : V →ₗ[ℚ] E_reg) (hreg : Function.Injective reg)
    (D : K →ₗ[ℚ] E_reg) (hcomp : ∀ x : K, reg (PsiTilde x) = D x)
    (hvanish : ∀ x ∈ R, D x = 0)
    (hD_inj : Function.Injective (R.liftQ D (fun x hx => hvanish x hx)))
    (hdim : Module.finrank ℚ (K ⧸ R) = Module.finrank ℚ V) :
    ∃ Psi : (K ⧸ R) ≃ₗ[ℚ] V, ∀ x : K, Psi (Submodule.Quotient.mk x) = PsiTilde x :=
  Proofs.lemma_4_1_descent_and_iso_proved R PsiTilde reg hreg D hcomp hvanish hD_inj hdim

/-- **Lemma 4.2 (`lem:c-separation`):**
For any conjugation-stable number field `L ⊂ ℂ` and `x ∈ B(L)_ℚ`:
`per(Ψ_L(x⁻)) ≡ i D_2(x) (mod π² ℚ)` and `per(Ψ_L(x⁺)) ≡ Re(2π² ρ(x)) (mod π² ℚ)`.
In particular, for an oriented finite-volume hyperbolic 3-manifold `M` with `k(M) ≤ L`:
`per(Ψ_L(β⁻(M))) ≡ i vol(M) (mod π² ℚ)` and `per(Ψ_L(β⁺(M))) ≡ -CS(M) (mod π² ℚ)`. -/
theorem lemma_4_2_conjugation_separation
    (E : MotivicExtSystem)
    (H : BlochRegulatorInput)
    (hRog : MotivicRogersBridge E H)
    (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (hL : IsConjStable L) :
    (∀ x : H.B L,
      ModPiSqQ (E.zPer L 2 (hRog.Psi L (H.minusPart hL x))) (Complex.I * (H.D2 L x : ℂ)) ∧
      ModPiSqQ (E.zPer L 2 (hRog.Psi L (H.plusPart hL x)))
        (((2 * (Real.pi : ℂ) ^ 2 * H.rhoLift L x).re : ℝ) : ℂ)) ∧
    (∀ (M : HyperbolicManifoldData H) (hML : M.kM ≤ L),
      ModPiSqQ (E.zPer L 2 (hRog.Psi L (H.minusPart hL (H.B_map hML M.betaM))))
        (Complex.I * (M.vol : ℂ)) ∧
      ModPiSqQ (E.zPer L 2 (hRog.Psi L (H.plusPart hL (H.B_map hML M.betaM))))
        (-(M.cs : ℂ))) :=
  Proofs.lemma_4_2_conjugation_separation_proved E H hRog L hL

/-- **Theorem 1.2(1) (`thm:hyperbolic`, exact rank formula `(1.1)`):**
For any finite family of oriented finite-volume hyperbolic 3-manifolds `M_1, ..., M_s` and
primitive odd Dirichlet characters `χ_1, ..., χ_t` (permitting `s = 0`, `t = 0`, and arbitrary
dependencies) inside a common conjugation-stable number field `L`, the transcendence degree over
`ℱ_{wt≠2}` of `ℱ_{wt≠2}(vol(M_1), ..., vol(M_s), L(2, χ_1), ..., L(2, χ_t))` equals the
`ℚ̄`-dimension of the span of `{Ψ(β⁻(M_a)), v_{2, χ_b}}` in `ℚ̄ ⊗_ℚ V_2(L)`. -/
theorem thm_1_2_part1_exact_rank
    (E : MotivicExtSystem)
    (hGoe : CompanionGoe26aInput E)
    (hD : DirichletMotivicInput E)
    (H : BlochRegulatorInput)
    (hRog : MotivicRogersBridge E H)
    {s t : ℕ}
    (M : Fin s → HyperbolicManifoldData H)
    (N : Fin t → ℕ) [∀ b, NeZero (N b)]
    (χ : (b : Fin t) → DirichletCharacter ℂ (N b))
    (hχ : ∀ b, NonCriticalPair 2 (χ b))
    (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (hL : IsConjStable L)
    (hML : ∀ a, (M a).kM ≤ L)
    (hNL : ∀ b, cycField (N b) ≤ L)
    (v2 : (b : Fin t) → Qbar ⊗[ℚ] E.V (cycField (N b)) 2)
    (hv2_per : ∀ b, ModTkQbar 2 (E.zPerQbar (cycField (N b)) 2 (v2 b))
      (gaussSumC (conjChar (χ b)) * (χ b).LFunction 2)) :
    let vals : Fin s ⊕ Fin t → ℂ :=
      Sum.elim (fun a => ((M a).vol : ℂ)) (fun b => (χ b).LFunction 2)
    let vecs : Fin s ⊕ Fin t → Qbar ⊗[ℚ] E.V L 2 :=
      Sum.elim
        (fun a => (1 : Qbar) ⊗ₜ[ℚ] (hRog.Psi L (H.minusPart hL (H.B_map (hML a) (M a).betaM))))
        (fun b => E.baseChangeQbar (hNL b) 2 (v2 b))
    Algebra.trdeg FwtNe2 (IntermediateField.adjoin FwtNe2 (Set.range vals)) =
      (Module.finrank Qbar (Submodule.span Qbar (Set.range vecs)) : Cardinal) :=
  Proofs.thm_1_2_part1_exact_rank_proved E hD
    (Proofs.lemma_2_1_prim_criterion_proved E hGoe)
    (Proofs.lemma_3_2_galois_nonvanishing_proved E hD)
    H hRog M N χ hχ L hL hML hNL v2 hv2_per

/-- **Theorem 1.2(2) (`thm:hyperbolic`, volume transcendence & `D_2` injectivity):**
1. For every oriented finite-volume hyperbolic 3-manifold `M`, `vol(M)` is transcendental over
   `ℱ_{wt≠2}`.
2. For every nonorientable finite-volume hyperbolic 3-manifold `M` (via its oriented double cover),
   `vol(M)` is transcendental over `ℱ_{wt≠2}`.
3. For every conjugation-stable number field `L`, `D_2` is injective on `B(L)_ℚ⁻`.
4. Any `ℚ`-linearly independent finite set of volumes `{q_a · vol(M_a)}` with nonzero rational
   factors `q_a ∈ ℚˣ` (covering mixed orientable `q_a = 1` and nonorientable `q_a = 1/2` families)
   is algebraically independent over `ℱ_{wt≠2}`. -/
theorem thm_1_2_part2_volumes_and_D2
    (E : MotivicExtSystem)
    (hGoe : CompanionGoe26aInput E)
    (hD : DirichletMotivicInput E)
    (H : BlochRegulatorInput)
    (hRog : MotivicRogersBridge E H) :
    (∀ (M : HyperbolicManifoldData H), Transcendental FwtNe2 (M.vol : ℂ)) ∧
    (∀ (M : NonorientableHyperbolicData H), Transcendental FwtNe2 (M.vol : ℂ)) ∧
    (∀ (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (hL : IsConjStable L)
      (x : H.B L), H.B_gal L (conjAut hL) x = -x → H.D2 L x = 0 → x = 0) ∧
    (∀ {s : ℕ} (M : Fin s → HyperbolicManifoldData H) (q : Fin s → ℚ),
      (∀ a, q a ≠ 0) →
      LinearIndependent ℚ (fun a => (q a : ℝ) * (M a).vol) →
      AlgebraicIndependent FwtNe2 (fun a => ((q a : ℂ) * (M a).vol))) :=
  Proofs.thm_1_2_part2_volumes_and_D2_proved E hD
    (Proofs.lemma_2_1_prim_criterion_proved E hGoe)
    (Proofs.lemma_3_2_galois_nonvanishing_proved E hD)
    H hRog

/-- **Theorem 1.2(3) (`thm:hyperbolic`, RNY conjecture, CS transcendence, & Galois descent):**
1. The rationalized Bloch regulator `ρ : B(F)_ℚ → ℂ/ℚ` is injective on every number field `F`.
2. For an oriented finite-volume hyperbolic 3-manifold `M` inside a `c`-stable `L ≥ k(M)`,
   `CS(M) ∈ π² ℚ ↔ β⁺(M) = 0`.
3. Whenever `β⁺(M) ≠ 0`, for EVERY lift `cs' ∈ ℝ` with `ModPiSqQ cs' M.cs`, the pair
   `(vol(M), cs')` is algebraically independent over `ℱ_{wt≠2}` AND `cs' / π²` is transcendental
   over `ℱ_{wt≠2}(vol(M))`.
4. Galois descent criterion: if `k(M) ∩ \overline{k(M)} ⊂ ℝ` (which holds automatically whenever
   `[k(M) : ℚ]` is odd), then `β⁺(M) ≠ 0`. -/
theorem thm_1_2_part3_cs_and_rny
    (E : MotivicExtSystem)
    (hGoe : CompanionGoe26aInput E)
    (hD : DirichletMotivicInput E)
    (H : BlochRegulatorInput)
    (hRog : MotivicRogersBridge E H) :
    (∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (x : H.B F),
      ModQ (H.rhoLift F x) 0 → x = 0) ∧
    (∀ (M : HyperbolicManifoldData H) (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
      (hL : IsConjStable L) (hML : M.kM ≤ L),
      (ModPiSqQ (M.cs : ℂ) 0 ↔ H.plusPart hL (H.B_map hML M.betaM) = 0)) ∧
    (∀ (M : HyperbolicManifoldData H) (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
      (hL : IsConjStable L) (hML : M.kM ≤ L),
      H.plusPart hL (H.B_map hML M.betaM) ≠ 0 →
      ∀ (cs' : ℝ), ModPiSqQ (cs' : ℂ) (M.cs : ℂ) →
        AlgebraicIndependent FwtNe2 (fun b : Bool => if b then (M.vol : ℂ) else (cs' : ℂ)) ∧
        Transcendental (IntermediateField.adjoin FwtNe2 {(M.vol : ℂ)})
          ((cs' : ℂ) / (Real.pi : ℂ) ^ 2)) ∧
    (∀ (M : HyperbolicManifoldData H) (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
      [IsGalois ℚ L] (hL : IsConjStable L) (hML : M.kM ≤ L),
      (∀ z : ℂ, z ∈ M.kM → starRingEnd ℂ z ∈ M.kM → z.im = 0) →
      H.plusPart hL (H.B_map hML M.betaM) ≠ 0) ∧
    (∀ (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K],
      Odd (Module.finrank ℚ K) →
      ∀ z : ℂ, z ∈ K → starRingEnd ℂ z ∈ K → z.im = 0) :=
  Proofs.thm_1_2_part3_cs_and_rny_proved E hD
    (Proofs.lemma_2_1_prim_criterion_proved E hGoe)
    (Proofs.lemma_3_2_galois_nonvanishing_proved E hD)
    H hRog

/-- **Example 4.3 (`ex:whitehead`):**
If `c(β(M)) = -β(M)` (as for the Whitehead link complement `β(M_Wh) = 4[i]`), then
`β⁺(M) = 0` and `CS(M) ∈ π² ℚ`. (Scope note: the classical analytic evaluation
`4 D_2(i) = 4 G` is cited, not re-proved here.) -/
theorem example_4_3_whitehead
    (H : BlochRegulatorInput)
    (M : HyperbolicManifoldData H)
    (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (hL : IsConjStable L) (hML : M.kM ≤ L)
    (hanti : H.B_gal L (conjAut hL) (H.B_map hML M.betaM) = -(H.B_map hML M.betaM)) :
    H.plusPart hL (H.B_map hML M.betaM) = 0 ∧ ModPiSqQ (M.cs : ℂ) 0 :=
  Proofs.example_4_3_whitehead_proved H M L hL hML hanti

/-- **Example 4.4 (`ex:fig8`, UNCONDITIONAL duplication arithmetic):**
From the Bloch--Wigner duplication identity `D_2(ζ_3) = 2 D_2(ζ_6) - 2 D_2(ζ_3)`, we obtain
`2 D_2(ζ_6) = 3 D_2(ζ_3)`. (Together with `example_4_3_whitehead` for `c(β) = -β`, this yields
`β⁺(M_{4_1}) = 0` and `CS(M_{4_1}) ∈ π² ℚ`; the classical analytic identity
`3 D_2(ζ_3) = (3√3/2) L(2, χ_{-3})` is cited, not re-proved here.) -/
theorem example_4_4_figure_eight
    (d3 d6 : ℝ) (hdup : d3 = 2 * d6 - 2 * d3) :
    2 * d6 = 3 * d3 :=
  Proofs.example_4_4_figure_eight_proved d3 d6 hdup

/-- **Example 4.5(a) (`ex:weeks`, UNCONDITIONAL cubic arithmetic & `S_3`-sign descent):**
1. The Weeks cubic `X³ - X + 1 ∈ ℚ[X]` is irreducible over `ℚ` and has discriminant `-23`.
2. For any transposition `τ ∈ S_3 = Equiv.Perm (Fin 3)` (`sign τ = -1`), any element of the
   sign representation fixed by `τ` is `0` (`(sgn_{S_3})^{⟨τ⟩} = 0`), so in any direct sum
   `sgn_{S_3} ⊕ V_std`, `⟨τ⟩`-invariants have zero `sgn_{S_3}`-component. -/
theorem example_4_5_weeks_cubic_and_s3 :
    Irreducible ((Polynomial.X : Polynomial ℚ) ^ 3 - Polynomial.X + 1) ∧
    (-4 * (-1 : ℤ) ^ 3 - 27 * (1 : ℤ) ^ 2 = -23) ∧
    (∀ (τ : Equiv.Perm (Fin 3)), Equiv.Perm.sign τ = -1 →
      ∀ x : ℚ, ((Equiv.Perm.sign τ : ℤ) : ℚ) * x = x → x = 0) :=
  Proofs.example_4_5_weeks_cubic_and_s3_proved

/-- **Example 4.5(b) (`ex:weeks`, triad algebraic independence from isotypic separation):**
Given a triad `(M_Wh, M_{4_1}, W)` inside a common `c`-stable number field `L` with
`β⁺(W) ≠ 0` and automorphisms `g1, g2 ∈ Aut(L/ℚ)` realizing the `C_2 × C_2` isotypic
character separation `(sgn, 1, 1)`, `(1, sgn, 1)`, `(1, 1, V_std)`, the four numbers
`{vol(M_Wh), vol(M_{4_1}), vol(W), CS(W)}` are algebraically independent over `ℱ_{wt≠2}`. -/
theorem example_4_5_triad_independence
    (E : MotivicExtSystem)
    (hGoe : CompanionGoe26aInput E)
    (hD : DirichletMotivicInput E)
    (H : BlochRegulatorInput)
    (hRog : MotivicRogersBridge E H)
    (M_Wh M_41 W : HyperbolicManifoldData H)
    (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (hL : IsConjStable L)
    (hWh : M_Wh.kM ≤ L) (h41 : M_41.kM ≤ L) (hW : W.kM ≤ L)
    (g1 g2 : L ≃ₐ[ℚ] L)
    (hg1_Wh : H.B_gal L g1 (H.minusPart hL (H.B_map hWh M_Wh.betaM)) =
      -(H.minusPart hL (H.B_map hWh M_Wh.betaM)))
    (hg1_41 : H.B_gal L g1 (H.minusPart hL (H.B_map h41 M_41.betaM)) =
      H.minusPart hL (H.B_map h41 M_41.betaM))
    (hg1_Wm : H.B_gal L g1 (H.minusPart hL (H.B_map hW W.betaM)) =
      H.minusPart hL (H.B_map hW W.betaM))
    (hg1_Wp : H.B_gal L g1 (H.plusPart hL (H.B_map hW W.betaM)) =
      H.plusPart hL (H.B_map hW W.betaM))
    (hg2_Wh : H.B_gal L g2 (H.minusPart hL (H.B_map hWh M_Wh.betaM)) =
      H.minusPart hL (H.B_map hWh M_Wh.betaM))
    (hg2_41 : H.B_gal L g2 (H.minusPart hL (H.B_map h41 M_41.betaM)) =
      -(H.minusPart hL (H.B_map h41 M_41.betaM)))
    (hg2_Wm : H.B_gal L g2 (H.minusPart hL (H.B_map hW W.betaM)) =
      H.minusPart hL (H.B_map hW W.betaM))
    (hg2_Wp : H.B_gal L g2 (H.plusPart hL (H.B_map hW W.betaM)) =
      H.plusPart hL (H.B_map hW W.betaM))
    (hWp : H.plusPart hL (H.B_map hW W.betaM) ≠ 0) :
    AlgebraicIndependent FwtNe2
      (![((M_Wh.vol : ℂ)), ((M_41.vol : ℂ)), ((W.vol : ℂ)), ((W.cs : ℂ))]) :=
  Proofs.example_4_5_triad_independence_proved E hD
    (Proofs.lemma_2_1_prim_criterion_proved E hGoe)
    (Proofs.lemma_3_2_galois_nonvanishing_proved E hD)
    H hRog M_Wh M_41 W L hL hWh h41 hW g1 g2
    hg1_Wh hg1_41 hg1_Wm hg1_Wp hg2_Wh hg2_41 hg2_Wm hg2_Wp hWp

/-! ## Section 5: Theorem 1.3 (Cyclotomic MZVs, Table 2 Dimensions & Hilbert Series, Descents) -/

/-- **Theorem 1.3(1) (`thm:cmzv`, Goncharov's period conjecture over `ℚ` and `ℚ̄`):**
For every CMZV level data `D` (combining `[DM82, Prop. 2.21(a)]` + `[DG05, arXiv Prop. 2.10]`
with UNREFEREED `[Goe26a, Thm. 1.1]`):
1. `per_ℚ : H_N ≃ₐ[ℚ] 𝒵_N` and `per_{ℚ̄} : ℚ̄ ⊗_ℚ H_N ≃ₐ[ℚ̄] ℚ̄ · 𝒵_N` are algebra isomorphisms
   onto the numerical period images.
2. Both `𝒵_N = ⨁_w 𝒵_{N,w}` and `ℚ̄ · 𝒵_N = ⨁_w (ℚ̄ · 𝒵_{N,w})` are internal direct sums
   (no nontrivial `ℚ`- or `ℚ̄`-linear relations across distinct weights).
3. For every weight `w ≥ 0`, `finrank ℚ 𝒵_{N,w} = finrank ℚ̄ (ℚ̄ · 𝒵_{N,w}) = finrank ℚ H_{N,w}`. -/
theorem thm_1_3_part1_period_iso (D : CMZVLevelData) :
    (Function.Bijective D.perH_Q.rangeRestrict ∧
     Function.Bijective D.perH_Qbar.rangeRestrict) ∧
    (DirectSum.IsInternal D.ZNw_Q ∧ DirectSum.IsInternal D.ZNw_Qbar) ∧
    (∀ w : ℕ,
      Module.finrank ℚ (D.ZNw_Q w) = Module.finrank ℚ (D.Hw w) ∧
      Module.finrank Qbar (D.ZNw_Qbar w) = Module.finrank ℚ (D.Hw w)) :=
  Proofs.thm_1_3_part1_period_iso_proved D

/-- **Theorem 1.3(2) (`thm:cmzv`, Deligne--Glanois basis transfer):**
For any Deligne level `lvl ∈ {2, 3, 4, 6_unr, 8}` and weight `w ≥ 0`, if `b_w` is a `ℚ`-basis
of `H_{N,w}` indexed by `DeligneBasisIdx lvl w` (`[Del10, Thm. 6.1 & §7]`, `[Gla16, Cor. 1.1–1.2]`),
then its numerical image under `per` is both a `ℚ`-basis of `𝒵_{N,w}` and a `ℚ̄`-basis of
`ℚ̄ · 𝒵_{N,w}`, of exact dimension `deligneDim lvl w`. -/
theorem thm_1_3_part2_deligne_bases
    (D : CMZVLevelData) (lvl : DeligneLevel) (w : ℕ)
    (b : Module.Basis (DeligneBasisIdx lvl w) ℚ (D.Hw w)) :
    (LinearIndependent ℚ (fun i => D.perH_Q.rangeRestrict (b i).1) ∧
      Submodule.span ℚ (Set.range (fun i => D.perH_Q.rangeRestrict (b i).1)) = D.ZNw_Q w) ∧
    (LinearIndependent Qbar (fun i => D.perH_Qbar.rangeRestrict ((1 : Qbar) ⊗ₜ[ℚ] (b i).1)) ∧
      Submodule.span Qbar (Set.range (fun i => D.perH_Qbar.rangeRestrict ((1 : Qbar) ⊗ₜ[ℚ] (b i).1))) =
        D.ZNw_Qbar w) ∧
    Module.finrank ℚ (D.ZNw_Q w) = deligneDim lvl w ∧
    Module.finrank Qbar (D.ZNw_Qbar w) = deligneDim lvl w :=
  Proofs.thm_1_3_part2_deligne_bases_proved D lvl w b

/-- **Table 2 Basis Enumeration (`tab:deligne-bases`, UNCONDITIONAL):**
For every Deligne level `lvl ∈ {2, 3, 4, 6_unr, 8}` and every weight `w ≥ 0`, the explicit
Table 2 tuple set `DeligneBasisIdx lvl w` is finite with exact cardinality `deligneDim lvl w`
(`F_{w+1}`, `2^w`, `2^w`, `F_{w+1}`, `3^w`). -/
theorem table_2_basis_counts (lvl : DeligneLevel) (w : ℕ) :
    ∃ _ : Fintype (DeligneBasisIdx lvl w),
      Nat.card (DeligneBasisIdx lvl w) = deligneDim lvl w :=
  Proofs.table_2_basis_counts_proved lvl w

/-- **Table 2 Hilbert Series & Unipotent-Tate Factorizations (`tab:deligne-bases`, UNCONDITIONAL):**
In `ℚ⟦t⟧`, the Hilbert series `∑_{w ≥ 0} d_w^N t^w` satisfy both the exact rational generating
function identities of Table 2 (`(1 - t - t²) H_2 = 1`, `(1 - 2t) H_3 = 1`, `(1 - 2t) H_4 = 1`,
`(1 - t - t²) H_{6_unr} = 1`, `(1 - 3t) H_8 = 1`) and the exact unipotent-quotient-times-Tate
factorizations from the proof of Theorem 1.3(2) (`[Gla16, Lem. 2.1 & p. 8]`). -/
theorem table_2_hilbert_series :
    ((1 - PowerSeries.X - PowerSeries.X ^ 2) * deligneHilbertSeries .N2 = 1) ∧
    ((1 - 2 * PowerSeries.X) * deligneHilbertSeries .N3 = 1) ∧
    ((1 - 2 * PowerSeries.X) * deligneHilbertSeries .N4 = 1) ∧
    ((1 - PowerSeries.X - PowerSeries.X ^ 2) * deligneHilbertSeries .N6unr = 1) ∧
    ((1 - 3 * PowerSeries.X) * deligneHilbertSeries .N8 = 1) ∧
    ((1 - PowerSeries.X - PowerSeries.X ^ 2) *
      ((1 - PowerSeries.X ^ 2) * deligneHilbertSeries .N2) = 1 - PowerSeries.X ^ 2) ∧
    ((1 - 2 * PowerSeries.X) *
      ((1 - PowerSeries.X) * deligneHilbertSeries .N3) = 1 - PowerSeries.X) ∧
    ((1 - PowerSeries.X - PowerSeries.X ^ 2) *
      ((1 - PowerSeries.X) * deligneHilbertSeries .N6unr) = 1 - PowerSeries.X) ∧
    ((1 - 3 * PowerSeries.X) *
      ((1 - PowerSeries.X) * deligneHilbertSeries .N8) = 1 - PowerSeries.X) :=
  Proofs.table_2_hilbert_series_proved

/-- **Theorem 1.3(3) (`thm:cmzv`, numerical transfer of motivic Galois descents):**
For any injective `ℚ`-algebra inclusion `ι : H' →ₐ[ℚ] D.H` (such as the motivic Galois descents
of `[Gla16, §1.2, Figs. 2–4 & Cor. 1.2]`), any `ℚ`-basis `b` of `H'` transfers under `per` to
both a `ℚ`-basis of `per_ℚ(ι(H'))` and a `ℚ̄`-basis of `per_{ℚ̄}(ℚ̄ ⊗_ℚ ι(H'))`. -/
theorem thm_1_3_part3_galois_descent_transfer
    (D : CMZVLevelData)
    {H' : Type} [CommRing H'] [Algebra ℚ H']
    (ι : H' →ₐ[ℚ] D.H) (hι : Function.Injective ι)
    {I : Type} (b : Module.Basis I ℚ H') :
    let imQ : Subalgebra ℚ ℂ := (D.perH_Q.comp ι).range
    let imQbar : Subalgebra Qbar ℂ :=
      (D.perH_Qbar.comp (Algebra.TensorProduct.map (AlgHom.id Qbar Qbar) ι)).range
    (LinearIndependent ℚ (fun i => (D.perH_Q.comp ι).rangeRestrict (b i)) ∧
      Submodule.span ℚ (Set.range (fun i => (D.perH_Q.comp ι).rangeRestrict (b i))) =
        (⊤ : Submodule ℚ imQ)) ∧
    (LinearIndependent Qbar
      (fun i => (D.perH_Qbar.comp (Algebra.TensorProduct.map (AlgHom.id Qbar Qbar) ι)).rangeRestrict
        ((1 : Qbar) ⊗ₜ[ℚ] (b i))) ∧
      Submodule.span Qbar
        (Set.range (fun i =>
          (D.perH_Qbar.comp (Algebra.TensorProduct.map (AlgHom.id Qbar Qbar) ι)).rangeRestrict
            ((1 : Qbar) ⊗ₜ[ℚ] (b i)))) =
        (⊤ : Submodule Qbar imQbar)) :=
  Proofs.thm_1_3_part3_galois_descent_transfer_proved D ι hι b

/-- **Section 5 Weight-1 Identities (`sec:cmzv`, UNCONDITIONAL):**
For every `N ≥ 3`, `-log(1 - ζ_N) + log(1 - ζ_N⁻¹) = π i (1 - 2 / N)` with `1 - 2 / N ≠ 0`
(putting `2πi ∈ 𝒵_{N, 1}`), and for `N = 6`, `-log(1 - ζ_6) = i π / 3`. -/
theorem sec5_weight1_cmzv_identities :
    (∀ (N : ℕ), 3 ≤ N →
      -Complex.log (1 - zetaN N) + Complex.log (1 - (zetaN N)⁻¹) =
        (Real.pi : ℂ) * Complex.I * (1 - 2 / (N : ℂ)) ∧
      (1 - 2 / (N : ℂ)) ≠ 0) ∧
    (-Complex.log (1 - zetaN 6) = Complex.I * (Real.pi : ℂ) / 3) :=
  Proofs.sec5_weight1_cmzv_identities_proved

/-- **Section 5 Weight-3 Lift Caveat (`sec:cmzv`, from Theorem 1.1):**
In weight 3 (`2 → 1`), `ζ(3) + (2πi)² log 2 ∉ ℚ · ζ(3)`. -/
theorem sec5_weight3_lift_caveat
    (E : MotivicExtSystem)
    (hGoe : CompanionGoe26aInput E)
    (hD : DirichletMotivicInput E) :
    ∀ q : ℚ, riemannZeta 3 + T_const ^ 2 * Complex.log 2 ≠ (q : ℂ) * riemannZeta 3 :=
  Proofs.sec5_weight3_lift_caveat_proved (Proofs.thm_1_1_dirichlet_independence_proved E hGoe hD)

end CatalanTranscendence.Paper
