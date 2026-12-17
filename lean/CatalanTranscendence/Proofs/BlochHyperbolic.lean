/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import CatalanTranscendence.Defs.Core
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Flat.Basic

/-! # Section 4 Proofs: Hyperbolic 3-Manifold Volumes, Chern--Simons Invariants, and the Bloch Group

Self-contained proofs for all 11 Section 4 statements of *Catalan's Constant and Its Cousins Are
Transcendental*:
- `lemma_4_1_step2_rogers_coproduct_proved` (unconditional)
- `lemma_4_1_step4_regulator_cancellation_proved` (unconditional)
- `lemma_4_1_descent_and_iso_proved` (unconditional)
- `lemma_4_2_conjugation_separation_proved`
- `thm_1_2_part1_exact_rank_proved` (hypothesis-parametrized on Lemma 2.1 and Lemma 3.2)
- `thm_1_2_part2_volumes_and_D2_proved` (hypothesis-parametrized on Lemma 2.1 and Lemma 3.2)
- `thm_1_2_part3_cs_and_rny_proved` (hypothesis-parametrized on Lemma 2.1 and Lemma 3.2)
- `example_4_3_whitehead_proved` (unconditional on `BlochRegulatorInput`)
- `example_4_4_figure_eight_proved` (unconditional)
- `example_4_5_weeks_cubic_and_s3_proved` (unconditional)
- `example_4_5_triad_independence_proved` (hypothesis-parametrized on Lemma 2.1 and Lemma 3.2)
-/

@[expose] public section
noncomputable section

namespace CatalanTranscendence.Proofs

open scoped TensorProduct Matrix
open Complex Finset CatalanTranscendence

/-! ## Interface abbreviations matching Lemma 2.1 and Lemma 3.2 -/

/-- Exact signature of Lemma 2.1 (`lemma_2_1_prim_criterion E hGoe`). -/
abbrev PrimCriterionHyp (E : MotivicExtSystem) : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    (S : Finset ℕ) (_ : ∀ k ∈ S, 1 ≤ k)
    (ι : S → Type) [∀ k : S, Finite (ι k)]
    (v : (k : S) → ι k → Qbar ⊗[ℚ] E.V F k.1)
    (_ : ∀ k : S, LinearIndependent Qbar (v k))
    (α : (k : S) → ι k → ℂ)
    (_ : ∀ (k : S) (i : ι k), ModTkQbar k.1 (α k i) (E.zPerQbar F k.1 (v k i)))
    (lam : (k : S) → ι k → Qbar)
    (_ : ∀ (k : S) (i : ι k), lam k i ≠ 0)
    (c : (k : S) → ι k → Qbar),
    AlgebraicIndependent Qbar
      (fun o : Option ((k : S) × ι k) =>
        Option.elim o (Real.pi : ℂ)
          (fun p => (lam p.1 p.2 : ℂ) * α p.1 p.2 + (c p.1 p.2 : ℂ) * T_const ^ p.1.1))

/-- Exact signature of Lemma 3.2 (`lemma_3_2_galois_nonvanishing E hD`). -/
abbrev GaloisNonvanishingHyp (E : MotivicExtSystem) (hD : DirichletMotivicInput E) : Prop :=
  ∀ (k : ℕ) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N),
    NonCriticalPair k χ →
    ∃ v : Qbar ⊗[ℚ] E.V (cycField N) k,
      v ≠ 0 ∧
      (∀ b : (ZMod N)ˣ,
        E.galActQbar (cycField N) k (hD.sigmaCyc N b) v = dirCharToQbar χ b • v) ∧
      ModTkQbar k (E.zPerQbar (cycField N) k v) (gaussSumC (conjChar χ) * χ.LFunction (k : ℂ))

/-! ## Lemma 4.1 Algebraic Steps (Unconditional) -/

theorem lemma_4_1_step2_rogers_coproduct_proved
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
        (∑ j : Fin m, c j * R (Uu j)) + (∑ j : Fin m, c j * R (Uv j))) := by
  intro Uu Uv Uuv R
  have h20 : ∀ j, (Uuv j) 2 0 = B2_u j + A_u j * B1_v j + B2_v j := fun j => by
    simp only [Uuv, Uu, Uv, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h21 : ∀ j, (Uuv j) 2 1 = A_u j + A_v j := fun j => by
    simp only [Uuv, Uu, Uv, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h10 : ∀ j, (Uuv j) 1 0 = B1_u j + B1_v j := fun j => by
    simp only [Uuv, Uu, Uv, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hR : ∀ j, R (Uuv j) - R (Uu j) - R (Uv j) =
      (1 / 2 : ℚ) * (A_u j * B1_v j - B1_u j * A_v j) := fun j => by
    simp only [R, h20 j, h21 j, h10 j, Uu, Uv, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  refine ⟨h20, hR, fun hwedge => ?_⟩
  have hdiff : ∑ j : Fin m, c j * (R (Uuv j) - R (Uu j) - R (Uv j)) = 0 := by
    calc ∑ j : Fin m, c j * (R (Uuv j) - R (Uu j) - R (Uv j))
        = ∑ j : Fin m, (1 / 2 : ℚ) * (c j * (A_u j * B1_v j - B1_u j * A_v j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hR j]; ring
      _ = (1 / 2 : ℚ) * ∑ j : Fin m, c j * (A_u j * B1_v j - B1_u j * A_v j) := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [hwedge, mul_zero]
  have hsplit : ∑ j : Fin m, c j * (R (Uuv j) - R (Uu j) - R (Uv j)) =
      (∑ j : Fin m, c j * R (Uuv j)) - (∑ j : Fin m, c j * R (Uu j)) -
        (∑ j : Fin m, c j * R (Uv j)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

theorem lemma_4_1_step4_regulator_cancellation_proved
    (L2 lz l1z : ℂ) (r s : ℚ) :
    let logz := lz - T_const * (r : ℂ)
    let log1z := l1z - T_const * (s : ℂ)
    let Rgamma := L2 + (1 / 2 : ℂ) * logz * log1z
    let wedgeTerm := 2 * (Real.pi : ℂ) ^ 2 * (((s : ℂ) * lz - (r : ℂ) * l1z) / T_const)
    let target := L2 - T_const * (s : ℂ) * lz + (1 / 2 : ℂ) * lz * l1z
    ModPiSqQ (Rgamma + wedgeTerm) target := by
  intro logz log1z Rgamma wedgeTerm target
  refine ⟨-2 * r * s, ?_⟩
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  simp only [Rgamma, wedgeTerm, target, logz, log1z, T_const]
  push_cast
  field_simp [hpi, hI]
  ring_nf
  rw [Complex.I_sq, hI3]
  ring

theorem lemma_4_1_descent_and_iso_proved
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
    ∃ Psi : (K ⧸ R) ≃ₗ[ℚ] V, ∀ x : K, Psi (Submodule.Quotient.mk x) = PsiTilde x := by
  have hker : R ≤ LinearMap.ker PsiTilde := by
    intro x hx
    rw [LinearMap.mem_ker]
    apply hreg
    rw [hcomp x, hvanish x hx, map_zero]
  let PsiBar : (K ⧸ R) →ₗ[ℚ] V := R.liftQ PsiTilde hker
  have hPsiBar_inj : Function.Injective PsiBar := by
    intro y₁ y₂ hy
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective R y₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective R y₂
    apply hD_inj
    change D x₁ = D x₂
    rw [← hcomp x₁, ← hcomp x₂]
    exact congrArg reg hy
  have hPsiBar_surj : Function.Surjective PsiBar :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hPsiBar_inj
  exact ⟨LinearEquiv.ofBijective PsiBar ⟨hPsiBar_inj, hPsiBar_surj⟩, fun x => rfl⟩

/-! ## Helper Congruence & Conjugation Lemmas -/

section CongruenceHelpers

private lemma li_unit {R M : Type*} [DivisionRing R] [AddCommGroup M] [Module R M]
    {v : M} (hv : v ≠ 0) : LinearIndependent R (fun _ : Unit => v) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf u
  simp only [Fintype.sum_unique] at hf
  exact (smul_eq_zero.mp hf).resolve_right hv

private lemma transcendental_of_algIndep_unit {R : Type*} [CommRing R] [Algebra R ℂ]
    {x : ℂ} (h : AlgebraicIndependent R (fun _ : Unit => x)) :
    Transcendental R x := by
  intro ⟨p, hp_ne, hp_eval⟩
  let f : Polynomial R →ₐ[R] MvPolynomial Unit R :=
    Polynomial.aeval (MvPolynomial.X ())
  have hf_eval : MvPolynomial.aeval (fun _ : Unit => x) (f p) = Polynomial.aeval x p := by
    change MvPolynomial.aeval (fun _ : Unit => x) (Polynomial.aeval (MvPolynomial.X ()) p) = _
    rw [← Polynomial.aeval_algHom_apply]
    simp
  have hf_zero : f p = 0 := algebraicIndependent_iff.mp h (f p) (by rw [hf_eval, hp_eval])
  let g : MvPolynomial Unit R →ₐ[R] Polynomial R :=
    MvPolynomial.aeval (fun _ : Unit => (Polynomial.X : Polynomial R))
  have hgf : g (f p) = p := by
    change MvPolynomial.aeval (fun _ : Unit => (Polynomial.X : Polynomial R))
      (Polynomial.aeval (MvPolynomial.X ()) p) = p
    rw [← Polynomial.aeval_algHom_apply]
    simp
  apply hp_ne
  rw [← hgf, hf_zero, map_zero]

private lemma modPiSqQ_refl (z : ℂ) : ModPiSqQ z z := ⟨0, by simp⟩

private lemma modPiSqQ_symm {z w : ℂ} (h : ModPiSqQ z w) : ModPiSqQ w z := by
  rcases h with ⟨q, hq⟩
  exact ⟨-q, by push_cast; linear_combination -hq⟩

private lemma modPiSqQ_trans {a b c : ℂ} (h1 : ModPiSqQ a b) (h2 : ModPiSqQ b c) :
    ModPiSqQ a c := by
  rcases h1 with ⟨q1, hq1⟩
  rcases h2 with ⟨q2, hq2⟩
  exact ⟨q1 + q2, by push_cast; linear_combination hq1 + hq2⟩

private lemma modPiSqQ_of_modQ_mul {z w : ℂ} (h : ModQ z w) :
    ModPiSqQ (2 * (Real.pi : ℂ) ^ 2 * z) (2 * (Real.pi : ℂ) ^ 2 * w) := by
  rcases h with ⟨q, hq⟩
  refine ⟨2 * q, ?_⟩
  push_cast
  calc 2 * (Real.pi : ℂ) ^ 2 * z - 2 * (Real.pi : ℂ) ^ 2 * w
      = 2 * (Real.pi : ℂ) ^ 2 * (z - w) := by ring
    _ = 2 * (Real.pi : ℂ) ^ 2 * (q : ℂ) := by rw [hq]
    _ = 2 * (q : ℂ) * (Real.pi : ℂ) ^ 2 := by ring

private lemma modTkQbar_of_modPiSqQ {z w : ℂ} (h : ModPiSqQ z w) : ModTkQbar 2 z w := by
  rcases h with ⟨q, hq⟩
  refine ⟨(-q / 4 : ℚ), ?_⟩
  have hT2 : T_const ^ 2 = -4 * (Real.pi : ℂ) ^ 2 := by
    simp only [T_const]; ring_nf; rw [Complex.I_sq]; ring
  rw [hT2]
  have hcast : (((-q / 4 : ℚ) : Qbar) : ℂ) = -(q : ℂ) / 4 := by
    change ((algebraMap ℚ Qbar (-q / 4) : Qbar) : ℂ) = -(q : ℂ) / 4
    have : ((algebraMap ℚ Qbar (-q / 4) : Qbar) : ℂ) = algebraMap ℚ ℂ (-q / 4) := rfl
    rw [this, eq_ratCast]; push_cast; ring
  rw [hcast, hq]
  ring

private lemma modTkQbar_refl (k : ℕ) (z : ℂ) : ModTkQbar k z z := ⟨0, by simp⟩

private lemma modTkQbar_symm {k : ℕ} {z w : ℂ} (h : ModTkQbar k z w) : ModTkQbar k w z := by
  rcases h with ⟨c, hc⟩
  exact ⟨-c, by change w - z = (-(c : ℂ)) * T_const ^ k; linear_combination -hc⟩

private lemma modTkQbar_trans {k : ℕ} {a b c : ℂ} (h1 : ModTkQbar k a b) (h2 : ModTkQbar k b c) :
    ModTkQbar k a c := by
  rcases h1 with ⟨c1, hc1⟩
  rcases h2 with ⟨c2, hc2⟩
  exact ⟨c1 + c2, by change a - c = ((c1 : ℂ) + (c2 : ℂ)) * T_const ^ k; linear_combination hc1 + hc2⟩

private lemma modTkQbar_of_modTkQ {k : ℕ} {z w : ℂ} (h : ModTkQ k z w) : ModTkQbar k z w := by
  rcases h with ⟨q, hq⟩
  refine ⟨(q : Qbar), ?_⟩
  have hcast : (((q : Qbar) : ℂ)) = (q : ℂ) := by
    change ((algebraMap ℚ Qbar q : Qbar) : ℂ) = (q : ℂ)
    exact map_ratCast (algebraMap ℚ ℂ) q
  rw [hcast, hq]

private lemma modTkQbar_smul {k : ℕ} {z w : ℂ} (a : Qbar) (h : ModTkQbar k z w) :
    ModTkQbar k ((a : ℂ) * z) ((a : ℂ) * w) := by
  rcases h with ⟨c, hc⟩
  refine ⟨a * c, ?_⟩
  change (a : ℂ) * z - (a : ℂ) * w = ((a : ℂ) * (c : ℂ)) * T_const ^ k
  linear_combination (a : ℂ) * hc

private lemma modTkQbar_add {k : ℕ} {z1 w1 z2 w2 : ℂ}
    (h1 : ModTkQbar k z1 w1) (h2 : ModTkQbar k z2 w2) :
    ModTkQbar k (z1 + z2) (w1 + w2) := by
  rcases h1 with ⟨c1, hc1⟩
  rcases h2 with ⟨c2, hc2⟩
  exact ⟨c1 + c2, by
    change (z1 + z2) - (w1 + w2) = ((c1 : ℂ) + (c2 : ℂ)) * T_const ^ k
    linear_combination hc1 + hc2⟩

private lemma zPerQbar_tmul (E : MotivicExtSystem) (F : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ F] (k : ℕ) (c : Qbar) (v : E.V F k) :
    E.zPerQbar F k (c ⊗ₜ[ℚ] v) = (c : ℂ) * E.zPer F k v :=
  rfl

private lemma baseChangeQbar_period (E : MotivicExtSystem)
    {F₁ F₂ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂]
    (h : F₁ ≤ F₂) (k : ℕ) (v : Qbar ⊗[ℚ] E.V F₁ k) :
    ModTkQbar k (E.zPerQbar F₂ k (E.baseChangeQbar h k v)) (E.zPerQbar F₁ k v) := by
  induction v using TensorProduct.inductionOn with
  | tmul c x =>
    simp only [MotivicExtSystem.baseChangeQbar, LinearMap.baseChange_tmul, zPerQbar_tmul]
    exact modTkQbar_smul c (modTkQbar_of_modTkQ (E.baseChange_period h k x))
  | add v₁ v₂ h₁ h₂ =>
    rw [map_add, map_add, map_add]
    exact modTkQbar_add h₁ h₂

private lemma baseChangeQbar_injective (E : MotivicExtSystem)
    {F₁ F₂ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂]
    (h : F₁ ≤ F₂) (k : ℕ) :
    Function.Injective (E.baseChangeQbar h k) := by
  change Function.Injective (LinearMap.lTensor Qbar (E.baseChange h k))
  exact Module.Flat.lTensor_preserves_injective_linearMap (E.baseChange h k)
    (E.baseChange_injective h k)

private lemma linearIndependent_one_tmul {M : Type*} [AddCommGroup M] [Module ℚ M]
    {ι : Type*} {v : ι → M} (hv : LinearIndependent ℚ v) :
    LinearIndependent Qbar (fun i => (1 : Qbar) ⊗ₜ[ℚ] v i) := by
  let f : (Qbar ⊗[ℚ] Submodule.span ℚ (Set.range v)) →ₗ[Qbar] (Qbar ⊗[ℚ] M) :=
    (Submodule.span ℚ (Set.range v)).subtype.baseChange Qbar
  have hfinj : Function.Injective f := by
    change Function.Injective (LinearMap.lTensor Qbar (Submodule.span ℚ (Set.range v)).subtype)
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  let bv : Module.Basis ι ℚ (Submodule.span ℚ (Set.range v)) := Module.Basis.span hv
  let bQbar : Module.Basis ι Qbar (Qbar ⊗[ℚ] Submodule.span ℚ (Set.range v)) := bv.baseChange Qbar
  have hcomp : (fun i => (1 : Qbar) ⊗ₜ[ℚ] v i) = f ∘ bQbar := by
    funext i
    simp [f, bQbar, bv, Module.Basis.baseChange_apply, LinearMap.baseChange_tmul]
  rw [hcomp]
  exact bQbar.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hfinj)

private lemma conjAut_sq {L : IntermediateField ℚ ℂ} (hL : IsConjStable L) :
    (conjAut hL) * (conjAut hL) = 1 := by
  ext x
  exact Complex.conj_conj x.1

private lemma B_gal_conj_invol (H : BlochRegulatorInput)
    {L : IntermediateField ℚ ℂ} [FiniteDimensional ℚ L] (hL : IsConjStable L) (x : H.B L) :
    H.B_gal L (conjAut hL) (H.B_gal L (conjAut hL) x) = x := by
  have hsq : H.B_gal L (conjAut hL * conjAut hL) x = x := by
    rw [conjAut_sq hL, map_one]; rfl
  simpa [map_mul] using hsq

private lemma B_gal_conj_minusPart (H : BlochRegulatorInput)
    {L : IntermediateField ℚ ℂ} [FiniteDimensional ℚ L] (hL : IsConjStable L) (x : H.B L) :
    H.B_gal L (conjAut hL) (H.minusPart hL x) = -(H.minusPart hL x) := by
  simp only [BlochRegulatorInput.minusPart, map_smul, map_sub, B_gal_conj_invol]
  rw [← neg_sub, smul_neg]

private lemma B_gal_conj_plusPart (H : BlochRegulatorInput)
    {L : IntermediateField ℚ ℂ} [FiniteDimensional ℚ L] (hL : IsConjStable L) (x : H.B L) :
    H.B_gal L (conjAut hL) (H.plusPart hL x) = H.plusPart hL x := by
  simp only [BlochRegulatorInput.plusPart, map_smul, map_add, B_gal_conj_invol, add_comm]

private lemma D2_map_eq (H : BlochRegulatorInput)
    {F₁ F₂ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂]
    (h : F₁ ≤ F₂) (x : H.B F₁) :
    H.D2 F₂ (H.B_map h x) = H.D2 F₁ x := by
  rcases modPiSqQ_of_modQ_mul (H.rhoLift_map h x) with ⟨q, hq⟩
  have hqim : ((q : ℂ) * (Real.pi : ℂ) ^ 2).im = 0 := by
    rw [show (q : ℂ) * (Real.pi : ℂ) ^ 2 = (((q : ℝ) * Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_im]
  have him2 : (2 * (Real.pi : ℂ) ^ 2 * H.rhoLift F₂ (H.B_map h x)).im -
      (2 * (Real.pi : ℂ) ^ 2 * H.rhoLift F₁ x).im = 0 := by
    rw [← Complex.sub_im, hq, hqim]
  simp only [BlochRegulatorInput.D2]
  linarith

private lemma D2_linear_smul (H : BlochRegulatorInput)
    (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (q : ℚ) (x : H.B F) :
    H.D2 F (q • x) = (q : ℝ) * H.D2 F x := by
  simp only [BlochRegulatorInput.D2, map_smul]
  have hsmul : (2 * (Real.pi : ℂ) ^ 2) * (q • H.rhoLift F x) =
      ((q : ℝ) : ℂ) * (2 * (Real.pi : ℂ) ^ 2 * H.rhoLift F x) := by
    rw [Algebra.smul_def, eq_ratCast]
    simp only [Complex.ofReal_ratCast]
    ring
  rw [hsmul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

private lemma D2_linear_add (H : BlochRegulatorInput)
    (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (x y : H.B F) :
    H.D2 F (x + y) = H.D2 F x + H.D2 F y := by
  simp only [BlochRegulatorInput.D2, map_add, mul_add, Complex.add_im]

private lemma D2_linear_sum {ι : Type*} (H : BlochRegulatorInput)
    (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    (s : Finset ι) (f : ι → H.B F) :
    H.D2 F (∑ i ∈ s, f i) = ∑ i ∈ s, H.D2 F (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [BlochRegulatorInput.D2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, D2_linear_add, ih]

private lemma D2_minusPart (H : BlochRegulatorInput)
    {L : IntermediateField ℚ ℂ} [FiniteDimensional ℚ L] (hL : IsConjStable L) (x : H.B L) :
    H.D2 L (H.minusPart hL x) = H.D2 L x := by
  rcases modPiSqQ_of_modQ_mul (H.rhoLift_conj hL x) with ⟨q, hq⟩
  have hreal2pi2 : starRingEnd ℂ (2 * (Real.pi : ℂ) ^ 2) = 2 * (Real.pi : ℂ) ^ 2 := by
    rw [show (2 * (Real.pi : ℂ) ^ 2) = (((2 * Real.pi ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
      Complex.conj_ofReal]
  have hconj_im : (2 * (Real.pi : ℂ) ^ 2 * H.rhoLift L (H.B_gal L (conjAut hL) x)).im =
      -(2 * (Real.pi : ℂ) ^ 2 * H.rhoLift L x).im := by
    have hqim : ((q : ℂ) * (Real.pi : ℂ) ^ 2).im = 0 := by
      rw [show (q : ℂ) * (Real.pi : ℂ) ^ 2 = (((q : ℝ) * Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_im]
    have h1 : (2 * (Real.pi : ℂ) ^ 2 * H.rhoLift L (H.B_gal L (conjAut hL) x) -
        2 * (Real.pi : ℂ) ^ 2 * starRingEnd ℂ (H.rhoLift L x)).im = 0 := by
      rw [hq, hqim]
    rw [Complex.sub_im, ← hreal2pi2, ← map_mul, Complex.conj_im] at h1
    rw [hreal2pi2] at h1
    linarith
  simp only [BlochRegulatorInput.minusPart, D2_linear_smul]
  have hsub : H.D2 L (x - H.B_gal L (conjAut hL) x) =
      H.D2 L x - H.D2 L (H.B_gal L (conjAut hL) x) := by
    simp only [BlochRegulatorInput.D2, map_sub, mul_sub, Complex.sub_im]
  rw [hsub]
  simp only [BlochRegulatorInput.D2, hconj_im]
  push_cast
  ring

private lemma minusPart_ne_zero_of_manifold (H : BlochRegulatorInput)
    (M : HyperbolicManifoldData H) (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (hL : IsConjStable L) (hML : M.kM ≤ L) :
    H.minusPart hL (H.B_map hML M.betaM) ≠ 0 := by
  intro h0
  have hvol : H.D2 L (H.minusPart hL (H.B_map hML M.betaM)) = M.vol := by
    rw [D2_minusPart, D2_map_eq, ← M.vol_eq_D2]
  rw [h0] at hvol
  simp only [BlochRegulatorInput.D2, map_zero, mul_zero, Complex.zero_im] at hvol
  linarith [M.vol_pos]

end CongruenceHelpers

/-! ## Lemma 4.2: Complex-Conjugation Separation -/

theorem lemma_4_2_conjugation_separation_proved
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
        (-(M.cs : ℂ))) := by
  have hpart1 : ∀ x : H.B L,
      ModPiSqQ (E.zPer L 2 (hRog.Psi L (H.minusPart hL x))) (Complex.I * (H.D2 L x : ℂ)) ∧
      ModPiSqQ (E.zPer L 2 (hRog.Psi L (H.plusPart hL x)))
        (((2 * (Real.pi : ℂ) ^ 2 * H.rhoLift L x).re : ℝ) : ℂ) := by
    intro x
    set w : ℂ := 2 * (Real.pi : ℂ) ^ 2 * H.rhoLift L x
    have h1 : ModPiSqQ (E.zPer L 2 (hRog.Psi L x)) w := hRog.Psi_period L x
    have hreal2pi2 : starRingEnd ℂ (2 * (Real.pi : ℂ) ^ 2) = 2 * (Real.pi : ℂ) ^ 2 := by
      rw [show (2 * (Real.pi : ℂ) ^ 2) = (((2 * Real.pi ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
        Complex.conj_ofReal]
    have h2 : ModPiSqQ (E.zPer L 2 (hRog.Psi L (H.B_gal L (conjAut hL) x))) (starRingEnd ℂ w) := by
      refine modPiSqQ_trans (hRog.Psi_period L (H.B_gal L (conjAut hL) x)) ?_
      have hc := modPiSqQ_of_modQ_mul (H.rhoLift_conj hL x)
      simpa only [w, map_mul, hreal2pi2] using hc
    rcases h1 with ⟨q1, hq1⟩
    rcases h2 with ⟨q2, hq2⟩
    constructor
    · refine ⟨(q1 - q2) / 2, ?_⟩
      simp only [BlochRegulatorInput.minusPart, map_smul, map_sub, BlochRegulatorInput.D2]
      have hsmul : ((1 / 2 : ℚ) • (E.zPer L 2 (hRog.Psi L x) -
          E.zPer L 2 (hRog.Psi L (H.B_gal L (conjAut hL) x)))) =
          (1 / 2 : ℂ) * (E.zPer L 2 (hRog.Psi L x) -
            E.zPer L 2 (hRog.Psi L (H.B_gal L (conjAut hL) x))) := by
        rw [Algebra.smul_def, eq_ratCast]; push_cast; rfl
      rw [hsmul]
      have hw : w - starRingEnd ℂ w = 2 * Complex.I * (w.im : ℂ) := by
        apply Complex.ext
        · simp
        · simp; ring
      push_cast
      linear_combination (1 / 2 : ℂ) * (hq1 - hq2) + (1 / 2 : ℂ) * hw
    · refine ⟨(q1 + q2) / 2, ?_⟩
      simp only [BlochRegulatorInput.plusPart, map_smul, map_add]
      have hsmul : ((1 / 2 : ℚ) • (E.zPer L 2 (hRog.Psi L x) +
          E.zPer L 2 (hRog.Psi L (H.B_gal L (conjAut hL) x)))) =
          (1 / 2 : ℂ) * (E.zPer L 2 (hRog.Psi L x) +
            E.zPer L 2 (hRog.Psi L (H.B_gal L (conjAut hL) x))) := by
        rw [Algebra.smul_def, eq_ratCast]; push_cast; rfl
      rw [hsmul]
      have hw : w + starRingEnd ℂ w = 2 * (w.re : ℂ) := by
        apply Complex.ext
        · simp; ring
        · simp
      push_cast
      linear_combination (1 / 2 : ℂ) * (hq1 + hq2) + (1 / 2 : ℂ) * hw
  refine ⟨hpart1, fun M hML => ?_⟩
  have hx := hpart1 (H.B_map hML M.betaM)
  have hD2 : H.D2 L (H.B_map hML M.betaM) = M.vol := by
    rw [D2_map_eq H hML M.betaM, ← M.vol_eq_D2]
  have hreg : ModPiSqQ (2 * (Real.pi : ℂ) ^ 2 * H.rhoLift L (H.B_map hML M.betaM))
      (Complex.I * (M.vol : ℂ) - (M.cs : ℂ)) :=
    modPiSqQ_trans (modPiSqQ_of_modQ_mul (H.rhoLift_map hML M.betaM)) M.ny_reg
  have hre : ModPiSqQ (((2 * (Real.pi : ℂ) ^ 2 * H.rhoLift L (H.B_map hML M.betaM)).re : ℝ) : ℂ)
      (-(M.cs : ℂ)) := by
    rcases hreg with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hre_eq := congrArg Complex.re hq
    have hqre : ((q : ℂ) * (Real.pi : ℂ) ^ 2).re = (q : ℝ) * Real.pi ^ 2 := by
      rw [show (q : ℂ) * (Real.pi : ℂ) ^ 2 = (((q : ℝ) * Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    have hrh : (Complex.I * (M.vol : ℂ) - (M.cs : ℂ)).re = -M.cs := by
      simp
    rw [Complex.sub_re, hrh, hqre] at hre_eq
    have : (((2 * (Real.pi : ℂ) ^ 2 * H.rhoLift L (H.B_map hML M.betaM)).re : ℝ) : ℂ) -
        (-(M.cs : ℂ)) =
        ((((2 * (Real.pi : ℂ) ^ 2 * H.rhoLift L (H.B_map hML M.betaM)).re - (-M.cs) : ℝ)) : ℂ) := by
      push_cast; ring
    rw [this, hre_eq]
    push_cast; ring
  refine ⟨?_, modPiSqQ_trans hx.2 hre⟩
  have h1 := hx.1
  rwa [hD2] at h1

/-! ## Gauss Sum Nonvanishing & Algebraicity (Unconditional) -/

section GaussSumHelpers

private lemma zetaN_mem_Qbar (N : ℕ) [NeZero N] : zetaN N ∈ Qbar :=
  isIntegral_zetaN N

private lemma gaussSumC_mem_Qbar {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    gaussSumC χ ∈ Qbar := by
  unfold gaussSumC
  refine Qbar.sum_mem fun a _ => Qbar.mul_mem (dirChar_mem_Qbar χ a) ?_
  exact Qbar.pow_mem (zetaN_mem_Qbar N) a.val.val

private def stdZModAddChar (N : ℕ) [NeZero N] : AddChar (ZMod N) ℂ where
  toFun a := (zetaN N) ^ a.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [← pow_add]
    have hmod : (a + b).val = (a.val + b.val) % N := ZMod.val_add a b
    rw [hmod]
    have hdiv := Nat.div_add_mod (a.val + b.val) N
    conv_rhs => rw [← hdiv, pow_add, pow_mul, zetaN_pow_eq_one N, one_pow, one_mul]

private lemma gaussSum_eq_gaussSumC {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    gaussSum χ (stdZModAddChar N) = gaussSumC χ := by
  classical
  unfold gaussSum gaussSumC
  let s : Finset (ZMod N) := Finset.univ.image (fun u : (ZMod N)ˣ => (u : ZMod N))
  have hsub : s ⊆ Finset.univ := Finset.subset_univ s
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun u₁ _ u₂ _ h => Units.ext h)]
    rfl
  · intro a _ ha
    have hnu : ¬ IsUnit a := by
      intro hu
      exact ha (Finset.mem_image.mpr ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩)
    rw [MulChar.map_nonunit χ hnu, zero_mul]

private lemma stdZModAddChar_ne_one {N : ℕ} [NeZero N] {c : ZMod N} (hc : c ≠ 0) :
    stdZModAddChar N c ≠ 1 := by
  intro heq
  change (zetaN N) ^ c.val = 1 at heq
  rw [zetaN, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨k, hk⟩
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hmul : (c.val : ℂ) = (k : ℂ) * (N : ℂ) := by
    have h1 : (c.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        ((k : ℂ) * (N : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have h2 := congrArg (fun z => z * (N : ℂ)) hk
      have h3 : (c.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) * (N : ℂ) =
          (c.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [mul_assoc, div_mul_cancel₀ _ hNne]
      rw [h3] at h2
      linear_combination h2
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI) h1
  have hZ : (c.val : ℤ) = k * (N : ℤ) := by exact_mod_cast hmul
  have hcpos : 0 < c.val := Nat.pos_of_ne_zero (fun h0 => hc ((ZMod.val_eq_zero c).mp h0))
  have hclt : c.val < N := ZMod.val_lt c
  have hkpos : 0 < k := by nlinarith
  have hklt : k < 1 := by nlinarith
  omega

private lemma sum_stdZModAddChar_mul {N : ℕ} [NeZero N] (c : ZMod N) :
    (∑ a : ZMod N, stdZModAddChar N (c * a)) = if c = 0 then (N : ℂ) else 0 := by
  split_ifs with hc
  · subst hc
    simp only [zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · have hne : stdZModAddChar N c ≠ 1 := stdZModAddChar_ne_one hc
    have hshift : stdZModAddChar N c * (∑ a : ZMod N, stdZModAddChar N (c * a)) =
        ∑ a : ZMod N, stdZModAddChar N (c * a) := by
      rw [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext a
        rw [← AddChar.map_add_eq_mul, show c + c * a = c * (a + 1) by ring]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun a => stdZModAddChar N (c * a))
    have hmul : (stdZModAddChar N c - 1) * (∑ a : ZMod N, stdZModAddChar N (c * a)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

private lemma gaussSumC_conj_ne_zero {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive) :
    gaussSumC (conjChar χ) ≠ 0 := by
  have hχ_inv : (conjChar χ).IsPrimitive := by
    change (χ⁻¹).IsPrimitive
    rw [DirichletCharacter.isPrimitive_def] at hχ ⊢
    rw [DirichletCharacter.conductor_inv]
    exact hχ
  have hsum : (∑ a : ZMod N, gaussSum (conjChar χ) ((stdZModAddChar N).mulShift a) *
      stdZModAddChar N (-a)) = (N : ℂ) := by
    calc (∑ a : ZMod N, gaussSum (conjChar χ) ((stdZModAddChar N).mulShift a) *
            stdZModAddChar N (-a))
        = ∑ a : ZMod N, ∑ b : ZMod N,
            (conjChar χ) b * stdZModAddChar N ((b - 1) * a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          unfold gaussSum
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [AddChar.mulShift_apply, mul_assoc, ← AddChar.map_add_eq_mul]
          congr 2; ring
      _ = ∑ b : ZMod N, (conjChar χ) b * (∑ a : ZMod N, stdZModAddChar N ((b - 1) * a)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ b : ZMod N, (conjChar χ) b * (if b - 1 = 0 then (N : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun b _ => by rw [sum_stdZModAddChar_mul]
      _ = (conjChar χ) 1 * (N : ℂ) := by
          rw [Finset.sum_eq_single (1 : ZMod N)]
          · simp
          · intro b _ hb
            have hne : b - 1 ≠ 0 := sub_ne_zero.mpr hb
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = (N : ℂ) := by rw [map_one, one_mul]
  have hfac : (∑ a : ZMod N, gaussSum (conjChar χ) ((stdZModAddChar N).mulShift a) *
      stdZModAddChar N (-a)) =
      gaussSum (conjChar χ) (stdZModAddChar N) *
        (∑ a : ZMod N, χ a * stdZModAddChar N (-a)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [gaussSum_mulShift_of_isPrimitive (stdZModAddChar N) hχ_inv a]
    change ((χ⁻¹)⁻¹ a * gaussSum (conjChar χ) (stdZModAddChar N)) * stdZModAddChar N (-a) = _
    rw [inv_inv]
    ring
  rw [hfac, gaussSum_eq_gaussSumC] at hsum
  intro h0
  rw [h0, zero_mul] at hsum
  exact (Nat.cast_ne_zero.mpr (NeZero.ne N)) hsum.symm

end GaussSumHelpers

/-! ## Number Field Closure & Algebraic Independence Tower Helpers -/

section FieldAndTowerHelpers

private def conjQAlgEquiv : ℂ ≃ₐ[ℚ] ℂ where
  toFun := starRingEnd ℂ
  invFun := starRingEnd ℂ
  left_inv := Complex.conj_conj
  right_inv := Complex.conj_conj
  map_mul' := map_mul (starRingEnd ℂ)
  map_add' := map_add (starRingEnd ℂ)
  commutes' q := by
    change starRingEnd ℂ (q : ℂ) = (q : ℂ)
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]

private lemma isIntegral_conj {z : ℂ} (hz : IsIntegral ℚ z) :
    IsIntegral ℚ (starRingEnd ℂ z) := by
  rcases hz with ⟨p, hp_monic, hp_eval⟩
  refine ⟨p, hp_monic, ?_⟩
  have hhom : Polynomial.aeval (starRingEnd ℂ z) p = starRingEnd ℂ (Polynomial.aeval z p) :=
    Polynomial.aeval_algHom_apply conjQAlgEquiv.toAlgHom z p
  rw [← Polynomial.aeval_def] at hp_eval ⊢
  rw [hhom, hp_eval, map_zero]

private lemma exists_conjStable_sup {ι : Type*} [Finite ι]
    (K : ι → IntermediateField ℚ ℂ) [∀ i, FiniteDimensional ℚ (K i)] :
    ∃ (L : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ L),
      IsConjStable L ∧ ∀ i, K i ≤ L := by
  classical
  let _ := Fintype.ofFinite ι
  let S : Set ℂ := ⋃ i : ι,
    (Set.range (fun j => ((Module.finBasis ℚ (K i) j : K i) : ℂ)) ∪
     Set.range (fun j => starRingEnd ℂ ((Module.finBasis ℚ (K i) j : K i) : ℂ)))
  have hSfin : S.Finite := by
    refine Set.finite_iUnion fun i => Set.Finite.union (Set.finite_range _) (Set.finite_range _)
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S
  have hLfin : FiniteDimensional ℚ L := by
    have hS_int : ∀ z ∈ S, IsIntegral ℚ z := by
      intro z hz
      rcases Set.mem_iUnion.mp hz with ⟨i, (⟨j, rfl⟩ | ⟨j, rfl⟩)⟩
      · have hint : IsIntegral ℚ (Module.finBasis ℚ (K i) j) :=
          Algebra.IsIntegral.isIntegral (R := ℚ) (Module.finBasis ℚ (K i) j)
        exact IsIntegral.map (K i).val hint
      · have hint : IsIntegral ℚ (Module.finBasis ℚ (K i) j) :=
          Algebra.IsIntegral.isIntegral (R := ℚ) (Module.finBasis ℚ (K i) j)
        exact isIntegral_conj (IsIntegral.map (K i).val hint)
    let _ : Finite S := hSfin.to_subtype
    exact IntermediateField.finiteDimensional_adjoin hS_int
  have hLconj : IsConjStable L := by
    let U : IntermediateField ℚ ℂ :=
      { carrier := {z : ℂ | starRingEnd ℂ z ∈ L}
        mul_mem' := fun ha hb => by change starRingEnd ℂ (_ * _) ∈ L; rw [map_mul]; exact L.mul_mem ha hb
        one_mem' := by change starRingEnd ℂ 1 ∈ L; rw [map_one]; exact L.one_mem
        add_mem' := fun ha hb => by change starRingEnd ℂ (_ + _) ∈ L; rw [map_add]; exact L.add_mem ha hb
        zero_mem' := by change starRingEnd ℂ 0 ∈ L; rw [map_zero]; exact L.zero_mem
        algebraMap_mem' := fun q => by
          change starRingEnd ℂ (q : ℂ) ∈ L
          rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
          exact L.algebraMap_mem q
        inv_mem' := fun {_} ha => by change starRingEnd ℂ (_⁻¹) ∈ L; rw [map_inv₀]; exact L.inv_mem ha }
    have hle : L ≤ U := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      change starRingEnd ℂ y ∈ L
      apply IntermediateField.subset_adjoin
      rcases Set.mem_iUnion.mp hy with ⟨i, (⟨j, rfl⟩ | ⟨j, rfl⟩)⟩
      · exact Set.mem_iUnion.mpr ⟨i, Or.inr ⟨j, rfl⟩⟩
      · exact Set.mem_iUnion.mpr ⟨i, Or.inl ⟨j, (Complex.conj_conj _).symm⟩⟩
    exact fun z hz => hle hz
  have hKL : ∀ i, K i ≤ L := by
    intro i x hx
    let b := Module.finBasis ℚ (K i)
    have hrep := b.sum_repr ⟨x, hx⟩
    have hval : x = ∑ j, ((b.repr ⟨x, hx⟩ j : ℚ) : ℂ) * (b j : ℂ) := by
      have := congrArg Subtype.val hrep
      simpa [Algebra.smul_def, eq_ratCast] using this.symm
    rw [hval]
    refine L.sum_mem fun j _ => L.mul_mem (L.algebraMap_mem (b.repr ⟨x, hx⟩ j)) ?_
    exact IntermediateField.subset_adjoin ℚ S (Set.mem_iUnion.mpr ⟨i, Or.inl ⟨j, rfl⟩⟩)
  exact ⟨L, hLfin, hLconj, hKL⟩

private lemma exists_finset_mem_adjoin {K : Type*} [Field K] [Algebra K ℂ]
    {G : Set ℂ} {x : ℂ} (hx : x ∈ IntermediateField.adjoin K G) :
    ∃ t : Finset ℂ, (↑t : Set ℂ) ⊆ G ∧ x ∈ IntermediateField.adjoin K (↑t : Set ℂ) := by
  classical
  let U : IntermediateField K ℂ :=
    { carrier := {y : ℂ | ∃ t : Finset ℂ, (↑t : Set ℂ) ⊆ G ∧ y ∈ IntermediateField.adjoin K (↑t : Set ℂ)}
      mul_mem' := fun {a b} ⟨t₁, ht₁, ha⟩ ⟨t₂, ht₂, hb⟩ =>
        ⟨t₁ ∪ t₂, by simp only [Finset.coe_union]; exact Set.union_subset ht₁ ht₂,
          IntermediateField.mul_mem _
            (IntermediateField.adjoin.mono K _ _ (by simp) ha)
            (IntermediateField.adjoin.mono K _ _ (by simp) hb)⟩
      add_mem' := fun {a b} ⟨t₁, ht₁, ha⟩ ⟨t₂, ht₂, hb⟩ =>
        ⟨t₁ ∪ t₂, by simp only [Finset.coe_union]; exact Set.union_subset ht₁ ht₂,
          IntermediateField.add_mem _
            (IntermediateField.adjoin.mono K _ _ (by simp) ha)
            (IntermediateField.adjoin.mono K _ _ (by simp) hb)⟩
      zero_mem' := ⟨∅, by simp, IntermediateField.zero_mem _⟩
      one_mem' := ⟨∅, by simp, IntermediateField.one_mem _⟩
      inv_mem' := fun {a} ⟨t, ht, ha⟩ => ⟨t, ht, IntermediateField.inv_mem _ ha⟩
      algebraMap_mem' := fun r => ⟨∅, by simp, IntermediateField.algebraMap_mem _ r⟩ }
  have hle : IntermediateField.adjoin K G ≤ U := by
    rw [IntermediateField.adjoin_le_iff]
    intro g hg
    refine ⟨{g}, by simpa using hg, IntermediateField.subset_adjoin K _ (by simp)⟩
  exact hle hx

private lemma coeff_rename_inr_eq_zero {R : Type*} [CommSemiring R] {ι J : Type*}
    (r : MvPolynomial J R) (u : (ι ⊕ J) →₀ ℕ)
    (hu : ∀ d : J →₀ ℕ, d.mapDomain Sum.inr ≠ u) :
    (MvPolynomial.rename Sum.inr r).coeff u = 0 := by
  classical
  induction r using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]
    simp [hu d]
  | add p q hp hq =>
    rw [map_add]
    change (MvPolynomial.rename Sum.inr p).coeff u + (MvPolynomial.rename Sum.inr q).coeff u = 0
    rw [hp, hq, add_zero]

private lemma mapDomain_inl_apply {ι J : Type*} (m : ι →₀ ℕ) (i : ι) :
    (m.mapDomain Sum.inl : (ι ⊕ J) →₀ ℕ) (Sum.inl i) = m i := by
  classical
  induction m using Finsupp.induction with
  | zero => simp
  | single_add a n f ha hn ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.add_apply, ih,
      Finsupp.single_apply, Finsupp.single_apply]
    simp [Sum.inl_injective.eq_iff]

/-- Splitting algebraic independence across a `Sum`: if `Sum.elim y g` is algebraically independent
over a subfield `K` (of `ℂ` over `R`), then `y` is algebraically independent over `K(range g)`. -/
private lemma algIndep_adjoin_of_sum {R : Type*} [Field R] [Algebra R ℂ]
    {K : IntermediateField R ℂ}
    {ι J : Type*} {y : ι → ℂ} {g : J → ℂ}
    (h : AlgebraicIndependent K (Sum.elim y g)) :
    AlgebraicIndependent (IntermediateField.adjoin K (Set.range g)) y := by
  classical
  let Kg := IntermediateField.adjoin K (Set.range g)
  let Ag := Algebra.adjoin K (Set.range g)
  rw [algebraicIndependent_iff]
  intro P hP
  -- Express each nonzero coefficient of P as num / den in Ag
  have hfrac : ∀ m ∈ P.support, ∃ a b : Ag, (b : ℂ) ≠ 0 ∧ (P.coeff m : ℂ) = (a : ℂ) / (b : ℂ) := by
    intro m _
    have hmem : (P.coeff m : ℂ) ∈ Kg := (P.coeff m).2
    rw [IntermediateField.mem_adjoin_iff_div] at hmem
    rcases hmem with ⟨a, ha, b, hb, hdiv⟩
    by_cases hb0 : b = 0
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      rw [hb0, div_zero] at hdiv
      simp [hdiv]
    · exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hb0, hdiv⟩
  choose num den hden_ne hnum_eq using hfrac
  -- Common denominator D = ∏ m ∈ P.support, den m
  let D : ℂ := ∏ m ∈ P.support.attach, (den m.1 m.2 : ℂ)
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ => hden_ne m.1 m.2
  -- For each m ∈ P.support, lift D * P.coeff m ∈ Ag to a polynomial R_m : MvPolynomial J K
  have hAg_mem : ∀ m : P.support, D * (P.coeff m.1 : ℂ) ∈ Ag := by
    intro m
    have hprod : D = (den m.1 m.2 : ℂ) *
        ∏ m' ∈ P.support.attach.erase m, (den m'.1 m'.2 : ℂ) :=
      (Finset.mul_prod_erase P.support.attach (fun m' => (den m'.1 m'.2 : ℂ))
        (Finset.mem_attach _ m)).symm
    have heq : D * (P.coeff m.1 : ℂ) =
        (num m.1 m.2 : ℂ) * ∏ m' ∈ P.support.attach.erase m, (den m'.1 m'.2 : ℂ) := by
      rw [hprod, hnum_eq m.1 m.2]
      have hne := hden_ne m.1 m.2
      field_simp [hne]
    rw [heq]
    exact Ag.mul_mem (num m.1 m.2).2 (Ag.prod_mem fun m' _ => (den m'.1 m'.2).2)
  have hlift : ∀ m : P.support, ∃ R : MvPolynomial J K, MvPolynomial.aeval g R = D * (P.coeff m.1 : ℂ) := by
    intro m
    have hmem : D * (P.coeff m.1 : ℂ) ∈ Algebra.adjoin K (Set.range g) := hAg_mem m
    rw [Algebra.adjoin_range_eq_range_aeval] at hmem
    exact hmem
  choose R hR using hlift
  -- Assemble bivariate polynomial Q ∈ MvPolynomial (ι ⊕ J) K
  let Q : MvPolynomial (ι ⊕ J) K :=
    ∑ m ∈ P.support.attach,
      (MvPolynomial.rename Sum.inr (R m)) * MvPolynomial.monomial (m.1.mapDomain Sum.inl) 1
  have hQ_eval : MvPolynomial.aeval (Sum.elim y g) Q = 0 := by
    have h1 : MvPolynomial.aeval (Sum.elim y g) Q =
        ∑ m ∈ P.support.attach, (D * (P.coeff m.1 : ℂ)) * (m.1.prod fun i e => y i ^ e) := by
      simp only [Q, map_sum, map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_monomial,
        map_one, one_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hR' : MvPolynomial.aeval (Sum.elim y g ∘ Sum.inr) (R m) = D * (P.coeff m.1 : ℂ) := by
        simpa [Function.comp_def] using hR m
      have hprod' : (m.1.mapDomain Sum.inl).prod (fun k e => Sum.elim y g k ^ e) =
          m.1.prod (fun i e => y i ^ e) := by
        rw [Finsupp.prod_mapDomain_index_inj Sum.inl_injective]
        rfl
      rw [hR', hprod']
    rw [h1]
    have h2 : ∑ m ∈ P.support.attach, (D * (P.coeff m.1 : ℂ)) * (m.1.prod fun i e => y i ^ e) =
        D * MvPolynomial.aeval y P := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
      rw [← Finset.sum_attach P.support]
      refine Finset.sum_congr rfl fun m _ => ?_
      change D * (P.coeff m.1 : ℂ) * (m.1.prod fun i e => y i ^ e) =
        D * ((P.coeff m.1 : ℂ) * (m.1.prod fun i e => y i ^ e))
      ring
    rw [h2, hP, mul_zero]
  have hQ_zero : Q = 0 := algebraicIndependent_iff.mp h Q hQ_eval
  -- Show P = 0 by checking each m₀ ∈ P.support has R m₀ = 0
  by_contra hP_ne
  have hsupp_ne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP_ne
  obtain ⟨m₀, hm₀⟩ := hsupp_ne
  have hRm₀_ne : R ⟨m₀, hm₀⟩ ≠ 0 := by
    intro h0
    have hval := hR ⟨m₀, hm₀⟩
    rw [h0, map_zero] at hval
    have hP0 : (P.coeff m₀ : ℂ) = 0 := (mul_eq_zero.mp hval.symm).resolve_left hD_ne
    have hP0' : P.coeff m₀ = 0 := Subtype.ext hP0
    exact (MvPolynomial.mem_support_iff.mp hm₀) hP0'
  obtain ⟨d₀, hd₀⟩ := MvPolynomial.support_nonempty.mpr hRm₀_ne
  -- Check coefficient of Q at monomial (m₀.mapDomain Sum.inl + d₀.mapDomain Sum.inr)
  let mon : (ι ⊕ J) →₀ ℕ := m₀.mapDomain Sum.inl + d₀.mapDomain Sum.inr
  have hmon_inl : ∀ i : ι, mon (Sum.inl i) = m₀ i := fun i => by
    have h1 : (m₀.mapDomain Sum.inl : (ι ⊕ J) →₀ ℕ) (Sum.inl i) = m₀ i :=
      mapDomain_inl_apply m₀ i
    have h2 : (d₀.mapDomain Sum.inr : (ι ⊕ J) →₀ ℕ) (Sum.inl i) = 0 :=
      Finsupp.mapDomain_of_notMem_range d₀ (Sum.inl i) (fun ⟨j, hj⟩ => Sum.inr_ne_inl hj)
    simp only [mon, Finsupp.add_apply, h1, h2, add_zero]
  have hcoeffQ : Q.coeff mon = (R ⟨m₀, hm₀⟩).coeff d₀ := by
    simp only [Q, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single ⟨m₀, hm₀⟩]
    · rw [mul_comm, MvPolynomial.coeff_monomial_mul']
      have hle : m₀.mapDomain Sum.inl ≤ mon := le_self_add
      simp only [hle, ↓reduceIte, one_mul]
      have hsub : mon - m₀.mapDomain Sum.inl = d₀.mapDomain Sum.inr := add_tsub_cancel_left _ _
      rw [hsub]
      rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inr_injective]
    · intro m _ hm
      rw [mul_comm, MvPolynomial.coeff_monomial_mul']
      split_ifs with hle
      · rw [one_mul]
        have hne : m.1 ≠ m₀ := fun heq => hm (Subtype.ext heq)
        refine coeff_rename_inr_eq_zero (R m) (mon - m.1.mapDomain Sum.inl) fun d heq => hne ?_
        ext i
        have hmi : (m.1.mapDomain Sum.inl : (ι ⊕ J) →₀ ℕ) (Sum.inl i) = m.1 i :=
          mapDomain_inl_apply m.1 i
        have hi_le : m.1 i ≤ m₀ i := by
          have := hle (Sum.inl i)
          rwa [hmon_inl i, hmi] at this
        have hsub0 : (mon - m.1.mapDomain Sum.inl : (ι ⊕ J) →₀ ℕ) (Sum.inl i) = 0 := by
          rw [← heq]
          exact Finsupp.mapDomain_of_notMem_range d (Sum.inl i) (fun ⟨j, hj⟩ => Sum.inr_ne_inl hj)
        rw [Finsupp.tsub_apply, hmon_inl i, hmi] at hsub0
        omega
      · rfl
    · intro h; exact absurd (Finset.mem_attach _ _) h
  rw [hQ_zero] at hcoeffQ
  have hzero_coeff : (0 : MvPolynomial (ι ⊕ J) K).coeff mon = 0 := rfl
  rw [hzero_coeff] at hcoeffQ
  exact (MvPolynomial.mem_support_iff.mp hd₀) hcoeffQ.symm

end FieldAndTowerHelpers

/-! ## Master Weight-2 Algebraic Independence Engine over `ℱ_{wt≠2}` -/

section Weight2Engine

private lemma T_const_mem_QbarPi : T_const ∈ QbarPi := by
  have hI : Complex.I ∈ Qbar :=
    ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by simp⟩
  have h2 : (2 : ℂ) ∈ Qbar := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num]
    exact Qbar.add_mem Qbar.one_mem Qbar.one_mem
  have hpi : (Real.pi : ℂ) ∈ QbarPi := IntermediateField.mem_adjoin_simple_self Qbar (Real.pi : ℂ)
  have h2I : (2 * Complex.I : ℂ) ∈ Qbar := Qbar.mul_mem h2 hI
  have hmul : ((⟨2 * Complex.I, h2I⟩ : Qbar) : ℂ) * (Real.pi : ℂ) ∈ QbarPi :=
    QbarPi.mul_mem (QbarPi.algebraMap_mem ⟨2 * Complex.I, h2I⟩) hpi
  convert hmul using 1
  simp only [T_const]
  ring

private lemma Qbar_le_QbarPi_sub (z : Qbar) : (z : ℂ) ∈ QbarPi :=
  QbarPi.algebraMap_mem z

private lemma QbarPi_le_FwtNe2 (z : QbarPi) : (z : ℂ) ∈ FwtNe2 :=
  FwtNe2.algebraMap_mem z

/-- Helper avoiding dependent-type casts when transporting `uL3` across `(idxL3 z).k = k`. -/
private def transportExtVec (E : MotivicExtSystem)
    {F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) (v : Qbar ⊗[ℚ] E.V F k₁) : Qbar ⊗[ℚ] E.V F k₂ := by
  subst h; exact v

private lemma transportExtVec_rfl (E : MotivicExtSystem)
    {F : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F]
    {k : ℕ} (v : Qbar ⊗[ℚ] E.V F k) : transportExtVec E rfl v = v :=
  rfl

private lemma algIndep_FwtNe2_of_wt2
    (E : MotivicExtSystem)
    (hD : DirichletMotivicInput E)
    (hPrim : PrimCriterionHyp E)
    (hGal : GaloisNonvanishingHyp E hD)
    (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    {ι : Type} [Finite ι]
    (v : ι → Qbar ⊗[ℚ] E.V L 2) (hv : LinearIndependent Qbar v)
    (y : ι → ℂ) (α : ι → ℂ)
    (hα : ∀ i, ModTkQbar 2 (α i) (E.zPerQbar L 2 (v i)))
    (lam : ι → Qbar) (hlam : ∀ i, lam i ≠ 0)
    (c : ι → Qbar)
    (hy : ∀ i, y i = (lam i : ℂ) * α i + (c i : ℂ) * T_const ^ 2) :
    AlgebraicIndependent FwtNe2 y := by
  classical
  rw [algebraicIndependent_iff]
  intro P hP
  -- Extract a finite set t of generators of FwtNe2 supporting all coefficients of P
  let G_log : Set ℂ := Set.range (fun a : {z : Qbar // (z : ℂ) ≠ 0} => Complex.log (a.1 : ℂ))
  let G_L3 : Set ℂ := {z : ℂ | ∃ idx : NonCriticalIndex, 3 ≤ idx.k ∧ z = idx.val}
  have hcoeff_fin : ∀ m ∈ P.support, ∃ t : Finset ℂ,
      (↑t : Set ℂ) ⊆ G_log ∪ G_L3 ∧
      (P.coeff m : ℂ) ∈ IntermediateField.adjoin QbarPi (↑t : Set ℂ) := by
    intro m _
    exact exists_finset_mem_adjoin (P.coeff m).2
  choose t_of ht_sub ht_mem using hcoeff_fin
  let t : Finset ℂ := P.support.attach.biUnion (fun m => t_of m.1 m.2)
  have ht_sub_all : (↑t : Set ℂ) ⊆ G_log ∪ G_L3 := by
    intro z hz
    simp only [t, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe] at hz
    rcases hz with ⟨m, _, hzm⟩
    exact ht_sub m.1 m.2 hzm
  -- Split t into finite logs and finite weight-≥3 L-values
  let tLogSet : Finset ℂ := t.filter (fun z => z ∈ G_log)
  let tL3Set : Finset ℂ := t.filter (fun z => z ∉ G_log)
  have hlog_pick : ∀ z : tLogSet, ∃ a : {w : Qbar // (w : ℂ) ≠ 0}, Complex.log (a.1 : ℂ) = z.1 := by
    intro z
    exact (Finset.mem_filter.mp z.2).2
  have hL3_pick : ∀ z : tL3Set, ∃ idx : NonCriticalIndex, 3 ≤ idx.k ∧ z.1 = idx.val := by
    intro z
    have hz := Finset.mem_filter.mp z.2
    rcases ht_sub_all (Finset.mem_coe.mpr hz.1) with h1 | h2
    · exact absurd h1 hz.2
    · exact h2
  choose aLog haLog using hlog_pick
  choose idxL3 hidxL3_k hidxL3_val using hL3_pick
  -- Build a common number field L' containing L, all aLog z, and all cycField (idxL3 z).N
  let idxFields := Option (tLogSet ⊕ tL3Set)
  let K_fam : idxFields → IntermediateField ℚ ℂ := fun o =>
    match o with
    | none => L
    | some (Sum.inl z) => IntermediateField.adjoin ℚ {((aLog z).1 : ℂ)}
    | some (Sum.inr z) => cycField (idxL3 z).N
  have hK_fin : ∀ o : idxFields, FiniteDimensional ℚ (K_fam o) := by
    intro o
    match o with
    | none => exact inferInstance
    | some (Sum.inl z) =>
      exact IntermediateField.adjoin.finiteDimensional (aLog z).1.2
    | some (Sum.inr z) =>
      exact cycField_finiteDimensional (idxL3 z).N
  obtain ⟨L', hL'fin, _, hKL'⟩ := exists_conjStable_sup K_fam
  let _ := hL'fin
  have hLL' : L ≤ L' := hKL' none
  -- Finite weight set S containing 2, 1, and all (idxL3 z).k
  let S : Finset ℕ := insert 2 (insert 1 (Finset.univ.image (fun z : tL3Set => (idxL3 z).k)))
  have hS : ∀ k ∈ S, 1 ≤ k := by
    intro k hk
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hk
    rcases hk with rfl | rfl | ⟨z, rfl⟩
    · omega
    · omega
    · have := hidxL3_k z; omega
  -- Construct weight-1 Kummer vectors and finite Qbar-basis B1 ⊆ Set.range w1
  let aUnit : tLogSet → (L')ˣ := fun z =>
    Units.mk0 ⟨((aLog z).1 : ℂ), hKL' (some (Sum.inl z))
      (IntermediateField.mem_adjoin_simple_self ℚ ((aLog z).1 : ℂ))⟩
      (by intro h0; exact (aLog z).2 (congrArg Subtype.val h0))
  let w1 : tLogSet → Qbar ⊗[ℚ] E.V L' 1 := fun z =>
    (1 : Qbar) ⊗ₜ[ℚ] Multiplicative.toAdd (hD.kummer L' (aUnit z))
  obtain ⟨B1, hB1_sub, hB1_span, hB1_li⟩ := exists_linearIndependent Qbar (Set.range w1)
  have hB1_fin : Finite B1 := ((Set.finite_range w1).subset hB1_sub).to_subtype
  -- Construct weight-k (k ≥ 3) Galois vectors and finite Qbar-bases BK k ⊆ Set.range (wK k)
  have hGal_pick : ∀ z : tL3Set, ∃ u : Qbar ⊗[ℚ] E.V (cycField (idxL3 z).N) (idxL3 z).k,
      ModTkQbar (idxL3 z).k (E.zPerQbar (cycField (idxL3 z).N) (idxL3 z).k u)
        (gaussSumC (conjChar (idxL3 z).χ) * (idxL3 z).val) := by
    intro z
    obtain ⟨u, _, _, hu⟩ := hGal (idxL3 z).k (idxL3 z).χ (idxL3 z).hnc
    exact ⟨u, hu⟩
  choose uL3 huL3 using hGal_pick
  let wK : (k : ℕ) → {z : tL3Set // (idxL3 z).k = k} → Qbar ⊗[ℚ] E.V L' k := fun k z =>
    E.baseChangeQbar (hKL' (some (Sum.inr z.1))) k (transportExtVec E z.2 (uL3 z.1))
  have hBK_ex : ∀ k : ℕ, ∃ B : Set (Qbar ⊗[ℚ] E.V L' k),
      B ⊆ Set.range (wK k) ∧
      Submodule.span Qbar B = Submodule.span Qbar (Set.range (wK k)) ∧
      LinearIndependent Qbar (Subtype.val : B → Qbar ⊗[ℚ] E.V L' k) :=
    fun k => exists_linearIndependent Qbar (Set.range (wK k))
  choose BK hBK_sub hBK_span hBK_li using hBK_ex
  have hBK_fin : ∀ k : ℕ, Finite (BK k) := fun k =>
    ((Set.finite_range (wK k)).subset (hBK_sub k)).to_subtype
  -- Pattern-matched family across k : ℕ (four explicit cases: 0, 1, 2, n + 3)
  let idxNat : ℕ → Type := fun k =>
    match k with
    | 0 => BK 0
    | 1 => B1
    | 2 => ι
    | n + 3 => BK (n + 3)
  have hidxNat_fin : ∀ k : ℕ, Finite (idxNat k) := fun k => by
    cases k with
    | zero => exact hBK_fin 0
    | succ k1 =>
      cases k1 with
      | zero => exact hB1_fin
      | succ k2 =>
        cases k2 with
        | zero => exact ‹Finite ι›
        | succ n => exact hBK_fin (n + 3)
  let vecNat : (k : ℕ) → idxNat k → Qbar ⊗[ℚ] E.V L' k := fun k =>
    match k with
    | 0 => Subtype.val
    | 1 => Subtype.val
    | 2 => fun i => E.baseChangeQbar hLL' 2 (v i)
    | n + 3 => Subtype.val
  have hvecNat_li : ∀ k : ℕ, LinearIndependent Qbar (vecNat k) := fun k => by
    cases k with
    | zero => exact hBK_li 0
    | succ k1 =>
      cases k1 with
      | zero => exact hB1_li
      | succ k2 =>
        cases k2 with
        | zero =>
          exact hv.map' (E.baseChangeQbar hLL' 2)
            (LinearMap.ker_eq_bot.mpr (baseChangeQbar_injective E hLL' 2))
        | succ n => exact hBK_li (n + 3)
  let αNat : (k : ℕ) → idxNat k → ℂ := fun k =>
    match k with
    | 0 => fun i => E.zPerQbar L' 0 i.1
    | 1 => fun i => E.zPerQbar L' 1 i.1
    | 2 => α
    | n + 3 => fun i => E.zPerQbar L' (n + 3) i.1
  have hαNat : ∀ (k : ℕ) (i : idxNat k), ModTkQbar k (αNat k i) (E.zPerQbar L' k (vecNat k i)) := by
    intro k
    cases k with
    | zero => intro i; exact modTkQbar_refl 0 _
    | succ k1 =>
      cases k1 with
      | zero => intro i; exact modTkQbar_refl 1 _
      | succ k2 =>
        cases k2 with
        | zero => intro i; exact modTkQbar_trans (hα i) (modTkQbar_symm (baseChangeQbar_period E hLL' 2 (v i)))
        | succ n => intro i; exact modTkQbar_refl (n + 3) _
  let lamNat : (k : ℕ) → idxNat k → Qbar := fun k =>
    match k with
    | 0 => fun _ => 1
    | 1 => fun _ => 1
    | 2 => lam
    | n + 3 => fun _ => 1
  have hlamNat : ∀ (k : ℕ) (i : idxNat k), lamNat k i ≠ 0 := by
    intro k
    cases k with
    | zero => intro _; exact one_ne_zero
    | succ k1 =>
      cases k1 with
      | zero => intro _; exact one_ne_zero
      | succ k2 =>
        cases k2 with
        | zero => intro i; exact hlam i
        | succ _ => intro _; exact one_ne_zero
  let cNat : (k : ℕ) → idxNat k → Qbar := fun k =>
    match k with
    | 0 => fun _ => 0
    | 1 => fun _ => 0
    | 2 => c
    | n + 3 => fun _ => 0
  let ιS : S → Type := fun k => idxNat k.1
  let _ : ∀ k : S, Finite (ιS k) := fun k => hidxNat_fin k.1
  let vS : (k : S) → ιS k → Qbar ⊗[ℚ] E.V L' k.1 := fun k => vecNat k.1
  let αS : (k : S) → ιS k → ℂ := fun k => αNat k.1
  let lamS : (k : S) → ιS k → Qbar := fun k => lamNat k.1
  let cS : (k : S) → ιS k → Qbar := fun k => cNat k.1
  have hAlgAll := hPrim L' S hS ιS vS (fun k => hvecNat_li k.1) αS (fun k i => hαNat k.1 i)
    lamS (fun k i => hlamNat k.1 i) cS
  -- Split Option ((k : S) × ιS k) into ι (k = 2) and J (everything else)
  let k2S : S := ⟨2, Finset.mem_insert_self 2 _⟩
  let J := {o : Option ((k : S) × ιS k) // ∀ i : ι, o ≠ some ⟨k2S, i⟩}
  let eSplit : ι ⊕ J ≃ Option ((k : S) × ιS k) :=
    { toFun := Sum.elim (fun i => some ⟨k2S, i⟩) Subtype.val
      invFun := fun o =>
        if h : ∃ i : ι, o = some ⟨k2S, i⟩ then
          Sum.inl (Classical.choose h)
        else
          Sum.inr ⟨o, fun i hi => h ⟨i, hi⟩⟩
      left_inv := fun x => by
        rcases x with i | ⟨o, ho⟩
        · dsimp only [Sum.elim_inl]
          split_ifs with hex
          · have hspec := Classical.choose_spec hex
            have h1 : (⟨k2S, i⟩ : (k : S) × ιS k) = ⟨k2S, Classical.choose hex⟩ := Option.some.inj hspec
            have h2 : i = Classical.choose hex := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
            exact congrArg Sum.inl h2.symm
          · exact absurd ⟨i, rfl⟩ hex
        · dsimp only [Sum.elim_inr]
          split_ifs with h
          · rcases h with ⟨i, hi⟩; exact absurd hi (ho i)
          · rfl
      right_inv := fun o => by
        dsimp only
        split_ifs with h
        · exact (Classical.choose_spec h).symm
        · rfl }
  let F_all : Option ((k : S) × ιS k) → ℂ := fun o =>
    Option.elim o (Real.pi : ℂ)
      (fun p => (lamS p.1 p.2 : ℂ) * αS p.1 p.2 + (cS p.1 p.2 : ℂ) * T_const ^ p.1.1)
  have hF_y : ∀ i : ι, F_all (eSplit (Sum.inl i)) = y i := fun i => (hy i).symm
  let g : J → ℂ := fun j => F_all j.1
  have hSumEq : Sum.elim y g = F_all ∘ eSplit := by
    funext x
    rcases x with i | j
    · exact (hF_y i).symm
    · rfl
  have hAlgSum : AlgebraicIndependent Qbar (Sum.elim y g) := by
    rw [hSumEq]
    exact hAlgAll.comp eSplit eSplit.injective
  have hAlgKg : AlgebraicIndependent (IntermediateField.adjoin Qbar (Set.range g)) y :=
    algIndep_adjoin_of_sum hAlgSum
  -- Show IntermediateField.adjoin QbarPi (↑t : Set ℂ) ≤ IntermediateField.adjoin Qbar (Set.range g)
  let Kg := IntermediateField.adjoin Qbar (Set.range g)
  have hpi_mem : (Real.pi : ℂ) ∈ Kg := by
    let jPi : J := ⟨none, fun _ h => by cases h⟩
    exact IntermediateField.subset_adjoin Qbar _ ⟨jPi, rfl⟩
  have hQbarPi_le : QbarPi ≤ Kg := by
    rw [QbarPi, IntermediateField.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff.mp hz]
    exact hpi_mem
  have hT_mem : T_const ∈ Kg := hQbarPi_le T_const_mem_QbarPi
  have ht_le : ∀ z ∈ t, z ∈ Kg := by
    intro z hz
    by_cases hlog : z ∈ G_log
    · -- Weight 1: z = Complex.log (aLog ⟨z, ...⟩).1
      let zL : tLogSet := ⟨z, Finset.mem_filter.mpr ⟨hz, hlog⟩⟩
      have hz_eq : z = Complex.log ((aLog zL).1 : ℂ) := (haLog zL).symm
      have hper1 : ModTkQbar 1 (E.zPerQbar L' 1 (w1 zL)) z := by
        rw [hz_eq]
        have hk := hD.kummer_period L' (aUnit zL)
        simpa only [w1, zPerQbar_tmul, IntermediateField.coe_one, one_mul, aUnit,
          Units.val_mk0] using modTkQbar_of_modTkQ hk
      have hw1_mem : w1 zL ∈ Submodule.span Qbar B1 := by
        rw [hB1_span]; exact Submodule.subset_span ⟨zL, rfl⟩
      rw [Submodule.mem_span_set] at hw1_mem
      rcases hw1_mem with ⟨f1, hf1_sub, hf1_sum⟩
      have hper_w1_mem : E.zPerQbar L' 1 (w1 zL) ∈ Kg := by
        have hpeq : E.zPerQbar L' 1 (w1 zL) = ∑ x ∈ f1.support, (f1 x : ℂ) * E.zPerQbar L' 1 x := by
          rw [← hf1_sum, map_finsuppSum]; simp only [Finsupp.sum, map_smul]; rfl
        rw [hpeq]
        refine Kg.sum_mem fun x hx => Kg.mul_mem (Kg.algebraMap_mem (f1 x)) ?_
        let xb : B1 := ⟨x, hf1_sub hx⟩
        let k1S : S := ⟨1, Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)⟩
        let j1 : J := ⟨some ⟨k1S, xb⟩, fun _ h => by
          have := Sigma.mk.inj_iff.mp (Option.some.inj h)
          have h12 : k1S.1 = k2S.1 := congrArg Subtype.val this.1
          norm_num [k1S, k2S] at h12⟩
        have hgj1 : g j1 = E.zPerQbar L' 1 x := by
          change ((1 : Qbar) : ℂ) * E.zPerQbar L' 1 x + ((0 : Qbar) : ℂ) * T_const ^ 1 = _
          simp
        rw [← hgj1]
        exact IntermediateField.subset_adjoin Qbar _ ⟨j1, rfl⟩
      rcases hper1 with ⟨c1, hc1⟩
      have hz_form : z = E.zPerQbar L' 1 (w1 zL) - (c1 : ℂ) * T_const ^ 1 := by
        linear_combination -hc1
      rw [hz_form]
      exact Kg.sub_mem hper_w1_mem (Kg.mul_mem (Kg.algebraMap_mem c1) (Kg.pow_mem hT_mem 1))
    · -- Weight k ≥ 3: z = (idxL3 ⟨z, ...⟩).val
      let z3 : tL3Set := ⟨z, Finset.mem_filter.mpr ⟨hz, hlog⟩⟩
      let idx := idxL3 z3
      have hk3 : 3 ≤ idx.k := hidxL3_k z3
      have hz_eq : z = idx.val := hidxL3_val z3
      let w3 := wK idx.k ⟨z3, rfl⟩
      have hper3 : ModTkQbar idx.k (E.zPerQbar L' idx.k w3)
          (gaussSumC (conjChar idx.χ) * idx.val) :=
        modTkQbar_trans (baseChangeQbar_period E (hKL' (some (Sum.inr z3))) idx.k (uL3 z3))
          (huL3 z3)
      have hw3_mem : w3 ∈ Submodule.span Qbar (BK idx.k) := by
        rw [hBK_span idx.k]; exact Submodule.subset_span ⟨⟨z3, rfl⟩, rfl⟩
      rw [Submodule.mem_span_set] at hw3_mem
      rcases hw3_mem with ⟨fk, hfk_sub, hfk_sum⟩
      have hper_w3_mem : E.zPerQbar L' idx.k w3 ∈ Kg := by
        have hpeq : E.zPerQbar L' idx.k w3 = ∑ x ∈ fk.support, (fk x : ℂ) * E.zPerQbar L' idx.k x := by
          rw [← hfk_sum, map_finsuppSum]; simp only [Finsupp.sum, map_smul]; rfl
        rw [hpeq]
        refine Kg.sum_mem fun x hx => Kg.mul_mem (Kg.algebraMap_mem (fk x)) ?_
        have hk_memS : idx.k ∈ S :=
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨z3, Finset.mem_univ _, rfl⟩))
        have hgj : ∀ (k : ℕ) (hk : k ∈ S) (hk3' : 3 ≤ k) (xb : BK k),
            E.zPerQbar L' k xb.1 ∈ Kg := by
          intro k hk hk3' xb
          obtain ⟨m', rfl⟩ : ∃ m', k = m' + 3 := ⟨k - 3, by omega⟩
          let kmS : S := ⟨m' + 3, hk⟩
          let jm : J := ⟨some ⟨kmS, xb⟩, fun _ h => by
            have := Sigma.mk.inj_iff.mp (Option.some.inj h)
            have h12 : kmS.1 = k2S.1 := congrArg Subtype.val this.1
            dsimp only [kmS, k2S] at h12
            omega⟩
          have hgjm : g jm = E.zPerQbar L' (m' + 3) xb.1 := by
            change ((1 : Qbar) : ℂ) * E.zPerQbar L' (m' + 3) xb.1 +
              ((0 : Qbar) : ℂ) * T_const ^ (m' + 3) = _
            simp
          rw [← hgjm]
          exact IntermediateField.subset_adjoin Qbar _ ⟨jm, rfl⟩
        exact hgj idx.k hk_memS hk3 ⟨x, hfk_sub hx⟩
      rcases hper3 with ⟨ck, hck⟩
      have htau_mem : gaussSumC (conjChar idx.χ) ∈ Qbar := gaussSumC_mem_Qbar (conjChar idx.χ)
      have htau_ne : gaussSumC (conjChar idx.χ) ≠ 0 := gaussSumC_conj_ne_zero idx.χ idx.hnc.2.1
      have hz_form : z = (gaussSumC (conjChar idx.χ))⁻¹ *
          (E.zPerQbar L' idx.k w3 - (ck : ℂ) * T_const ^ idx.k) := by
        rw [hz_eq]
        have hsub : gaussSumC (conjChar idx.χ) * idx.val =
            E.zPerQbar L' idx.k w3 - (ck : ℂ) * T_const ^ idx.k := by linear_combination -hck
        rw [← hsub, inv_mul_cancel_left₀ htau_ne]
      rw [hz_form]
      exact Kg.mul_mem (Kg.inv_mem (Kg.algebraMap_mem ⟨gaussSumC (conjChar idx.χ), htau_mem⟩))
        (Kg.sub_mem hper_w3_mem (Kg.mul_mem (Kg.algebraMap_mem ck) (Kg.pow_mem hT_mem idx.k)))
  -- Lift P to MvPolynomial ι Kg
  let Kg_over_QbarPi : IntermediateField QbarPi ℂ :=
    { carrier := Kg.carrier
      mul_mem' := fun ha hb => Kg.mul_mem ha hb
      one_mem' := Kg.one_mem
      add_mem' := fun ha hb => Kg.add_mem ha hb
      zero_mem' := Kg.zero_mem
      inv_mem' := fun {_} ha => Kg.inv_mem ha
      algebraMap_mem' := fun r => hQbarPi_le r.2 }
  have hP_coeff_Kg : ∀ m : ι →₀ ℕ, (P.coeff m : ℂ) ∈ Kg := by
    intro m
    by_cases hm : m ∈ P.support
    · have hmem_t : (P.coeff m : ℂ) ∈ IntermediateField.adjoin QbarPi (↑t : Set ℂ) := by
        refine IntermediateField.adjoin.mono QbarPi _ _ ?_ (ht_mem m hm)
        intro z hz
        simp only [t, Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe]
        exact ⟨⟨m, hm⟩, Finset.mem_attach _ _, hz⟩
      have hle_Kg : IntermediateField.adjoin QbarPi (↑t : Set ℂ) ≤ Kg_over_QbarPi := by
        rw [IntermediateField.adjoin_le_iff]
        intro z hz
        exact ht_le z hz
      exact hle_Kg hmem_t
    · have h0 : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      rw [h0]
      exact Kg.zero_mem
  let PKg : MvPolynomial ι Kg :=
    ∑ m ∈ P.support, MvPolynomial.monomial m ⟨(P.coeff m : ℂ), hP_coeff_Kg m⟩
  have hPKg_eval : MvPolynomial.aeval y PKg = 0 := by
    have heq : MvPolynomial.aeval y PKg = MvPolynomial.aeval y P := by
      simp only [PKg, map_sum, MvPolynomial.aeval_monomial]
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      rfl
    rw [heq, hP]
  have hPKg_zero : PKg = 0 := algebraicIndependent_iff.mp hAlgKg PKg hPKg_eval
  apply MvPolynomial.ext
  intro m
  have h0P : (0 : MvPolynomial ι FwtNe2).coeff m = 0 := rfl
  rw [h0P]
  by_cases hm : m ∈ P.support
  · have hcm : PKg.coeff m = ⟨(P.coeff m : ℂ), hP_coeff_Kg m⟩ := by
      simp only [PKg, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hne; simp [hne]
      · intro h; exact absurd hm h
    rw [hPKg_zero] at hcm
    have h0c : (0 : MvPolynomial ι Kg).coeff m = 0 := rfl
    rw [h0c] at hcm
    have hval : (P.coeff m : ℂ) = 0 := congrArg Subtype.val hcm.symm
    exact Subtype.ext hval
  · exact MvPolynomial.notMem_support_iff.mp hm

/-- Helper: a single nonzero weight-2 vector with period `0 mod T^2 ℚ̄` contradicts `hPrim`. -/
private lemma zero_of_wt2_modTkQbar_zero
    (E : MotivicExtSystem)
    (hPrim : PrimCriterionHyp E)
    (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    (v : Qbar ⊗[ℚ] E.V F 2)
    (hper : ModTkQbar 2 0 (E.zPerQbar F 2 v)) :
    v = 0 := by
  by_contra hv0
  let S : Finset ℕ := {2}
  have hS : ∀ k ∈ S, 1 ≤ k := fun k hk => by rw [Finset.mem_singleton.mp hk]; omega
  let ι : S → Type := fun _ => Unit
  let vf : (k : S) → ι k → Qbar ⊗[ℚ] E.V F k.1 := fun k _ =>
    transportExtVec E (Finset.mem_singleton.mp k.2).symm v
  have hvf : ∀ k : S, LinearIndependent Qbar (vf k) := by
    intro ⟨kval, hk⟩
    have hk2 : kval = 2 := Finset.mem_singleton.mp hk
    subst hk2
    exact li_unit hv0
  let αf : (k : S) → ι k → ℂ := fun _ _ => 0
  have hαf : ∀ (k : S) (i : ι k), ModTkQbar k.1 (αf k i) (E.zPerQbar F k.1 (vf k i)) := by
    intro ⟨kval, hk⟩ _
    have hk2 : kval = 2 := Finset.mem_singleton.mp hk
    subst hk2
    exact hper
  have hAlg := hPrim F S hS ι vf hvf αf hαf (fun _ _ => 1) (fun _ _ => one_ne_zero) (fun _ _ => 0)
  let o0 : Option ((k : S) × ι k) := some ⟨⟨2, Finset.mem_singleton_self 2⟩, ()⟩
  let f0 : Option ((k : S) × ι k) → ℂ := fun o =>
    Option.elim o (Real.pi : ℂ)
      (fun p => ((1 : Qbar) : ℂ) * αf p.1 p.2 + ((0 : Qbar) : ℂ) * T_const ^ p.1.1)
  have hzero : f0 o0 = 0 := by simp [f0, o0, αf]
  have hX : MvPolynomial.aeval f0 (MvPolynomial.X o0 : MvPolynomial _ Qbar) = (0 : ℂ) := by
    rw [MvPolynomial.aeval_X, hzero]
  have hX0 := algebraicIndependent_iff.mp hAlg (MvPolynomial.X o0) hX
  exact MvPolynomial.X_ne_zero o0 hX0

end Weight2Engine

/-! ## Theorem 1.2(1): Exact Rank Formula `(1.1)` -/

theorem thm_1_2_part1_exact_rank_proved
    (E : MotivicExtSystem)
    (hD : DirichletMotivicInput E)
    (hPrim : PrimCriterionHyp E)
    (hGal : GaloisNonvanishingHyp E hD)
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
      (Module.finrank Qbar (Submodule.span Qbar (Set.range vecs)) : Cardinal) := by
  classical
  intro vals vecs
  -- For every u : Fin s ⊕ Fin t, find nonzero λ_u ∈ Qbar such that per(vecs u) ≡ λ_u * vals u (mod T^2 Qbar)
  have hI_mem : Complex.I ∈ Qbar :=
    ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by simp⟩
  let lam_u : Fin s ⊕ Fin t → Qbar :=
    Sum.elim (fun _ => ⟨Complex.I, hI_mem⟩)
      (fun b => ⟨gaussSumC (conjChar (χ b)), gaussSumC_mem_Qbar (conjChar (χ b))⟩)
  have hlam_ne : ∀ u, lam_u u ≠ 0 := by
    intro u
    rcases u with a | b
    · intro h0; exact Complex.I_ne_zero (congrArg Subtype.val h0)
    · intro h0
      exact gaussSumC_conj_ne_zero (χ b) (hχ b).2.1 (congrArg Subtype.val h0)
  have hper_u : ∀ u, ModTkQbar 2 ((lam_u u : ℂ) * vals u) (E.zPerQbar L 2 (vecs u)) := by
    intro u
    rcases u with a | b
    · have hsep := (lemma_4_2_conjugation_separation_proved E H hRog L hL).2 (M a) (hML a)
      have hmod := modTkQbar_of_modPiSqQ (modPiSqQ_symm hsep.1)
      simpa only [vals, vecs, lam_u, Sum.elim_inl, zPerQbar_tmul, IntermediateField.coe_one,
        one_mul] using hmod
    · have hbc := baseChangeQbar_period E (hNL b) 2 (v2 b)
      exact modTkQbar_symm (modTkQbar_trans hbc (hv2_per b))
  -- Choose a subset Bset ⊆ Set.range vecs that is a Qbar-basis of W = span (range vecs)
  let W := Submodule.span Qbar (Set.range vecs)
  obtain ⟨Bset, hB_sub, hB_span, hB_li⟩ :=
    exists_linearIndependent Qbar (Set.range vecs)
  have hB_fin : Bset.Finite := (Set.finite_range vecs).subset hB_sub
  let _ : Fintype Bset := hB_fin.fintype
  have hpre : ∀ x : Bset, ∃ u : Fin s ⊕ Fin t, vecs u = x.1 := fun x => hB_sub x.2
  choose idx hidx using hpre
  have hvecs_li : LinearIndependent Qbar (vecs ∘ idx) := by
    have hcomp : vecs ∘ idx = Subtype.val := funext hidx
    rw [hcomp]
    exact hB_li
  have hcard_eq : Fintype.card Bset = Module.finrank Qbar W := by
    let vW : Bset → W := fun x => ⟨x.1, Submodule.subset_span (hB_sub x.2)⟩
    let bW : Module.Basis Bset Qbar W :=
      Module.Basis.mk
        (v := vW)
        (hB_li.of_comp W.subtype)
        (by
          rw [← Submodule.map_le_map_iff_of_injective (f := W.subtype) Subtype.val_injective]
          rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span]
          have himg : W.subtype '' Set.range vW = Bset := by
            ext z
            simp only [Set.mem_image, Set.mem_range, vW, Submodule.coe_subtype]
            constructor
            · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact x.2
            · intro hz; exact ⟨⟨z, Submodule.subset_span (hB_sub hz)⟩, ⟨⟨z, hz⟩, rfl⟩, rfl⟩
          rw [himg, hB_span])
    exact (Module.finrank_eq_card_basis bW).symm
  -- Algebraic independence of Y := vals ∘ idx over FwtNe2
  let Y : Bset → ℂ := vals ∘ idx
  have hY_indep : AlgebraicIndependent FwtNe2 Y := by
    refine algIndep_FwtNe2_of_wt2 E hD hPrim hGal L (vecs ∘ idx) hvecs_li Y
      (fun x => (lam_u (idx x) : ℂ) * Y x) (fun x => hper_u (idx x))
      (fun x => (lam_u (idx x))⁻¹) (fun x => inv_ne_zero (hlam_ne (idx x)))
      (fun _ => 0) (fun x => ?_)
    have hne : (lam_u (idx x) : ℂ) ≠ 0 := fun h0 => hlam_ne (idx x) (Subtype.ext h0)
    have hinv : (((lam_u (idx x))⁻¹ : Qbar) : ℂ) = (lam_u (idx x) : ℂ)⁻¹ :=
      map_inv₀ (algebraMap Qbar ℂ) _
    rw [hinv]
    simp only [IntermediateField.coe_zero, zero_mul, add_zero, inv_mul_cancel_left₀ hne]
  -- Every vals u lies in IntermediateField.adjoin FwtNe2 (Set.range Y)
  have hvals_mem : ∀ u, vals u ∈ IntermediateField.adjoin FwtNe2 (Set.range Y) := by
    intro u
    let K_Y := IntermediateField.adjoin FwtNe2 (Set.range Y)
    have hT2_mem : T_const ^ 2 ∈ K_Y :=
      K_Y.algebraMap_mem ⟨T_const ^ 2, QbarPi_le_FwtNe2 ⟨T_const ^ 2, QbarPi.pow_mem T_const_mem_QbarPi 2⟩⟩
    have hQbar_mem : ∀ c : Qbar, (c : ℂ) ∈ K_Y := fun c =>
      K_Y.algebraMap_mem ⟨(c : ℂ), QbarPi_le_FwtNe2 ⟨(c : ℂ), Qbar_le_QbarPi_sub c⟩⟩
    have hvec_mem : vecs u ∈ Submodule.span Qbar Bset := by
      rw [hB_span]
      exact Submodule.subset_span ⟨u, rfl⟩
    rw [Submodule.mem_span_set] at hvec_mem
    rcases hvec_mem with ⟨f, hf_sub, hsum⟩
    have hper_eq : E.zPerQbar L 2 (vecs u) =
        ∑ x ∈ f.support, (f x : ℂ) * E.zPerQbar L 2 x := by
      rw [← hsum, map_finsuppSum]
      simp only [Finsupp.sum, map_smul]
      rfl
    have hper_mem : E.zPerQbar L 2 (vecs u) ∈ K_Y := by
      rw [hper_eq]
      refine K_Y.sum_mem fun x hx => ?_
      refine K_Y.mul_mem (hQbar_mem (f x)) ?_
      have hxB : x ∈ Bset := hf_sub hx
      let xb : Bset := ⟨x, hxB⟩
      change E.zPerQbar L 2 xb.1 ∈ K_Y
      rw [← hidx xb]
      rcases hper_u (idx xb) with ⟨c_x, hc_x⟩
      have heq : E.zPerQbar L 2 (vecs (idx xb)) =
          (lam_u (idx xb) : ℂ) * Y xb - (c_x : ℂ) * T_const ^ 2 := by
        dsimp only [Y, Function.comp_apply]
        linear_combination -hc_x
      rw [heq]
      exact K_Y.sub_mem
        (K_Y.mul_mem (hQbar_mem _) (IntermediateField.subset_adjoin FwtNe2 _ ⟨xb, rfl⟩))
        (K_Y.mul_mem (hQbar_mem c_x) hT2_mem)
    rcases hper_u u with ⟨c_u, hc_u⟩
    have hne : (lam_u u : ℂ) ≠ 0 := fun h0 => hlam_ne u (Subtype.ext h0)
    have hval_eq : vals u = (lam_u u : ℂ)⁻¹ *
        (E.zPerQbar L 2 (vecs u) + (c_u : ℂ) * T_const ^ 2) := by
      have h1 : (lam_u u : ℂ) * vals u = E.zPerQbar L 2 (vecs u) + (c_u : ℂ) * T_const ^ 2 := by
        linear_combination hc_u
      rw [← h1, inv_mul_cancel_left₀ hne]
    rw [hval_eq]
    exact K_Y.mul_mem (K_Y.inv_mem (hQbar_mem (lam_u u)))
      (K_Y.add_mem hper_mem (K_Y.mul_mem (hQbar_mem c_u) hT2_mem))
  -- Therefore adjoin FwtNe2 (range vals) = adjoin FwtNe2 (range Y)
  have hfield_eq : IntermediateField.adjoin FwtNe2 (Set.range vals) =
      IntermediateField.adjoin FwtNe2 (Set.range Y) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨u, rfl⟩
      exact hvals_mem u
    · refine IntermediateField.adjoin.mono FwtNe2 _ _ ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨idx x, rfl⟩
  -- Show Y viewed inside K_val := adjoin FwtNe2 (range vals) is a transcendence basis over FwtNe2
  let K_val := IntermediateField.adjoin FwtNe2 (Set.range vals)
  let Y' : Bset → K_val := fun x => ⟨Y x, IntermediateField.subset_adjoin FwtNe2 _ ⟨idx x, rfl⟩⟩
  have hmap_aeval : ∀ P : MvPolynomial Bset FwtNe2,
      (MvPolynomial.aeval Y' P : ℂ) = MvPolynomial.aeval Y P := fun P => by
    change K_val.val.toRingHom (MvPolynomial.eval₂ (algebraMap FwtNe2 K_val) Y' P) =
      MvPolynomial.eval₂ (algebraMap FwtNe2 ℂ) Y P
    rw [MvPolynomial.hom_eval₂]
    rfl
  have hY'_indep : AlgebraicIndependent FwtNe2 Y' := by
    rw [algebraicIndependent_iff] at hY_indep ⊢
    intro P hP
    apply hY_indep P
    rw [← hmap_aeval P, hP]
    rfl
  have hKval_alg : Algebra.IsAlgebraic (Algebra.adjoin FwtNe2 (Set.range Y')) K_val := by
    constructor
    intro z
    have hz : (z : ℂ) ∈ IntermediateField.adjoin FwtNe2 (Set.range Y) := by
      rw [← hfield_eq]; exact z.2
    rw [IntermediateField.mem_adjoin_iff_div] at hz
    rcases hz with ⟨a, ha, b, hb, hdiv⟩
    have hlift : ∀ w ∈ Algebra.adjoin FwtNe2 (Set.range Y),
        ∃ w' : Algebra.adjoin FwtNe2 (Set.range Y'), ((w' : K_val) : ℂ) = w := by
      intro w hw
      rw [Algebra.adjoin_range_eq_range_aeval] at hw
      rcases hw with ⟨P, rfl⟩
      refine ⟨⟨MvPolynomial.aeval Y' P,
        Algebra.adjoin_range_eq_range_aeval FwtNe2 Y' ▸ ⟨P, rfl⟩⟩, hmap_aeval P⟩
    obtain ⟨a', ha'⟩ := hlift a ha
    obtain ⟨b', hb'⟩ := hlift b hb
    by_cases hb0 : b = 0
    · rw [hb0, div_zero] at hdiv
      have hz0 : z = 0 := Subtype.ext hdiv
      rw [hz0]
      exact isAlgebraic_zero
    · have hb'0 : b' ≠ 0 := fun h0 => hb0 (by rw [← hb', h0]; rfl)
      refine ⟨Polynomial.C b' * Polynomial.X - Polynomial.C a', ?_, ?_⟩
      · intro hpoly
        have h1 := congrArg (fun p => Polynomial.coeff p 1) hpoly
        simp [Polynomial.coeff_C] at h1
        exact hb'0 h1
      · apply Subtype.ext
        have hmul : (b : ℂ) * (z : ℂ) = a := by
          rw [hdiv, mul_div_cancel₀ _ hb0]
        simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change ((b' : K_val) : ℂ) * (z : ℂ) - ((a' : K_val) : ℂ) = 0
        rw [hb', ha']
        linear_combination hmul
  have hTB : IsTranscendenceBasis FwtNe2 Y' :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hY'_indep, hKval_alg⟩
  have htrdeg := hTB.cardinalMk_eq_trdeg
  rw [← htrdeg, Cardinal.mk_fintype, hcard_eq]

/-! ## Theorem 1.2(2): Volume Transcendence, `D_2` Injectivity, and Mixed Volume Independence -/

theorem thm_1_2_part2_volumes_and_D2_proved
    (E : MotivicExtSystem)
    (hD : DirichletMotivicInput E)
    (hPrim : PrimCriterionHyp E)
    (hGal : GaloisNonvanishingHyp E hD)
    (H : BlochRegulatorInput)
    (hRog : MotivicRogersBridge E H) :
    (∀ (M : HyperbolicManifoldData H), Transcendental FwtNe2 (M.vol : ℂ)) ∧
    (∀ (M : NonorientableHyperbolicData H), Transcendental FwtNe2 (M.vol : ℂ)) ∧
    (∀ (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (hL : IsConjStable L)
      (x : H.B L), H.B_gal L (conjAut hL) x = -x → H.D2 L x = 0 → x = 0) ∧
    (∀ {s : ℕ} (M : Fin s → HyperbolicManifoldData H) (q : Fin s → ℚ),
      (∀ a, q a ≠ 0) →
      LinearIndependent ℚ (fun a => (q a : ℝ) * (M a).vol) →
      AlgebraicIndependent FwtNe2 (fun a => ((q a : ℂ) * (M a).vol))) := by
  have hI_mem : Complex.I ∈ Qbar :=
    ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by simp⟩
  have hnegI_ne : (⟨-Complex.I, Qbar.neg_mem hI_mem⟩ : Qbar) ≠ 0 := by
    intro h0; exact (neg_ne_zero.mpr Complex.I_ne_zero) (congrArg Subtype.val h0)
  have horient : ∀ (M : HyperbolicManifoldData H), Transcendental FwtNe2 (M.vol : ℂ) := by
    intro M
    obtain ⟨L, hLfin, hL, hML⟩ := exists_conjStable_sup (fun _ : Unit => M.kM)
    let _ := hLfin
    have hbm_ne : H.minusPart hL (H.B_map (hML ()) M.betaM) ≠ 0 :=
      minusPart_ne_zero_of_manifold H M L hL (hML ())
    have hv_ne : (1 : Qbar) ⊗ₜ[ℚ] hRog.Psi L (H.minusPart hL (H.B_map (hML ()) M.betaM)) ≠ 0 := by
      have hli := linearIndependent_one_tmul
        (v := fun _ : Unit => hRog.Psi L (H.minusPart hL (H.B_map (hML ()) M.betaM)))
        (li_unit (by
          intro h0; exact hbm_ne ((hRog.Psi L).injective (by rwa [map_zero]))))
      exact hli.ne_zero ()
    have hsep := (lemma_4_2_conjugation_separation_proved E H hRog L hL).2 M (hML ())
    have hAlg := algIndep_FwtNe2_of_wt2 E hD hPrim hGal L
      (fun _ : Unit => (1 : Qbar) ⊗ₜ[ℚ] hRog.Psi L (H.minusPart hL (H.B_map (hML ()) M.betaM)))
      (li_unit hv_ne)
      (fun _ : Unit => (M.vol : ℂ))
      (fun _ : Unit => Complex.I * (M.vol : ℂ))
      (fun _ => by
        simpa only [zPerQbar_tmul, IntermediateField.coe_one, one_mul] using
          modTkQbar_of_modPiSqQ (modPiSqQ_symm hsep.1))
      (fun _ => ⟨-Complex.I, Qbar.neg_mem hI_mem⟩) (fun _ => hnegI_ne)
      (fun _ => 0)
      (fun _ => by
        change (M.vol : ℂ) = (-Complex.I) * (Complex.I * (M.vol : ℂ)) + 0 * T_const ^ 2
        ring_nf; rw [Complex.I_sq]; ring)
    exact transcendental_of_algIndep_unit hAlg
  refine ⟨horient, ?_, ?_, ?_⟩
  · -- Nonorientable: vol = cover.vol / 2
    intro M
    have htr := horient M.cover
    rw [M.vol_eq_half]
    push_cast
    intro halg
    apply htr
    have h2 : (2 : ℂ) ∈ FwtNe2 := by
      have : (2 : ℂ) = 1 + 1 := by norm_num
      rw [this]; exact FwtNe2.add_mem FwtNe2.one_mem FwtNe2.one_mem
    have heq : (M.cover.vol : ℂ) = (2 : ℂ) * ((M.cover.vol : ℂ) / 2) := by ring
    rw [heq]
    exact IsAlgebraic.mul (isAlgebraic_algebraMap (⟨2, h2⟩ : FwtNe2)) halg
  · -- Injectivity of D2 on B(L)^-
    intro L hLfin hL x hanti hD2
    let _ := hLfin
    have hxminus : H.minusPart hL x = x := by
      simp only [BlochRegulatorInput.minusPart, hanti, sub_neg_eq_add]
      rw [← two_smul ℚ x, smul_smul]
      norm_num
    have hsep := ((lemma_4_2_conjugation_separation_proved E H hRog L hL).1 x).1
    rw [hxminus, hD2, Complex.ofReal_zero, mul_zero] at hsep
    have hper0 : ModTkQbar 2 0 (E.zPerQbar L 2 ((1 : Qbar) ⊗ₜ[ℚ] hRog.Psi L x)) := by
      simpa only [zPerQbar_tmul, IntermediateField.coe_one, one_mul] using
        modTkQbar_of_modPiSqQ (modPiSqQ_symm hsep)
    have ht0 : (1 : Qbar) ⊗ₜ[ℚ] hRog.Psi L x = 0 :=
      zero_of_wt2_modTkQbar_zero E hPrim L _ hper0
    by_contra hx0
    have hPsi_ne : hRog.Psi L x ≠ 0 := fun h0 => hx0 ((hRog.Psi L).injective (by rwa [map_zero]))
    have hli := linearIndependent_one_tmul (v := fun _ : Unit => hRog.Psi L x) (li_unit hPsi_ne)
    exact hli.ne_zero () ht0
  · -- Mixed volumes {q_a * vol(M_a)}
    intro s M q hq hli_vol
    obtain ⟨L, hLfin, hL, hML⟩ := exists_conjStable_sup (fun a : Fin s => (M a).kM)
    let _ := hLfin
    let bVec : Fin s → H.B L := fun a => (q a) • H.minusPart hL (H.B_map (hML a) (M a).betaM)
    have hbVec_li : LinearIndependent ℚ bVec := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hD2_sum := congrArg (H.D2 L) hc
      rw [D2_linear_sum] at hD2_sum
      have hD2_zero : H.D2 L 0 = 0 := by simp [BlochRegulatorInput.D2]
      rw [hD2_zero] at hD2_sum
      have hD2_eq : ∀ a : Fin s, H.D2 L (c a • bVec a) = (c a : ℝ) * ((q a : ℝ) * (M a).vol) := by
        intro a
        rw [D2_linear_smul, D2_linear_smul, D2_minusPart, D2_map_eq, ← (M a).vol_eq_D2]
      have hlin : ∑ a : Fin s, (c a) • ((q a : ℝ) * (M a).vol) = 0 := by
        simpa only [hD2_eq, Rat.smul_def] using hD2_sum
      exact (Fintype.linearIndependent_iff.mp hli_vol) c hlin
    have hPsi_li : LinearIndependent ℚ (fun a => hRog.Psi L (bVec a)) :=
      hbVec_li.map' (hRog.Psi L).toLinearMap (LinearMap.ker_eq_bot.mpr (hRog.Psi L).injective)
    have hQbar_li : LinearIndependent Qbar (fun a => (1 : Qbar) ⊗ₜ[ℚ] hRog.Psi L (bVec a)) :=
      linearIndependent_one_tmul hPsi_li
    refine algIndep_FwtNe2_of_wt2 E hD hPrim hGal L
      (fun a => (1 : Qbar) ⊗ₜ[ℚ] hRog.Psi L (bVec a)) hQbar_li
      (fun a => (q a : ℂ) * (M a).vol)
      (fun a => Complex.I * ((q a : ℂ) * (M a).vol))
      (fun a => ?_)
      (fun _ => ⟨-Complex.I, Qbar.neg_mem hI_mem⟩) (fun _ => hnegI_ne)
      (fun _ => 0)
      (fun a => by
        change (q a : ℂ) * (M a).vol =
          (-Complex.I) * (Complex.I * ((q a : ℂ) * (M a).vol)) + 0 * T_const ^ 2
        ring_nf; rw [Complex.I_sq]; ring)
    have hsep := ((lemma_4_2_conjugation_separation_proved E H hRog L hL).2 (M a) (hML a)).1
    have hsmul : ModTkQbar 2 ((q a : ℂ) * (Complex.I * (M a).vol))
        ((q a : ℂ) * E.zPer L 2 (hRog.Psi L (H.minusPart hL (H.B_map (hML a) (M a).betaM)))) := by
      have h1 := modTkQbar_smul (q a : Qbar) (modTkQbar_of_modPiSqQ (modPiSqQ_symm hsep))
      have hcast : (((q a : Qbar) : ℂ)) = (q a : ℂ) := by
        change ((algebraMap ℚ Qbar (q a) : Qbar) : ℂ) = (q a : ℂ)
        exact map_ratCast (algebraMap ℚ ℂ) (q a)
      simpa only [hcast] using h1
    have hper_eq : E.zPerQbar L 2 ((1 : Qbar) ⊗ₜ[ℚ] hRog.Psi L (bVec a)) =
        (q a : ℂ) * E.zPer L 2 (hRog.Psi L (H.minusPart hL (H.B_map (hML a) (M a).betaM))) := by
      simp only [zPerQbar_tmul, IntermediateField.coe_one, one_mul, bVec, map_smul]
      rw [Algebra.smul_def, eq_ratCast]
    rw [hper_eq]
    simpa only [mul_left_comm] using hsmul

/-! ## Theorem 1.2(3): RNY Conjecture, CS Transcendence, and Galois Descent -/

theorem thm_1_2_part3_cs_and_rny_proved
    (E : MotivicExtSystem)
    (hD : DirichletMotivicInput E)
    (hPrim : PrimCriterionHyp E)
    (hGal : GaloisNonvanishingHyp E hD)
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
      ∀ z : ℂ, z ∈ K → starRingEnd ℂ z ∈ K → z.im = 0) := by
  have hI_mem : Complex.I ∈ Qbar :=
    ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by simp⟩
  have hnegI_ne : (⟨-Complex.I, Qbar.neg_mem hI_mem⟩ : Qbar) ≠ 0 := by
    intro h0; exact (neg_ne_zero.mpr Complex.I_ne_zero) (congrArg Subtype.val h0)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Injectivity of ρ : B(F)_ℚ → ℂ/ℚ
    intro F hFfin x hrho
    let _ := hFfin
    have hmul : ModPiSqQ (2 * (Real.pi : ℂ) ^ 2 * H.rhoLift F x) 0 := by
      simpa only [mul_zero] using modPiSqQ_of_modQ_mul hrho
    have hper0 : ModTkQbar 2 0 (E.zPerQbar F 2 ((1 : Qbar) ⊗ₜ[ℚ] hRog.Psi F x)) := by
      simpa only [zPerQbar_tmul, IntermediateField.coe_one, one_mul] using
        modTkQbar_of_modPiSqQ (modPiSqQ_symm (modPiSqQ_trans (hRog.Psi_period F x) hmul))
    have ht0 := zero_of_wt2_modTkQbar_zero E hPrim F _ hper0
    by_contra hx0
    have hPsi_ne : hRog.Psi F x ≠ 0 := fun h0 => hx0 ((hRog.Psi F).injective (by rwa [map_zero]))
    have hli := linearIndependent_one_tmul (v := fun _ : Unit => hRog.Psi F x) (li_unit hPsi_ne)
    exact hli.ne_zero () ht0
  · -- (2) CS(M) ∈ π² ℚ ↔ β⁺(M) = 0
    intro M L hLfin hL hML
    let _ := hLfin
    have hsep := ((lemma_4_2_conjugation_separation_proved E H hRog L hL).2 M hML).2
    constructor
    · intro hcs
      have hneg_cs : ModPiSqQ (-(M.cs : ℂ)) 0 := by
        rcases hcs with ⟨q, hq⟩
        exact ⟨-q, by push_cast; linear_combination -hq⟩
      have hper0 : ModTkQbar 2 0
          (E.zPerQbar L 2 ((1 : Qbar) ⊗ₜ[ℚ] hRog.Psi L (H.plusPart hL (H.B_map hML M.betaM)))) := by
        simpa only [zPerQbar_tmul, IntermediateField.coe_one, one_mul] using
          modTkQbar_of_modPiSqQ (modPiSqQ_symm (modPiSqQ_trans hsep hneg_cs))
      have ht0 := zero_of_wt2_modTkQbar_zero E hPrim L _ hper0
      by_contra hp0
      have hPsi_ne : hRog.Psi L (H.plusPart hL (H.B_map hML M.betaM)) ≠ 0 :=
        fun h0 => hp0 ((hRog.Psi L).injective (by rwa [map_zero]))
      have hli := linearIndependent_one_tmul
        (v := fun _ : Unit => hRog.Psi L (H.plusPart hL (H.B_map hML M.betaM)))
        (li_unit hPsi_ne)
      exact hli.ne_zero () ht0
    · intro hp0
      rw [hp0, map_zero, map_zero] at hsep
      rcases hsep with ⟨q, hq⟩
      exact ⟨q, by linear_combination hq⟩
  · -- (3) β⁺(M) ≠ 0 → (vol(M), cs') alg indep over FwtNe2 AND cs'/π² trans over FwtNe2(vol(M))
    intro M L hLfin hL hML hWp cs' hcs'
    let _ := hLfin
    let bm := H.minusPart hL (H.B_map hML M.betaM)
    let bp := H.plusPart hL (H.B_map hML M.betaM)
    have hbm_ne : bm ≠ 0 := minusPart_ne_zero_of_manifold H M L hL hML
    have hcbm : H.B_gal L (conjAut hL) bm = -bm := B_gal_conj_minusPart H hL _
    have hcbp : H.B_gal L (conjAut hL) bp = bp := B_gal_conj_plusPart H hL _
    have hpair_li : LinearIndependent ℚ (fun b : Bool => if b then bm else bp) := by
      rw [Fintype.linearIndependent_iff]
      intro f hf
      have hf' : f true • bm + f false • bp = 0 := by simpa [Fintype.sum_bool] using hf
      have hconj := congrArg (H.B_gal L (conjAut hL)) hf'
      rw [map_add, map_smul, map_smul, map_zero, hcbm, hcbp, smul_neg] at hconj
      have hadd : (2 * f false) • bp = 0 := by
        have := congrArg₂ (· + ·) hf' hconj
        simp only [add_zero] at this
        have h2 : (f true • bm + f false • bp) + (-(f true • bm) + f false • bp) =
            (2 * f false) • bp := by rw [two_mul, add_smul]; abel
        rwa [h2] at this
      have hsub : (2 * f true) • bm = 0 := by
        have := congrArg₂ (· - ·) hf' hconj
        simp only [sub_zero] at this
        have h2 : (f true • bm + f false • bp) - (-(f true • bm) + f false • bp) =
            (2 * f true) • bm := by rw [two_mul, add_smul]; abel
        rwa [h2] at this
      have hf_false : f false = 0 := by
        rcases smul_eq_zero.mp hadd with h2f | hbp0
        · linarith
        · exact absurd hbp0 hWp
      have hf_true : f true = 0 := by
        rcases smul_eq_zero.mp hsub with h2t | hbm0
        · linarith
        · exact absurd hbm0 hbm_ne
      intro b; cases b <;> assumption
    have hPsi_li : LinearIndependent ℚ (fun b : Bool => hRog.Psi L (if b then bm else bp)) :=
      hpair_li.map' (hRog.Psi L).toLinearMap (LinearMap.ker_eq_bot.mpr (hRog.Psi L).injective)
    have hQbar_li : LinearIndependent Qbar
        (fun b : Bool => (1 : Qbar) ⊗ₜ[ℚ] hRog.Psi L (if b then bm else bp)) :=
      linearIndependent_one_tmul hPsi_li
    have hsep := (lemma_4_2_conjugation_separation_proved E H hRog L hL).2 M hML
    have hAlgPair : AlgebraicIndependent FwtNe2
        (fun b : Bool => if b then (M.vol : ℂ) else (cs' : ℂ)) := by
      refine algIndep_FwtNe2_of_wt2 E hD hPrim hGal L
        (fun b : Bool => (1 : Qbar) ⊗ₜ[ℚ] hRog.Psi L (if b then bm else bp)) hQbar_li
        (fun b : Bool => if b then (M.vol : ℂ) else (cs' : ℂ))
        (fun b : Bool => if b then Complex.I * (M.vol : ℂ) else -(cs' : ℂ))
        (fun b => by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, zPerQbar_tmul, IntermediateField.coe_one, one_mul]
            have hneg : ModPiSqQ (-(cs' : ℂ)) (-(M.cs : ℂ)) := by
              rcases hcs' with ⟨q, hq⟩
              exact ⟨-q, by push_cast; linear_combination -hq⟩
            exact modTkQbar_of_modPiSqQ (modPiSqQ_trans hneg (modPiSqQ_symm hsep.2))
          · simp only [↓reduceIte, zPerQbar_tmul, IntermediateField.coe_one, one_mul]
            exact modTkQbar_of_modPiSqQ (modPiSqQ_symm hsep.1))
        (fun b => if b then ⟨-Complex.I, Qbar.neg_mem hI_mem⟩ else (-1 : Qbar))
        (fun b => by cases b <;> [exact neg_ne_zero.mpr one_ne_zero; exact hnegI_ne])
        (fun _ => 0)
        (fun b => by
          cases b
          · change (cs' : ℂ) = (-1 : ℂ) * (-(cs' : ℂ)) + 0 * T_const ^ 2
            ring
          · change (M.vol : ℂ) = (-Complex.I) * (Complex.I * (M.vol : ℂ)) + 0 * T_const ^ 2
            ring_nf; rw [Complex.I_sq]; ring)
    refine ⟨hAlgPair, ?_⟩
    -- Deduce Transcendental (adjoin FwtNe2 {M.vol}) (cs' / π²) from hAlgPair
    let hEquiv : Unit ⊕ Unit ≃ Bool :=
      { toFun := Sum.elim (fun _ => false) (fun _ => true)
        invFun := fun b => if b then Sum.inr () else Sum.inl ()
        left_inv := fun x => by rcases x with ⟨⟩ | ⟨⟩ <;> rfl
        right_inv := fun b => by cases b <;> rfl }
    have hAlgSum : AlgebraicIndependent FwtNe2
        (Sum.elim (fun _ : Unit => (cs' : ℂ)) (fun _ : Unit => (M.vol : ℂ))) := by
      have hcomp : Sum.elim (fun _ : Unit => (cs' : ℂ)) (fun _ : Unit => (M.vol : ℂ)) =
          (fun b : Bool => if b then (M.vol : ℂ) else (cs' : ℂ)) ∘ hEquiv := by
        funext x; rcases x with ⟨⟩ | ⟨⟩ <;> simp [hEquiv]
      rw [hcomp]
      exact hAlgPair.comp hEquiv hEquiv.injective
    have hAlgAdj : AlgebraicIndependent (IntermediateField.adjoin FwtNe2 {(M.vol : ℂ)})
        (fun _ : Unit => (cs' : ℂ)) := by
      have h1 := algIndep_adjoin_of_sum hAlgSum
      have hreq : Set.range (fun _ : Unit => (M.vol : ℂ)) = {(M.vol : ℂ)} := Set.range_const
      rwa [hreq] at h1
    have htr_cs' : Transcendental (IntermediateField.adjoin FwtNe2 {(M.vol : ℂ)}) (cs' : ℂ) :=
      transcendental_of_algIndep_unit hAlgAdj
    intro halg
    apply htr_cs'
    have hpi2_mem : (Real.pi : ℂ) ^ 2 ∈ IntermediateField.adjoin FwtNe2 {(M.vol : ℂ)} := by
      have hpi_Fwt : (Real.pi : ℂ) ∈ FwtNe2 :=
        QbarPi_le_FwtNe2 ⟨(Real.pi : ℂ), IntermediateField.mem_adjoin_simple_self Qbar (Real.pi : ℂ)⟩
      exact (IntermediateField.adjoin FwtNe2 {(M.vol : ℂ)}).algebraMap_mem
        ⟨(Real.pi : ℂ) ^ 2, FwtNe2.pow_mem hpi_Fwt 2⟩
    have hpi2_ne : (Real.pi : ℂ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have heq : (cs' : ℂ) = (Real.pi : ℂ) ^ 2 * ((cs' : ℂ) / (Real.pi : ℂ) ^ 2) := by
      rw [mul_div_cancel₀ _ hpi2_ne]
    rw [heq]
    exact IsAlgebraic.mul
      (isAlgebraic_algebraMap (⟨(Real.pi : ℂ) ^ 2, hpi2_mem⟩ :
        IntermediateField.adjoin FwtNe2 {(M.vol : ℂ)}))
      halg
  · -- (4) Galois descent criterion: k(M) ∩ conj(k(M)) ⊂ ℝ → β⁺(M) ≠ 0
    intro M L hLfin hLgal hL hML hreal hp0
    let _ := hLfin
    let _ := hLgal
    let x : H.B L := H.B_map hML M.betaM
    have hcx : H.B_gal L (conjAut hL) x = -x := by
      have h2 : x + H.B_gal L (conjAut hL) x = 0 := by
        have := congrArg (fun v => (2 : ℚ) • v) hp0
        simp only [BlochRegulatorInput.plusPart, smul_smul, smul_zero] at this
        norm_num at this
        exact this
      exact eq_neg_of_add_eq_zero_right h2
    -- Construct K0 = {z ∈ M.kM | conj z ∈ M.kM} as IntermediateField ℚ ℂ
    let K0 : IntermediateField ℚ ℂ :=
      { carrier := {z : ℂ | z ∈ M.kM ∧ starRingEnd ℂ z ∈ M.kM}
        mul_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ =>
          ⟨M.kM.mul_mem ha1 hb1, by rw [map_mul]; exact M.kM.mul_mem ha2 hb2⟩
        add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ =>
          ⟨M.kM.add_mem ha1 hb1, by rw [map_add]; exact M.kM.add_mem ha2 hb2⟩
        zero_mem' := ⟨M.kM.zero_mem, by rw [map_zero]; exact M.kM.zero_mem⟩
        one_mem' := ⟨M.kM.one_mem, by rw [map_one]; exact M.kM.one_mem⟩
        inv_mem' := fun {a} ⟨ha1, ha2⟩ =>
          ⟨M.kM.inv_mem ha1, by rw [map_inv₀]; exact M.kM.inv_mem ha2⟩
        algebraMap_mem' := fun q =>
          ⟨M.kM.algebraMap_mem q, by
            change starRingEnd ℂ (q : ℂ) ∈ M.kM
            rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
            exact M.kM.algebraMap_mem q⟩ }
    have hK0_le_M : K0 ≤ M.kM := fun _ hz => hz.1
    have hK0_le_L : K0 ≤ L := le_trans hK0_le_M hML
    have hK0_fin : FiniteDimensional ℚ K0 := by
      let emb : K0 →ₗ[ℚ] M.kM := (IntermediateField.inclusion hK0_le_M).toLinearMap
      exact Module.Finite.of_injective emb (IntermediateField.inclusion hK0_le_M).injective
    let _ := hK0_fin
    -- Embed M.kM, conj(M.kM), K0 as IntermediateFields of L/ℚ to use Galois correspondence on L/ℚ
    let K1_L : IntermediateField ℚ L :=
      { carrier := {a : L | a.1 ∈ M.kM}
        mul_mem' := fun ha hb => M.kM.mul_mem ha hb
        add_mem' := fun ha hb => M.kM.add_mem ha hb
        zero_mem' := M.kM.zero_mem
        one_mem' := M.kM.one_mem
        inv_mem' := fun {_} ha => M.kM.inv_mem ha
        algebraMap_mem' := fun q => M.kM.algebraMap_mem q }
    let K2_L : IntermediateField ℚ L :=
      { carrier := {a : L | starRingEnd ℂ a.1 ∈ M.kM}
        mul_mem' := fun ha hb => by change starRingEnd ℂ (_ * _) ∈ M.kM; rw [map_mul]; exact M.kM.mul_mem ha hb
        add_mem' := fun ha hb => by change starRingEnd ℂ (_ + _) ∈ M.kM; rw [map_add]; exact M.kM.add_mem ha hb
        zero_mem' := by change starRingEnd ℂ 0 ∈ M.kM; rw [map_zero]; exact M.kM.zero_mem
        one_mem' := by change starRingEnd ℂ 1 ∈ M.kM; rw [map_one]; exact M.kM.one_mem
        inv_mem' := fun {_} ha => by change starRingEnd ℂ (_⁻¹) ∈ M.kM; rw [map_inv₀]; exact M.kM.inv_mem ha
        algebraMap_mem' := fun q => by
          change starRingEnd ℂ (q : ℂ) ∈ M.kM
          rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
          exact M.kM.algebraMap_mem q }
    let K0_L : IntermediateField ℚ L := K1_L ⊓ K2_L
    -- Stabilizer subgroup of x in L ≃ₐ[ℚ] L
    let Stab : Subgroup (L ≃ₐ[ℚ] L) :=
      { carrier := {σ | H.B_gal L σ x = x}
        mul_mem' := fun {σ τ} hσ hτ => by
          change H.B_gal L σ x = x at hσ
          change H.B_gal L τ x = x at hτ
          change H.B_gal L (σ * τ) x = x
          rw [map_mul, LinearEquiv.mul_apply, hτ, hσ]
        one_mem' := by change H.B_gal L 1 x = x; rw [map_one]; rfl
        inv_mem' := fun {σ} hσ => by
          change H.B_gal L σ x = x at hσ
          change H.B_gal L σ⁻¹ x = x
          have h1 : H.B_gal L σ (H.B_gal L σ⁻¹ x) = H.B_gal L σ x := by
            rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, hσ]; rfl
          exact (H.B_gal L σ).injective h1 }
    have hH1_le : K1_L.fixingSubgroup ≤ Stab := by
      intro σ hσ
      have hfix : ∀ a : M.kM, (σ ⟨a.1, hML a.2⟩).1 = a.1 := fun a => by
        have := hσ ⟨⟨a.1, hML a.2⟩, a.2⟩
        exact congrArg Subtype.val this
      exact ((H.B_gal_descent hML x).mpr ⟨M.betaM, rfl⟩) σ hfix
    have hH2_le : K2_L.fixingSubgroup ≤ Stab := by
      intro σ hσ
      let τ : L ≃ₐ[ℚ] L := conjAut hL * σ * conjAut hL
      have hτ_mem : τ ∈ K1_L.fixingSubgroup := by
        intro ⟨a, ha⟩
        apply Subtype.ext
        have hca : conjAut hL a ∈ K2_L := by
          change starRingEnd ℂ (starRingEnd ℂ a.1) ∈ M.kM
          rwa [Complex.conj_conj]
        have hfix : σ (conjAut hL a) = conjAut hL a := hσ ⟨conjAut hL a, hca⟩
        change starRingEnd ℂ (σ (conjAut hL a)).1 = a.1
        rw [hfix]
        exact Complex.conj_conj a.1
      have hτx : H.B_gal L τ x = x := hH1_le hτ_mem
      have h1 : H.B_gal L (conjAut hL) (H.B_gal L σ (H.B_gal L (conjAut hL) x)) = x := by
        simpa [τ, map_mul] using hτx
      rw [hcx, map_neg, map_neg] at h1
      have h2 := congrArg (H.B_gal L (conjAut hL)) h1
      rw [map_neg, B_gal_conj_invol, hcx] at h2
      exact neg_inj.mp h2
    have hsup_le : K1_L.fixingSubgroup ⊔ K2_L.fixingSubgroup ≤ Stab :=
      sup_le hH1_le hH2_le
    have hfix_K0 : K0_L.fixingSubgroup ≤ Stab := by
      have hfixed : IntermediateField.fixedField (K1_L.fixingSubgroup ⊔ K2_L.fixingSubgroup) = K0_L := by
        apply le_antisymm
        · intro a ha
          refine ⟨?_, ?_⟩
          · have ha1 : a ∈ IntermediateField.fixedField K1_L.fixingSubgroup :=
              fun ⟨σ, hσ⟩ => ha ⟨σ, Subgroup.mem_sup_left hσ⟩
            rwa [IsGalois.fixedField_fixingSubgroup K1_L] at ha1
          · have ha2 : a ∈ IntermediateField.fixedField K2_L.fixingSubgroup :=
              fun ⟨σ, hσ⟩ => ha ⟨σ, Subgroup.mem_sup_right hσ⟩
            rwa [IsGalois.fixedField_fixingSubgroup K2_L] at ha2
        · intro a ⟨ha1, ha2⟩ ⟨σ, hσ⟩
          let StabA : Subgroup (L ≃ₐ[ℚ] L) :=
            { carrier := {ρ | ρ a = a}
              mul_mem' := fun {ρ₁ ρ₂} h₁ h₂ => by
                change ρ₁ a = a at h₁; change ρ₂ a = a at h₂
                change (ρ₁ * ρ₂) a = a
                simp [AlgEquiv.mul_apply, h₂, h₁]
              one_mem' := rfl
              inv_mem' := fun {ρ} hρ => by
                change ρ a = a at hρ; change ρ⁻¹ a = a
                apply ρ.injective
                change (ρ * ρ⁻¹) a = ρ a
                rw [mul_inv_cancel, hρ]; rfl }
          have hleA : K1_L.fixingSubgroup ⊔ K2_L.fixingSubgroup ≤ StabA :=
            sup_le (fun ρ hρ => hρ ⟨a, ha1⟩) (fun ρ hρ => hρ ⟨a, ha2⟩)
          exact hleA hσ
      rw [← hfixed, IntermediateField.fixingSubgroup_fixedField]
      exact hsup_le
    have hdesc : ∀ σ : L ≃ₐ[ℚ] L, (∀ a : K0, (σ ⟨a.1, hK0_le_L a.2⟩).1 = a.1) → H.B_gal L σ x = x := by
      intro σ hσ
      apply hfix_K0
      intro ⟨a, ha⟩
      apply Subtype.ext
      exact hσ ⟨a.1, ha⟩
    obtain ⟨y, hy⟩ := (H.B_gal_descent hK0_le_L x).mp hdesc
    have hreal_K0 : ∀ z : ℂ, z ∈ K0 → z.im = 0 := fun z hz => hreal z hz.1 hz.2
    have hfixed_c : H.B_gal L (conjAut hL) x = x := by
      rw [← hy]
      exact H.B_real_fixed hK0_le_L hL hreal_K0 y
    have hx0 : x = 0 := by
      have h2x : (2 : ℚ) • x = 0 := by
        rw [two_smul]
        have : x + (-x) = 0 := add_neg_cancel x
        rwa [← hcx, hfixed_c] at this
      rcases smul_eq_zero.mp h2x with h2 | hx
      · norm_num at h2
      · exact hx
    have hvol0 : M.vol = 0 := by
      rw [M.vol_eq_D2, ← D2_map_eq H hML M.betaM]
      change H.D2 L x = 0
      rw [hx0]
      simp [BlochRegulatorInput.D2]
    linarith [M.vol_pos]
  · -- (5) Odd [K : ℚ] → K ∩ conj(K) ⊂ ℝ
    intro K hKfin hodd z hz1 hz2
    let _ := hKfin
    by_contra him
    let K0 : IntermediateField ℚ ℂ :=
      { carrier := {u : ℂ | u ∈ K ∧ starRingEnd ℂ u ∈ K}
        mul_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ =>
          ⟨K.mul_mem ha1 hb1, by rw [map_mul]; exact K.mul_mem ha2 hb2⟩
        add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ =>
          ⟨K.add_mem ha1 hb1, by rw [map_add]; exact K.add_mem ha2 hb2⟩
        zero_mem' := ⟨K.zero_mem, by rw [map_zero]; exact K.zero_mem⟩
        one_mem' := ⟨K.one_mem, by rw [map_one]; exact K.one_mem⟩
        inv_mem' := fun {_} ⟨ha1, ha2⟩ =>
          ⟨K.inv_mem ha1, by rw [map_inv₀]; exact K.inv_mem ha2⟩
        algebraMap_mem' := fun q =>
          ⟨K.algebraMap_mem q, by
            change starRingEnd ℂ (q : ℂ) ∈ K
            rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
            exact K.algebraMap_mem q⟩ }
    let K0_re : IntermediateField ℚ ℂ :=
      { carrier := {u : ℂ | u ∈ K0 ∧ u.im = 0}
        mul_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ =>
          ⟨K0.mul_mem ha1 hb1, by simp [Complex.mul_im, ha2, hb2]⟩
        add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ =>
          ⟨K0.add_mem ha1 hb1, by simp [Complex.add_im, ha2, hb2]⟩
        zero_mem' := ⟨K0.zero_mem, Complex.zero_im⟩
        one_mem' := ⟨K0.one_mem, Complex.one_im⟩
        inv_mem' := fun {_} ⟨ha1, ha2⟩ => ⟨K0.inv_mem ha1, by simp [Complex.inv_im, ha2]⟩
        algebraMap_mem' := fun q =>
          ⟨K0.algebraMap_mem q, by
            change ((q : ℂ)).im = 0
            rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_im]⟩ }
    have hK0_le_K : K0 ≤ K := fun _ hu => hu.1
    have hK0re_le_K0 : K0_re ≤ K0 := fun _ hu => hu.1
    have hK0_fin : FiniteDimensional ℚ K0 :=
      Module.Finite.of_injective (IntermediateField.inclusion hK0_le_K).toLinearMap
        (IntermediateField.inclusion hK0_le_K).injective
    have hK0re_fin : FiniteDimensional ℚ K0_re :=
      Module.Finite.of_injective (IntermediateField.inclusion (le_trans hK0re_le_K0 hK0_le_K)).toLinearMap
        (IntermediateField.inclusion (le_trans hK0re_le_K0 hK0_le_K)).injective
    let _ := hK0_fin
    let _ := hK0re_fin
    let _ : Algebra K0_re K0 := (IntermediateField.inclusion hK0re_le_K0).toAlgebra
    let _ : IsScalarTower ℚ K0_re K0 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let _ : Algebra K0 K := (IntermediateField.inclusion hK0_le_K).toAlgebra
    let _ : IsScalarTower ℚ K0 K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have h2_K0 : (2 : ℂ) ∈ K0 := by
      have : (2 : ℂ) = 1 + 1 := by norm_num
      rw [this]; exact K0.add_mem K0.one_mem K0.one_mem
    have hw_mem : z - starRingEnd ℂ z ∈ K0 :=
      K0.sub_mem ⟨hz1, hz2⟩ ⟨hz2, by rwa [Complex.conj_conj]⟩
    let w : K0 := ⟨z - starRingEnd ℂ z, hw_mem⟩
    have hw_conj : starRingEnd ℂ w.1 = -w.1 := by
      change starRingEnd ℂ (z - starRingEnd ℂ z) = -(z - starRingEnd ℂ z)
      rw [map_sub, Complex.conj_conj]; ring
    have hw_im : w.1.im = 2 * z.im := by
      change (z - starRingEnd ℂ z).im = 2 * z.im
      simp; ring
    have hw_ne : w.1 ≠ 0 := fun h0 => him (by
      have := congrArg Complex.im h0
      rw [hw_im, Complex.zero_im] at this
      linarith)
    have hbasis_li : LinearIndependent K0_re (fun b : Bool => if b then (1 : K0) else w) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : (c true : ℂ) * 1 + (c false : ℂ) * w.1 = 0 := by
        have := congrArg Subtype.val hc
        simpa [Fintype.sum_bool, Algebra.smul_def, RingHom.algebraMap_toAlgebra] using this
      have him_eq := congrArg Complex.im hc'
      have hct_im : (c true : ℂ).im = 0 := (c true).2.2
      have hcf_im : (c false : ℂ).im = 0 := (c false).2.2
      simp only [mul_one, Complex.add_im, Complex.mul_im, hct_im, hcf_im, zero_mul, add_zero,
        zero_add, Complex.zero_im, hw_im] at him_eq
      have hcf_re : (c false : ℂ).re = 0 := by
        rcases mul_eq_zero.mp him_eq with h1 | h2
        · exact h1
        · exact absurd (by linarith : z.im = 0) him
      have hcf0 : c false = 0 := Subtype.ext (Complex.ext hcf_re hcf_im)
      have hct0 : c true = 0 := by
        rw [hcf0] at hc'
        simp only [ZeroMemClass.coe_zero, zero_mul, add_zero, mul_one] at hc'
        exact Subtype.ext hc'
      intro b; cases b <;> assumption
    have hbasis_span : ⊤ ≤ Submodule.span K0_re (Set.range (fun b : Bool => if b then (1 : K0) else w)) := by
      intro u _
      have hu_conj : starRingEnd ℂ u.1 ∈ K0 := ⟨u.2.2, by rw [Complex.conj_conj]; exact u.2.1⟩
      have ha_mem : (u.1 + starRingEnd ℂ u.1) / 2 ∈ K0_re := by
        refine ⟨K0.div_mem (K0.add_mem u.2 hu_conj) h2_K0, ?_⟩
        simp [Complex.div_ofNat_im]
      have hb_mem : (u.1 - starRingEnd ℂ u.1) / (2 * w.1) ∈ K0_re := by
        refine ⟨K0.div_mem (K0.sub_mem u.2 hu_conj) (K0.mul_mem h2_K0 hw_mem), ?_⟩
        have hconj_eq : starRingEnd ℂ ((u.1 - starRingEnd ℂ u.1) / (2 * w.1)) =
            (u.1 - starRingEnd ℂ u.1) / (2 * w.1) := by
          rw [map_div₀, map_sub, Complex.conj_conj, map_mul, map_ofNat, hw_conj]
          field_simp [hw_ne]
          ring
        have him2 := congrArg Complex.im hconj_eq
        rw [Complex.conj_im] at him2
        linarith
      let a : K0_re := ⟨_, ha_mem⟩
      let b : K0_re := ⟨_, hb_mem⟩
      have hu_eq : u = a • (1 : K0) + b • w := by
        apply Subtype.ext
        change u.1 = (u.1 + starRingEnd ℂ u.1) / 2 * 1 +
          (u.1 - starRingEnd ℂ u.1) / (2 * w.1) * w.1
        field_simp [hw_ne]
        ring
      rw [hu_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ a (Submodule.subset_span ⟨true, rfl⟩))
        (Submodule.smul_mem _ b (Submodule.subset_span ⟨false, rfl⟩))
    let bK0 : Module.Basis Bool K0_re K0 := Module.Basis.mk hbasis_li hbasis_span
    have hfin2 : Module.finrank K0_re K0 = 2 := by
      rw [Module.finrank_eq_card_basis bK0, Fintype.card_bool]
    have hfinK0 : Module.finrank ℚ K0 = Module.finrank ℚ K0_re * 2 := by
      rw [← hfin2]
      exact (Module.finrank_mul_finrank ℚ K0_re K0).symm
    have hfinK : Module.finrank ℚ K = Module.finrank ℚ K0 * Module.finrank K0 K :=
      (Module.finrank_mul_finrank ℚ K0 K).symm
    rw [hfinK0] at hfinK
    have heven : Even (Module.finrank ℚ K) :=
      ⟨Module.finrank ℚ K0_re * Module.finrank K0 K, by rw [hfinK]; ring⟩
    exact (Nat.not_even_iff_odd.mpr hodd) heven

/-! ## Worked Examples 4.3, 4.4, and 4.5 -/

theorem example_4_3_whitehead_proved
    (H : BlochRegulatorInput)
    (M : HyperbolicManifoldData H)
    (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (hL : IsConjStable L) (hML : M.kM ≤ L)
    (hanti : H.B_gal L (conjAut hL) (H.B_map hML M.betaM) = -(H.B_map hML M.betaM)) :
    H.plusPart hL (H.B_map hML M.betaM) = 0 ∧ ModPiSqQ (M.cs : ℂ) 0 := by
  have hplus : H.plusPart hL (H.B_map hML M.betaM) = 0 := by
    simp only [BlochRegulatorInput.plusPart, hanti, add_neg_cancel, smul_zero]
  refine ⟨hplus, ?_⟩
  have hconj := H.rhoLift_conj hL (H.B_map hML M.betaM)
  rw [hanti, map_neg] at hconj
  rcases hconj with ⟨q1, hq1⟩
  have hre_rho : ModQ ((H.rhoLift L (H.B_map hML M.betaM)).re : ℂ) 0 := by
    refine ⟨-q1 / 2, ?_⟩
    have hre1 := congrArg Complex.re hq1
    simp only [Complex.sub_re, Complex.neg_re, Complex.conj_re, Complex.ratCast_re] at hre1
    push_cast
    have : ((H.rhoLift L (H.B_map hML M.betaM)).re : ℂ) = ((-q1 / 2 : ℝ) : ℂ) := by
      exact_mod_cast (by linarith : (H.rhoLift L (H.B_map hML M.betaM)).re = -(q1 : ℝ) / 2)
    rw [this]; push_cast; ring
  have hreg := modPiSqQ_trans (modPiSqQ_of_modQ_mul (H.rhoLift_map hML M.betaM)) M.ny_reg
  rcases hreg with ⟨q2, hq2⟩
  rcases hre_rho with ⟨q3, hq3⟩
  refine ⟨q2 - 2 * q3, ?_⟩
  have hre2 := congrArg Complex.re hq2
  have hq2re : ((q2 : ℂ) * (Real.pi : ℂ) ^ 2).re = (q2 : ℝ) * Real.pi ^ 2 := by
    rw [show (q2 : ℂ) * (Real.pi : ℂ) ^ 2 = (((q2 : ℝ) * Real.pi ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  have h2pi2re : (2 * (Real.pi : ℂ) ^ 2 * H.rhoLift L (H.B_map hML M.betaM)).re =
      2 * Real.pi ^ 2 * (H.rhoLift L (H.B_map hML M.betaM)).re := by
    rw [show (2 * (Real.pi : ℂ) ^ 2) = (((2 * Real.pi ^ 2 : ℝ) : ℂ)) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp only [Complex.sub_re, h2pi2re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_sub, hq2re] at hre2
  have hre3 : (H.rhoLift L (H.B_map hML M.betaM)).re = (q3 : ℝ) := by
    have := congrArg Complex.re hq3
    simp only [sub_zero, Complex.ofReal_re, Complex.ratCast_re] at this
    exact this
  have hcs_real : M.cs = ((q2 : ℝ) - 2 * (q3 : ℝ)) * Real.pi ^ 2 := by
    rw [hre3] at hre2
    linarith
  simp only [sub_zero]
  have : (M.cs : ℂ) = ((((q2 : ℝ) - 2 * (q3 : ℝ)) * Real.pi ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hcs_real
  rw [this]
  push_cast
  ring

theorem example_4_4_figure_eight_proved
    (d3 d6 : ℝ) (hdup : d3 = 2 * d6 - 2 * d3) :
    2 * d6 = 3 * d3 := by
  linarith

theorem example_4_5_weeks_cubic_and_s3_proved :
    Irreducible ((Polynomial.X : Polynomial ℚ) ^ 3 - Polynomial.X + 1) ∧
    (-4 * (-1 : ℤ) ^ 3 - 27 * (1 : ℤ) ^ 2 = -23) ∧
    (∀ (τ : Equiv.Perm (Fin 3)), Equiv.Perm.sign τ = -1 →
      ∀ x : ℚ, ((Equiv.Perm.sign τ : ℤ) : ℚ) * x = x → x = 0) := by
  refine ⟨?_, by norm_num, ?_⟩
  · -- Irreducibility of f = X^3 - X + 1 over ℚ
    set f : Polynomial ℚ := Polynomial.X ^ 3 - Polynomial.X + 1
    have hdeg : f.natDegree = 3 := by
      have h1 : (Polynomial.X ^ 3 - Polynomial.X : Polynomial ℚ).natDegree = 3 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow 3
        · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; norm_num
      rw [show f = (Polynomial.X ^ 3 - Polynomial.X) + 1 from rfl,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact h1
      · rw [Polynomial.natDegree_one, h1]; norm_num
    have hf_ne : f ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hdeg; norm_num at hdeg
    have hno_root : ∀ r : ℚ, Polynomial.eval r f ≠ 0 := by
      intro r hr
      simp only [f, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] at hr
      have hden_pos : (0 : ℤ) < (r.den : ℤ) := Nat.cast_pos.mpr r.pos
      have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      have hnum_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      rw [hnum_eq] at hr
      have hint_q : ((r.num : ℚ) ^ 3 - (r.num : ℚ) * (r.den : ℚ) ^ 2 + (r.den : ℚ) ^ 3) = 0 := by
        have hmul := congrArg (fun x => x * (r.den : ℚ) ^ 3) hr
        simp only [zero_mul] at hmul
        field_simp [hden_ne] at hmul
        linear_combination hmul
      have hint : (r.num : ℤ) ^ 3 - r.num * (r.den : ℤ) ^ 2 + (r.den : ℤ) ^ 3 = 0 := by
        exact_mod_cast hint_q
      have hcop : IsCoprime r.num (r.den : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr r.reduced
      have hdvd_den : (r.den : ℤ) ∣ r.num ^ 3 :=
        ⟨r.num * r.den - (r.den : ℤ) ^ 2, by linarith⟩
      have hdvd_den1 : (r.den : ℤ) ∣ 1 :=
        (hcop.symm.pow_right (n := 3)).dvd_of_dvd_mul_left (by simpa using hdvd_den)
      have hden1 : (r.den : ℤ) = 1 := by
        rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd_den1) with h1 | hm1
        · exact h1
        · linarith
      have hnum_eq0 : r.num ^ 3 - r.num + 1 = 0 := by
        rw [hden1] at hint; linarith
      have hdvd_num : r.num ∣ 1 := ⟨1 - r.num ^ 2, by linarith⟩
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd_num) with h1 | hm1
      · rw [h1] at hnum_eq0; norm_num at hnum_eq0
      · rw [hm1] at hnum_eq0; norm_num at hnum_eq0
    refine ⟨fun hu => ?_, fun p q hpq => ?_⟩
    · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hdeg] at h0
      omega
    · have hp_ne : p ≠ 0 := fun h0 => hf_ne (by rw [hpq, h0, zero_mul])
      have hq_ne : q ≠ 0 := fun h0 => hf_ne (by rw [hpq, h0, mul_zero])
      have hsum := Polynomial.natDegree_mul hp_ne hq_ne
      rw [← hpq, hdeg] at hsum
      by_cases hp0 : p.natDegree = 0
      · left
        exact Polynomial.isUnit_iff_degree_eq_zero.mpr
          (by rw [Polynomial.degree_eq_natDegree hp_ne, hp0]; rfl)
      · by_cases hq0 : q.natDegree = 0
        · right
          exact Polynomial.isUnit_iff_degree_eq_zero.mpr
            (by rw [Polynomial.degree_eq_natDegree hq_ne, hq0]; rfl)
        · exfalso
          have hlin : p.natDegree = 1 ∨ q.natDegree = 1 := by omega
          rcases hlin with hp1 | hq1
          · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
              (by rw [Polynomial.degree_eq_natDegree hp_ne, hp1]; rfl)
            have hfr : Polynomial.eval r f = 0 := by
              rw [hpq, Polynomial.eval_mul, hr, zero_mul]
            exact hno_root r hfr
          · obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one
              (by rw [Polynomial.degree_eq_natDegree hq_ne, hq1]; rfl)
            have hfr : Polynomial.eval r f = 0 := by
              rw [hpq, Polynomial.eval_mul, hr, mul_zero]
            exact hno_root r hfr
  · -- S_3 sign representation fixed by a transposition is 0
    intro τ hsign x hx
    rw [hsign] at hx
    norm_num at hx
    linarith

theorem example_4_5_triad_independence_proved
    (E : MotivicExtSystem)
    (hD : DirichletMotivicInput E)
    (hPrim : PrimCriterionHyp E)
    (hGal : GaloisNonvanishingHyp E hD)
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
      (![((M_Wh.vol : ℂ)), ((M_41.vol : ℂ)), ((W.vol : ℂ)), ((W.cs : ℂ))]) := by
  let v0 := H.minusPart hL (H.B_map hWh M_Wh.betaM)
  let v1 := H.minusPart hL (H.B_map h41 M_41.betaM)
  let v2 := H.minusPart hL (H.B_map hW W.betaM)
  let v3 := H.plusPart hL (H.B_map hW W.betaM)
  have hv0_ne : v0 ≠ 0 := minusPart_ne_zero_of_manifold H M_Wh L hL hWh
  have hv1_ne : v1 ≠ 0 := minusPart_ne_zero_of_manifold H M_41 L hL h41
  have hv2_ne : v2 ≠ 0 := minusPart_ne_zero_of_manifold H W L hL hW
  let v4 : Fin 4 → H.B L := ![v0, v1, v2, v3]
  have hv4_li : LinearIndependent ℚ v4 := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    have hf' : f 0 • v0 + f 1 • v1 + f 2 • v2 + f 3 • v3 = 0 := by
      simpa [Fin.sum_univ_four, v4] using hf
    have h1 := congrArg (H.B_gal L g1) hf'
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_zero,
      hg1_Wh, hg1_41, hg1_Wm, hg1_Wp, smul_neg] at h1
    have hf0 : f 0 = 0 := by
      have hsub := congrArg₂ (· - ·) hf' h1
      simp only [sub_zero] at hsub
      have h2 : (f 0 • v0 + f 1 • v1 + f 2 • v2 + f 3 • v3) -
          (-(f 0 • v0) + f 1 • v1 + f 2 • v2 + f 3 • v3) = (2 * f 0) • v0 := by
        rw [two_mul, add_smul]; abel
      rw [h2] at hsub
      rcases smul_eq_zero.mp hsub with h20 | hv00
      · linarith
      · exact absurd hv00 hv0_ne
    have h2 := congrArg (H.B_gal L g2) hf'
    rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_zero,
      hg2_Wh, hg2_41, hg2_Wm, hg2_Wp, smul_neg] at h2
    have hf1 : f 1 = 0 := by
      have hsub := congrArg₂ (· - ·) hf' h2
      simp only [sub_zero] at hsub
      have h3 : (f 0 • v0 + f 1 • v1 + f 2 • v2 + f 3 • v3) -
          (f 0 • v0 + -(f 1 • v1) + f 2 • v2 + f 3 • v3) = (2 * f 1) • v1 := by
        rw [two_mul, add_smul]; abel
      rw [h3] at hsub
      rcases smul_eq_zero.mp hsub with h21 | hv10
      · linarith
      · exact absurd hv10 hv1_ne
    rw [hf0, hf1, zero_smul, zero_smul, zero_add, zero_add] at hf'
    have hcv2 : H.B_gal L (conjAut hL) v2 = -v2 := B_gal_conj_minusPart H hL _
    have hcv3 : H.B_gal L (conjAut hL) v3 = v3 := B_gal_conj_plusPart H hL _
    have h3 := congrArg (H.B_gal L (conjAut hL)) hf'
    rw [map_add, map_smul, map_smul, map_zero, hcv2, hcv3, smul_neg] at h3
    have hf3 : f 3 = 0 := by
      have hadd := congrArg₂ (· + ·) hf' h3
      simp only [add_zero] at hadd
      have h4 : (f 2 • v2 + f 3 • v3) + (-(f 2 • v2) + f 3 • v3) = (2 * f 3) • v3 := by
        rw [two_mul, add_smul]; abel
      rw [h4] at hadd
      rcases smul_eq_zero.mp hadd with h23 | hv30
      · linarith
      · exact absurd hv30 hWp
    have hf2 : f 2 = 0 := by
      rw [hf3, zero_smul, add_zero] at hf'
      rcases smul_eq_zero.mp hf' with h22 | hv20
      · exact h22
      · exact absurd hv20 hv2_ne
    intro i
    fin_cases i <;> assumption
  have hPsi_li : LinearIndependent ℚ (fun i : Fin 4 => hRog.Psi L (v4 i)) :=
    hv4_li.map' (hRog.Psi L).toLinearMap (LinearMap.ker_eq_bot.mpr (hRog.Psi L).injective)
  have hQbar_li : LinearIndependent Qbar (fun i : Fin 4 => (1 : Qbar) ⊗ₜ[ℚ] hRog.Psi L (v4 i)) :=
    linearIndependent_one_tmul hPsi_li
  have hI_mem : Complex.I ∈ Qbar :=
    ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by simp⟩
  have hnegI_ne : (⟨-Complex.I, Qbar.neg_mem hI_mem⟩ : Qbar) ≠ 0 := by
    intro h0; exact (neg_ne_zero.mpr Complex.I_ne_zero) (congrArg Subtype.val h0)
  have hsepWh := (lemma_4_2_conjugation_separation_proved E H hRog L hL).2 M_Wh hWh
  have hsep41 := (lemma_4_2_conjugation_separation_proved E H hRog L hL).2 M_41 h41
  have hsepW := (lemma_4_2_conjugation_separation_proved E H hRog L hL).2 W hW
  refine algIndep_FwtNe2_of_wt2 E hD hPrim hGal L
    (fun i : Fin 4 => (1 : Qbar) ⊗ₜ[ℚ] hRog.Psi L (v4 i)) hQbar_li
    ![((M_Wh.vol : ℂ)), ((M_41.vol : ℂ)), ((W.vol : ℂ)), ((W.cs : ℂ))]
    ![Complex.I * (M_Wh.vol : ℂ), Complex.I * (M_41.vol : ℂ), Complex.I * (W.vol : ℂ), -(W.cs : ℂ)]
    (fun i => by
      fin_cases i
      · change ModTkQbar 2 (Complex.I * (M_Wh.vol : ℂ)) (((1 : Qbar) : ℂ) * E.zPer L 2 (hRog.Psi L v0))
        simpa only [IntermediateField.coe_one, one_mul] using
          modTkQbar_of_modPiSqQ (modPiSqQ_symm hsepWh.1)
      · change ModTkQbar 2 (Complex.I * (M_41.vol : ℂ)) (((1 : Qbar) : ℂ) * E.zPer L 2 (hRog.Psi L v1))
        simpa only [IntermediateField.coe_one, one_mul] using
          modTkQbar_of_modPiSqQ (modPiSqQ_symm hsep41.1)
      · change ModTkQbar 2 (Complex.I * (W.vol : ℂ)) (((1 : Qbar) : ℂ) * E.zPer L 2 (hRog.Psi L v2))
        simpa only [IntermediateField.coe_one, one_mul] using
          modTkQbar_of_modPiSqQ (modPiSqQ_symm hsepW.1)
      · change ModTkQbar 2 (-(W.cs : ℂ)) (((1 : Qbar) : ℂ) * E.zPer L 2 (hRog.Psi L v3))
        simpa only [IntermediateField.coe_one, one_mul] using
          modTkQbar_of_modPiSqQ (modPiSqQ_symm hsepW.2))
    ![⟨-Complex.I, Qbar.neg_mem hI_mem⟩, ⟨-Complex.I, Qbar.neg_mem hI_mem⟩,
      ⟨-Complex.I, Qbar.neg_mem hI_mem⟩, (-1 : Qbar)]
    (fun i => by fin_cases i <;> [exact hnegI_ne; exact hnegI_ne; exact hnegI_ne; exact neg_ne_zero.mpr one_ne_zero])
    (fun _ => 0)
    (fun i => by
      fin_cases i
      · change (M_Wh.vol : ℂ) = (-Complex.I) * (Complex.I * (M_Wh.vol : ℂ)) + 0 * T_const ^ 2
        ring_nf; rw [Complex.I_sq]; ring
      · change (M_41.vol : ℂ) = (-Complex.I) * (Complex.I * (M_41.vol : ℂ)) + 0 * T_const ^ 2
        ring_nf; rw [Complex.I_sq]; ring
      · change (W.vol : ℂ) = (-Complex.I) * (Complex.I * (W.vol : ℂ)) + 0 * T_const ^ 2
        ring_nf; rw [Complex.I_sq]; ring
      · change (W.cs : ℂ) = (-1 : ℂ) * (-(W.cs : ℂ)) + 0 * T_const ^ 2
        ring)

end CatalanTranscendence.Proofs
