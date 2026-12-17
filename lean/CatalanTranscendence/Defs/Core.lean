/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Core Definitions and Explicit External / Bridge Inputs for Catalan's Constant and Its Cousins

Defines all paper-level mathematical objects for *Catalan's Constant and Its Cousins Are
Transcendental*:
- Base complex constants and subfields: `T_const = 2πi`, `zetaN N = exp(2πi/N)`,
  `Qbar ⊂ ℂ`, `QbarPi = Qbar(π)`, cyclotomic number subfields `cycField N = ℚ(ζ_N)`, and
  `FwtNe2 = ℱ_{wt≠2}`.
- Dirichlet characters, Gauss sums `gaussSumC`, polylogarithms `polylog`, Dirichlet
  `L`-series `dirichletLPartial` / `DirichletCharacter.LFunction`, Catalan's character `chiNeg4`,
  and Catalan's constant `catalanG`.
- Explicit hypothesis interfaces (zero custom declarations; every field-indexed input is scoped
  strictly to number fields `[FiniteDimensional ℚ F]`):
  - `MotivicExtSystem` + `CompanionGoe26aInput`: **UNREFEREED** companion preprint
    `[Goe26a, Thm. 1.1(2) & Cor. 1.3]` (inheriting unrefereed inputs M1, P1, R1).
  - `DirichletMotivicInput`: **REFEREED** `[DG05, journal §1.6 (1.6.9)–(1.6.12), §1.7 (Kummer),
    journal Prop. 1.9(i), arXiv §§5.16–5.17, Prop. 6.6, §§6.7–6.11]` and `[Bor77]`.
  - `BlochRegulatorInput` & `HyperbolicManifoldData`: **REFEREED** `[NY99, Thms. 1.1–1.3,
    Cor. 6.2, §7, Thm. 9.1]`, `[Sus90, Thm. 5.2]`, and `[Bor77/80]`.
  - `MotivicRogersBridge`: **PAPER-SPECIFIC INTERNAL BRIDGE** for Lemma 4.1's motivic
    path-homology / Tannakian realization (`Ψ_F : B(F)_ℚ ≃ₗ[ℚ] V_2(F)` and
    `per(Ψ_F(x)) ≡ 2π² ρ(x) mod π² ℚ`). Separated explicitly from refereed external theorems;
    the actual algebraic Steps 2, 4, and descent/isomorphism of Lemma 4.1 are proved
    independently in `Proofs/BlochHyperbolic.lean`.
  - `CMZVLevelData` & `DeligneLevel` / `DeligneBasisIdx`: **REFEREED** `[DM82, Prop. 2.21(a)]`,
    `[DG05, arXiv Prop. 2.10]`, `[Del10, Thm. 6.1 & §7]`, `[Gla16, (1.7), Lem. 2.1, Thm. 4.3,
    Cor. 1.1–1.2]` together with **UNREFEREED** `[Goe26a, Thm. 1.1]`. Scope note:
    `CMZVLevelData` formalizes the algebraic Tannakian pullback and period-image isomorphism
    `E ⊗_ℚ H_N ≃ E · per(H_N) ⊂ ℂ`; identifying motivic generators' period images with the
    concrete analytic nested sums is part of the motivic CMZV input. The Table 2 counts, series
    and weight-one identities are unconditional. The weight-three exclusion uses the inputs of
    Theorem 1.1.
-/

@[expose] public section
noncomputable section

namespace CatalanTranscendence

open scoped TensorProduct
open Complex Finset

/-! ## §1.2 & §2 Base Constants, Subfields, and Period Congruences -/

/-- Standard Tate period constant `T := 2πi ∈ ℂ`. -/
def T_const : ℂ := 2 * (Real.pi : ℂ) * Complex.I

/-- Standard primitive `N`-th root of unity `ζ_N := exp(2πi / N) ∈ ℂ`. -/
def zetaN (N : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))

/-- The subfield `ℚ̄ ⊂ ℂ` of all complex algebraic numbers over `ℚ`. -/
def Qbar : IntermediateField ℚ ℂ :=
  Algebra.IsAlgebraic.toIntermediateField (integralClosure ℚ ℂ)

/-- The field `ℚ̄(π) ⊂ ℂ` generated over `ℚ̄` by `π`. -/
def QbarPi : IntermediateField Qbar ℂ :=
  IntermediateField.adjoin Qbar {(Real.pi : ℂ)}

/-- The cyclotomic number subfield `F_N := ℚ(ζ_N) ⊂ ℂ`. -/
def cycField (N : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {zetaN N}

/-- `ζ_N^N = 1` for every `N ≠ 0`. -/
theorem zetaN_pow_eq_one (N : ℕ) [NeZero N] : (zetaN N) ^ N = 1 := by
  rw [zetaN, ← Complex.exp_nat_mul]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [mul_div_cancel₀ _ hN]
  exact Complex.exp_two_pi_mul_I

/-- `ζ_N` is integral over `ℚ` for every `N ≠ 0`. -/
theorem isIntegral_zetaN (N : ℕ) [NeZero N] : IsIntegral ℚ (zetaN N) := by
  refine ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 (NeZero.ne N), ?_⟩
  simp [zetaN_pow_eq_one N]

/-- Every cyclotomic subfield `ℚ(ζ_N)` (`N ≠ 0`) is a finite-dimensional number field. -/
instance cycField_finiteDimensional (N : ℕ) [NeZero N] : FiniteDimensional ℚ (cycField N) :=
  IntermediateField.adjoin.finiteDimensional (isIntegral_zetaN N)

/-- Congruence modulo `T^k ℚ` in `ℂ`. -/
def ModTkQ (k : ℕ) (z w : ℂ) : Prop :=
  ∃ q : ℚ, z - w = (q : ℂ) * T_const ^ k

/-- Congruence modulo `T^k ℚ̄` in `ℂ`. -/
def ModTkQbar (k : ℕ) (z w : ℂ) : Prop :=
  ∃ c : Qbar, z - w = (c : ℂ) * T_const ^ k

/-- Congruence modulo `π² ℚ` in `ℂ`. -/
def ModPiSqQ (z w : ℂ) : Prop :=
  ∃ q : ℚ, z - w = (q : ℂ) * ((Real.pi : ℂ) ^ 2)

/-- Congruence modulo `ℚ` in `ℂ` (for the rationalized Bloch regulator `ρ : B(F)_ℚ → ℂ/ℚ`). -/
def ModQ (z w : ℂ) : Prop :=
  ∃ q : ℚ, z - w = (q : ℂ)

/-- A subfield `L ⊂ ℂ` is closed under complex conjugation. -/
def IsConjStable (L : IntermediateField ℚ ℂ) : Prop :=
  ∀ z : ℂ, z ∈ L → starRingEnd ℂ z ∈ L

/-- Complex conjugation restricted to a conjugation-stable subfield `L ⊂ ℂ`, as a `ℚ`-automorphism. -/
def conjAut {L : IntermediateField ℚ ℂ} (hL : IsConjStable L) : L ≃ₐ[ℚ] L where
  toFun x := ⟨starRingEnd ℂ x.1, hL x.1 x.2⟩
  invFun x := ⟨starRingEnd ℂ x.1, hL x.1 x.2⟩
  left_inv x := Subtype.ext (Complex.conj_conj x.1)
  right_inv x := Subtype.ext (Complex.conj_conj x.1)
  map_mul' x y := Subtype.ext (map_mul (starRingEnd ℂ) x.1 y.1)
  map_add' x y := Subtype.ext (map_add (starRingEnd ℂ) x.1 y.1)
  commutes' q := Subtype.ext (by
    show starRingEnd ℂ ((q : ℂ)) = (q : ℂ)
    exact Complex.conj_ofReal (q : ℝ))

/-! ## §3 Dirichlet Characters, Gauss Sums, Polylogarithms, and Catalan's Constant -/

/-- The conjugate Dirichlet character `χ̄ := χ⁻¹` (agreeing with complex conjugation pointwise). -/
def conjChar {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : DirichletCharacter ℂ N := χ⁻¹

/-- Every value `χ b` of a Dirichlet character on a unit `b ∈ (ℤ/Nℤ)ˣ` is algebraic over `ℚ`. -/
theorem dirChar_mem_Qbar {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (b : (ZMod N)ˣ) :
    χ b ∈ Qbar := by
  have hpow : (χ b) ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  refine ⟨Polynomial.X ^ Fintype.card (ZMod N)ˣ - 1,
    Polynomial.monic_X_pow_sub_C 1 Fintype.card_ne_zero, ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, hpow, sub_self]

/-- The value `χ b` viewed as an element of `Qbar`. -/
def dirCharToQbar {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (b : (ZMod N)ˣ) : Qbar :=
  ⟨χ b, dirChar_mem_Qbar χ b⟩

/-- Gauss sum `τ(χ) := ∑_{a ∈ (ℤ/Nℤ)ˣ} χ(a) ζ_N^a`. -/
def gaussSumC {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ a : (ZMod N)ˣ, χ a * (zetaN N) ^ (a.val.val)

/-- Partial sum `∑_{m=1}^R z^m / m^k` of the classical polylogarithm `Li_k(z)`. -/
def polylogPartial (k : ℕ) (z : ℂ) (R : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 R, z ^ m / (m : ℂ) ^ k

/-- Classical polylogarithm `Li_k(z) := lim_{R → ∞} ∑_{m=1}^R z^m / m^k` (ordered limit of
partial sums, supporting both absolute convergence for `k ≥ 2` and conditional convergence
for `k = 1`, `|z| = 1`, `z ≠ 1`). -/
def polylog (k : ℕ) (z : ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (polylogPartial k z)

/-- Partial sum `∑_{m=1}^R χ(m) / m^k` of the Dirichlet `L`-series `L(k, χ)`. -/
def dirichletLPartial {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (k : ℕ) (R : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 R, χ (m : ZMod N) / (m : ℂ) ^ k

/-- Non-critical primitive Dirichlet character condition `(k, χ) ≠ (1, 1)` and `χ(-1) = (-1)^{k-1}`. -/
def NonCriticalPair (k : ℕ) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : Prop :=
  1 ≤ k ∧ χ.IsPrimitive ∧ ¬(k = 1 ∧ N = 1) ∧ χ (-1) = (-1 : ℂ) ^ (k - 1)

/-- The index type of all non-critical primitive pairs `(k, N, χ)` in Theorem 1.1. -/
structure NonCriticalIndex where
  k : ℕ
  N : ℕ
  hN : NeZero N
  χ : DirichletCharacter ℂ N
  hnc : @NonCriticalPair k N hN χ

attribute [instance] NonCriticalIndex.hN

/-- The Dirichlet `L`-value `L(k, χ)` for a `NonCriticalIndex`. -/
def NonCriticalIndex.val (idx : NonCriticalIndex) : ℂ :=
  idx.χ.LFunction (idx.k : ℂ)

/-- The explicit odd primitive Dirichlet character `χ_{-4}` modulo `4`. -/
def chiNeg4 : DirichletCharacter ℂ 4 :=
  MulChar.ofUnitHom
    { toFun := fun u => if u.val = (1 : ZMod 4) then (1 : ℂˣ) else (-1 : ℂˣ)
      map_one' := by simp
      map_mul' := fun a b => by
        have h31 : (3 : ZMod 4) ≠ 1 := by decide
        have h33 : (3 : ZMod 4) * 3 = 1 := by decide
        have hval : ∀ u : (ZMod 4)ˣ, u.val = 1 ∨ u.val = 3 := fun u => by
          fin_cases u
          · left; rfl
          · right; rfl
        rcases hval a with ha | ha <;> rcases hval b with hb | hb <;>
          simp [Units.val_mul, ha, hb, h31, h33] }

/-- Catalan's constant `G := ∑_{n=0}^∞ (-1)^n / (2n + 1)^2`. -/
def catalanG : ℂ :=
  ∑' n : ℕ, ((-1 : ℂ) ^ n) / ((2 * n + 1 : ℂ) ^ 2)

/-- The full index type of `𝒮_Dir` in Theorem 1.1: `π`, prime logarithms `log p`, and all
non-critical primitive Dirichlet `L`-values `L(k, χ)`. -/
inductive SDirIndex where
  | pi : SDirIndex
  | logPrime (p : {n : ℕ // Nat.Prime n}) : SDirIndex
  | lValue (idx : NonCriticalIndex) : SDirIndex

/-- The complex value map for `𝒮_Dir`. -/
def SDirIndex.val : SDirIndex → ℂ
  | .pi => (Real.pi : ℂ)
  | .logPrime p => Complex.log (p.1 : ℂ)
  | .lValue idx => idx.val

/-- The field `ℱ_{wt≠2} ⊂ ℂ` of Theorem 1.2 generated over `ℚ̄(π)` by all logarithms of nonzero
algebraic numbers and all non-critical primitive Dirichlet `L`-values of weight `k ≥ 3`. -/
def FwtNe2 : IntermediateField QbarPi ℂ :=
  IntermediateField.adjoin QbarPi
    ((Set.range (fun a : {z : Qbar // (z : ℂ) ≠ 0} => Complex.log (a.1 : ℂ))) ∪
     {z : ℂ | ∃ idx : NonCriticalIndex, 3 ≤ idx.k ∧ z = idx.val})

/-! ## §2 Motivic Extension System & UNREFEREED Companion Input `[Goe26a]` -/

/-- Abstract data of the rational weight-graded `Ext¹` spaces `V_k(F) = Ext¹_{MTM_ℚ(F)}(ℚ(0), ℚ(k))`
for number fields `F ⊂ ℂ` (`[FiniteDimensional ℚ F]`), with fixed rational Betti period lifts
`zPer F k : V_k(F) → ℂ`, injective base-change maps (`K`-theory Galois transfer), and Galois actions. -/
structure MotivicExtSystem where
  V : (F : IntermediateField ℚ ℂ) → [FiniteDimensional ℚ F] → ℕ → Type
  addCommGroup : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (k : ℕ),
    AddCommGroup (V F k)
  moduleQ : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (k : ℕ),
    @Module ℚ (V F k) _ (addCommGroup F k).toAddCommMonoid
  /-- Fixed rational Betti lift `z(e) ∈ ℂ` of the extension period `per(e) ∈ ℂ / T^k ℚ`. -/
  zPer : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (k : ℕ),
    @LinearMap ℚ ℚ _ _ (RingHom.id ℚ) (V F k) ℂ
      (addCommGroup F k).toAddCommMonoid _ (moduleQ F k) _
  /-- Base-change map `V_k(F₁) → V_k(F₂)` for number fields `F₁ ≤ F₂`. -/
  baseChange : ∀ {F₁ F₂ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂],
    F₁ ≤ F₂ → ∀ k,
    @LinearMap ℚ ℚ _ _ (RingHom.id ℚ) (V F₁ k) (V F₂ k)
      (addCommGroup F₁ k).toAddCommMonoid (addCommGroup F₂ k).toAddCommMonoid
      (moduleQ F₁ k) (moduleQ F₂ k)
  baseChange_injective : ∀ {F₁ F₂ : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂] (h : F₁ ≤ F₂) (k : ℕ),
    Function.Injective (baseChange h k)
  baseChange_period : ∀ {F₁ F₂ : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂] (h : F₁ ≤ F₂) (k : ℕ) (x : V F₁ k),
    ModTkQ k (zPer F₂ k (baseChange h k x)) (zPer F₁ k x)
  baseChange_id : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (k : ℕ) (x : V F k),
    baseChange (le_refl F) k x = x
  baseChange_comp : ∀ {F₁ F₂ F₃ : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂] [FiniteDimensional ℚ F₃]
    (h₁ : F₁ ≤ F₂) (h₂ : F₂ ≤ F₃) (k : ℕ) (x : V F₁ k),
    baseChange (le_trans h₁ h₂) k x = baseChange h₂ k (baseChange h₁ k x)
  /-- Galois action `Aut(F/ℚ) → Aut_ℚ(V_k(F))`. -/
  galAct : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (k : ℕ), (F ≃ₐ[ℚ] F) →*
    @LinearEquiv ℚ ℚ _ _ (RingHom.id ℚ) (RingHom.id ℚ) _ _ (V F k) (V F k)
      (addCommGroup F k).toAddCommMonoid (addCommGroup F k).toAddCommMonoid
      (moduleQ F k) (moduleQ F k)
  /-- Compatibility of base change with restricting an automorphism `σ₂ ∈ Aut(F₂/ℚ)` that
  stabilizes `F₁ ≤ F₂`. -/
  galAct_baseChange : ∀ {F₁ F₂ : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂] (h : F₁ ≤ F₂) (k : ℕ)
    (σ₂ : F₂ ≃ₐ[ℚ] F₂) (σ₁ : F₁ ≃ₐ[ℚ] F₁),
    (∀ x : F₁, (σ₂ ⟨x.1, h x.2⟩).1 = (σ₁ x).1) →
    ∀ v : V F₁ k, galAct F₂ k σ₂ (baseChange h k v) = baseChange h k (galAct F₁ k σ₁ v)

attribute [instance] MotivicExtSystem.addCommGroup MotivicExtSystem.moduleQ

/-- The `ℚ̄`-linear extension `zPerQbar : ℚ̄ ⊗_ℚ V_k(F) →ₗ[ℚ̄] ℂ` of `zPer F k`. -/
def MotivicExtSystem.zPerQbar (E : MotivicExtSystem) (F : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ F] (k : ℕ) : (Qbar ⊗[ℚ] E.V F k) →ₗ[Qbar] ℂ :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c =>
        { toFun := fun v => (c : ℂ) * E.zPer F k v
          map_add' := fun x y => by rw [map_add, mul_add]
          map_smul' := fun q x => by
            simp only [map_smul, RingHom.id_apply, Algebra.smul_def]
            ring }
      map_add' := fun c₁ c₂ => by
        ext v; simp [add_mul]
      map_smul' := fun q c => by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          Algebra.smul_def, RingHom.id_apply]
        change ((q : ℂ) * (c : ℂ)) * E.zPer F k v = (q : ℂ) * ((c : ℂ) * E.zPer F k v)
        ring }

/-- Base-change on `ℚ̄ ⊗_ℚ V_k(F₁) →ₗ[ℚ̄] ℚ̄ ⊗_ℚ V_k(F₂)`. -/
def MotivicExtSystem.baseChangeQbar (E : MotivicExtSystem)
    {F₁ F₂ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂]
    (h : F₁ ≤ F₂) (k : ℕ) :
    (Qbar ⊗[ℚ] E.V F₁ k) →ₗ[Qbar] (Qbar ⊗[ℚ] E.V F₂ k) :=
  (E.baseChange h k).baseChange Qbar

/-- Galois action on `ℚ̄ ⊗_ℚ V_k(F)` acting on the second factor (`V_k(F)`). -/
def MotivicExtSystem.galActQbar (E : MotivicExtSystem) (F : IntermediateField ℚ ℂ)
    [FiniteDimensional ℚ F] (k : ℕ) (σ : F ≃ₐ[ℚ] F) :
    (Qbar ⊗[ℚ] E.V F k) →ₗ[Qbar] (Qbar ⊗[ℚ] E.V F k) :=
  (E.galAct F k σ).toLinearMap.baseChange Qbar

/-- **UNREFEREED EXTERNAL INPUT (`[Goe26a, Thm. 1.1(2) & Cor. 1.3]`):**
Companion preprint D. Goel, *Grothendieck's (1966) Period Conjecture Holds for Mixed Tate Motives
over Every Number Field*, December 2026 (`hexagon:2612.01575`, Zenodo `25141986`), inheriting
unrefereed preprints M1 (`[KRS26a, KRS26b, CMRR, Gon19]`), P1 (`[OAI-Mon]`), and R1 (`[OAI-OZ]`).
Transcendence of `π` over `ℚ̄` is also classical (Lindemann 1882, `[Lan66]`, REFEREED).
Note: Corollary 1.3 asserts algebraic independence over `ℚ̄(π)` strictly for **rational**
`ℚ`-linearly independent classes `{e_{k,j}} ⊂ V_k(F)`; the extension to `ℚ̄`-linearly independent
classes, full-row-rank `ℚ̄`-transforms, affine shifts/rescalings, and adjoining `π` is proved in
Lemma 2.1 (`Proofs/PrimitiveAlgebra.lean`). -/
structure CompanionGoe26aInput (E : MotivicExtSystem) : Prop where
  /-- `π` is transcendental over `ℚ̄` (`[Goe26a, Thm. 1.1(2)]`; classical Lindemann `[Lan66]`). -/
  pi_transcendental : Transcendental Qbar (Real.pi : ℂ)
  /-- `[Goe26a, Cor. 1.3]` (UNREFEREED): for any number field `F ⊂ ℂ` and finite `ℚ`-linearly
  independent subsets `{e_{k,j}} ⊂ V_k(F)` across finitely many positive weights `k ≥ 1`,
  their extension periods `{z(e_{k,j})}` are jointly algebraically independent over `ℚ̄(π)`. -/
  ext1_periods_algIndep :
    ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
      (S : Finset ℕ) (_ : ∀ k ∈ S, 1 ≤ k)
      (m : S → ℕ)
      (e : (k : S) → Fin (m k) → E.V F k.1),
      (∀ k : S, LinearIndependent ℚ (e k)) →
      AlgebraicIndependent QbarPi (fun p : (k : S) × Fin (m k) => E.zPer F p.1.1 (e p.1 p.2))

/-! ## §3 REFEREED Motivic Polylogarithm & Kummer Input (`[DG05]`, `[Bor77]`) -/

/-- **REFEREED EXTERNAL INPUT (`[DG05, journal §1.6 (1.6.9)–(1.6.12), §1.7 (Kummer), journal
Prop. 1.9(i), arXiv §§5.16–5.17, Prop. 6.6, §§6.7–6.11]`, `[Bor77]`):**
Classical Kummer (`k = 1`, `[DG05, journal §1.7]`) and Beilinson--Deligne--Goncharov depth-1
cyclotomic polylogarithm (`k ≥ 2`, `[DG05, arXiv §§5.16–5.17, §§6.6–6.11]`, `[Bor77]`) extension
classes in `V_k(F)` for number fields `F`, with their Galois equivariance and periods modulo
`T^k ℚ`. -/
structure DirichletMotivicInput (E : MotivicExtSystem) where
  /-- Cyclotomic Galois automorphism `σ_b ∈ Aut(ℚ(ζ_N)/ℚ)` sending `ζ_N ↦ ζ_N^b`. -/
  sigmaCyc : ∀ (N : ℕ) [NeZero N], (ZMod N)ˣ →* (cycField N ≃ₐ[ℚ] cycField N)
  sigmaCyc_zeta : ∀ (N : ℕ) [NeZero N] (b : (ZMod N)ˣ),
    (sigmaCyc N b ⟨zetaN N, IntermediateField.mem_adjoin_simple_self ℚ (zetaN N)⟩).1 =
      (zetaN N) ^ b.val.val
  /-- Depth-1 class `ℓ_k(1) ∈ V_k(ℚ)` for odd `k ≥ 3` (`[DG05, arXiv §§6.6–6.10, journal Prop. 1.9(i)]`). -/
  ell1Odd : ∀ (k : ℕ), 3 ≤ k → Odd k → E.V (⊥ : IntermediateField ℚ ℂ) k
  ell1Odd_period : ∀ (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k),
    ModTkQ k (E.zPer ⊥ k (ell1Odd k hk hodd)) (riemannZeta (k : ℂ))
  /-- Weight-1 Kummer map `Fˣ → V_1(F)` for number fields `F` (`V_1(F) ≅ Fˣ ⊗_ℤ ℚ`,
  `[DG05, journal §1.7]`). -/
  kummer : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F], Fˣ →* Multiplicative (E.V F 1)
  kummer_period : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (u : Fˣ),
    ModTkQ 1 (E.zPer F 1 (Multiplicative.toAdd (kummer F u))) (Complex.log (u.1 : ℂ))
  kummer_galAct : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    (σ : F ≃ₐ[ℚ] F) (u : Fˣ),
    E.galAct F 1 σ (Multiplicative.toAdd (kummer F u)) =
      Multiplicative.toAdd (kummer F (Units.map σ.toMonoidHom u))
  kummer_baseChange : ∀ {F₁ F₂ : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂] (h : F₁ ≤ F₂) (u : F₁ˣ),
    E.baseChange h 1 (Multiplicative.toAdd (kummer F₁ u)) =
      Multiplicative.toAdd (kummer F₂ (Units.map (IntermediateField.inclusion h).toMonoidHom u))
  /-- Kernel of `kummer` is torsion (`V_1(F) ≅ Fˣ ⊗_ℤ ℚ`). -/
  kummer_ker_torsion : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (u : Fˣ),
    Multiplicative.toAdd (kummer F u) = 0 → ∃ n : ℕ, 0 < n ∧ u ^ n = 1
  /-- Real logarithm functional `log |·| : V_1(F) →ₗ[ℚ] ℝ` sending `[u] ↦ log |u|`. -/
  realLog : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F], E.V F 1 →ₗ[ℚ] ℝ
  realLog_kummer : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (u : Fˣ),
    realLog F (Multiplicative.toAdd (kummer F u)) = Real.log ‖(u.1 : ℂ)‖
  /-- Depth-1 cyclotomic polylogarithm classes `ℓ_k(ζ_N^a) ∈ V_k(ℚ(ζ_N))` for `N ≥ 3, k ≥ 2`
  (`[DG05, arXiv §§5.16–5.17, Prop. 6.6, §§6.7–6.11]`, `[Bor77]`). -/
  ellCyc : ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ (k : ℕ), 2 ≤ k → (ZMod N)ˣ → E.V (cycField N) k
  ellCyc_galAct : ∀ (N : ℕ) [NeZero N] (hN : 3 ≤ N) (k : ℕ) (hk : 2 ≤ k) (a b : (ZMod N)ˣ),
    E.galAct (cycField N) k (sigmaCyc N b) (ellCyc N hN k hk a) = ellCyc N hN k hk (a * b)
  ellCyc_period : ∀ (N : ℕ) [NeZero N] (hN : 3 ≤ N) (k : ℕ) (hk : 2 ≤ k) (a : (ZMod N)ˣ),
    ModTkQ k (E.zPer (cycField N) k (ellCyc N hN k hk a)) (polylog k ((zetaN N) ^ a.val.val))

/-! ## §4 REFEREED Bloch Regulator Input (`[NY99]`, `[Sus90]`, `[Bor77/80]`) &
    PAPER-SPECIFIC INTERNAL BRIDGE for Lemma 4.1 (`MotivicRogersBridge`) -/

/-- **REFEREED EXTERNAL INPUT (`[NY99, Thms. 1.1–1.3, Cor. 6.2, §7, Thm. 9.1]`,
`[Sus90, Thm. 5.2]`, `[Bor77/80]`):**
Rationalized Bloch groups `B(F)_ℚ` of number fields `F`, functorial base change, Galois action
and Galois descent (`B(K)_ℚ = B(L)_ℚ^{Gal(L/K)}`), and the Neumann--Yang rationalized Bloch
regulator `ρ : B(F)_ℚ → ℂ/ℚ` with conjugation equivariance `ρ(c(y)) = \overline{ρ(y)}` and
Bloch--Wigner dilogarithm `D_2(x) = Im(2π² ρ(x))`.
Note: Does NOT include the motivic Rogers isomorphism `Ψ_F` or `per(Ψ_F(x)) ≡ 2π² ρ(x)`;
those are isolated separately in `MotivicRogersBridge`. -/
structure BlochRegulatorInput where
  B : (F : IntermediateField ℚ ℂ) → [FiniteDimensional ℚ F] → Type
  addCommGroup : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F], AddCommGroup (B F)
  moduleQ : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F],
    @Module ℚ (B F) _ (addCommGroup F).toAddCommMonoid
  /-- Functorial base-change `B(F₁)_ℚ →ₗ[ℚ] B(F₂)_ℚ` for number fields `F₁ ≤ F₂`. -/
  B_map : ∀ {F₁ F₂ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂],
    F₁ ≤ F₂ →
    @LinearMap ℚ ℚ _ _ (RingHom.id ℚ) (B F₁) (B F₂)
      (addCommGroup F₁).toAddCommMonoid (addCommGroup F₂).toAddCommMonoid
      (moduleQ F₁) (moduleQ F₂)
  B_map_injective : ∀ {F₁ F₂ : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂] (h : F₁ ≤ F₂),
    Function.Injective (B_map h)
  B_map_id : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (x : B F),
    B_map (le_refl F) x = x
  B_map_comp : ∀ {F₁ F₂ F₃ : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂] [FiniteDimensional ℚ F₃]
    (h₁ : F₁ ≤ F₂) (h₂ : F₂ ≤ F₃) (x : B F₁),
    B_map (le_trans h₁ h₂) x = B_map h₂ (B_map h₁ x)
  /-- Galois action `Aut(L/ℚ) → Aut_ℚ(B(L)_ℚ)`. -/
  B_gal : ∀ (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L], (L ≃ₐ[ℚ] L) →*
    @LinearEquiv ℚ ℚ _ _ (RingHom.id ℚ) (RingHom.id ℚ) _ _ (B L) (B L)
      (addCommGroup L).toAddCommMonoid (addCommGroup L).toAddCommMonoid
      (moduleQ L) (moduleQ L)
  /-- Galois descent via `K_3`-transfer (`B(K)_ℚ = B(L)_ℚ^{Gal(L/K)}` for Galois `L/ℚ`;
  `[NY95, Prop. 2.1, p. 6]`, REFEREED). -/
  B_gal_descent : ∀ {K L : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (hKL : K ≤ L) (x : B L),
    (∀ σ : L ≃ₐ[ℚ] L, (∀ a : K, (σ ⟨a.1, hKL a.2⟩).1 = a.1) → B_gal L σ x = x) ↔
      ∃ y : B K, B_map hKL y = x
  /-- Complex conjugation acts trivially on `B(K)_ℚ` when `K ⊂ ℝ`. -/
  B_real_fixed : ∀ {K L : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ L]
    (hKL : K ≤ L) (hL : IsConjStable L),
    (∀ z : ℂ, z ∈ K → z.im = 0) →
    ∀ y : B K, B_gal L (conjAut hL) (B_map hKL y) = B_map hKL y
  /-- Bloch regulator lift `ρ : B(F)_ℚ →ₗ[ℚ] ℂ` representing `ρ(x) ∈ ℂ/ℚ` (`[NY99, §7]`). -/
  rhoLift : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F],
    @LinearMap ℚ ℚ _ _ (RingHom.id ℚ) (B F) ℂ
      (addCommGroup F).toAddCommMonoid _ (moduleQ F) _
  rhoLift_map : ∀ {F₁ F₂ : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂] (h : F₁ ≤ F₂) (x : B F₁),
    ModQ (rhoLift F₂ (B_map h x)) (rhoLift F₁ x)
  /-- Conjugation equivariance `ρ(c(y)) ≡ \overline{ρ(y)} (mod ℚ)` (`[NY99, §7]`). -/
  rhoLift_conj : ∀ {L : IntermediateField ℚ ℂ} [FiniteDimensional ℚ L]
    (hL : IsConjStable L) (y : B L),
    ModQ (rhoLift L (B_gal L (conjAut hL) y)) (starRingEnd ℂ (rhoLift L y))

attribute [instance] BlochRegulatorInput.addCommGroup BlochRegulatorInput.moduleQ

/-- **PAPER-SPECIFIC INTERNAL BRIDGE (Lemma 4.1 motivic path-homology / Tannakian assembly):**
Encapsulates the unformalized motivic fundamental groupoid / `MTM_ℚ(F)` realization of the
motivic Rogers isomorphism `Ψ_F : B(F)_ℚ ≃ₗ[ℚ] V_2(F)` and its normalized period comparison
`per(Ψ_F(x)) ≡ 2π² ρ(x) (mod π² ℚ)`.
**Not classified as a refereed external theorem:** the algebraic Hopf-coproduct (Step 2),
log-wedge cancellation (Step 4), and all-embeddings Borel-regulator descent/isomorphism (Step 4)
of Lemma 4.1 are proved independently in `Proofs/BlochHyperbolic.lean`. -/
structure MotivicRogersBridge (E : MotivicExtSystem) (H : BlochRegulatorInput) where
  Psi : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F], H.B F ≃ₗ[ℚ] E.V F 2
  Psi_map : ∀ {F₁ F₂ : IntermediateField ℚ ℂ}
    [FiniteDimensional ℚ F₁] [FiniteDimensional ℚ F₂] (h : F₁ ≤ F₂) (x : H.B F₁),
    Psi F₂ (H.B_map h x) = E.baseChange h 2 (Psi F₁ x)
  Psi_gal : ∀ (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L] (σ : L ≃ₐ[ℚ] L) (x : H.B L),
    Psi L (H.B_gal L σ x) = E.galAct L 2 σ (Psi L x)
  Psi_period : ∀ (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (x : H.B F),
    ModPiSqQ (E.zPer F 2 (Psi F x)) (2 * (Real.pi : ℂ) ^ 2 * H.rhoLift F x)

/-- The Bloch--Wigner dilogarithm `D_2(x) := Im(2π² ρ(x))` on `B(F)_ℚ`. -/
def BlochRegulatorInput.D2 (H : BlochRegulatorInput)
    (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (x : H.B F) : ℝ :=
  (2 * (Real.pi : ℂ) ^ 2 * H.rhoLift F x).im

/-- Conjugation-invariant (`+`) projection `x⁺ := ½ (x + c(x))` in `B(L)_ℚ`. -/
def BlochRegulatorInput.plusPart (H : BlochRegulatorInput)
    {L : IntermediateField ℚ ℂ} [FiniteDimensional ℚ L] (hL : IsConjStable L) (x : H.B L) :
    H.B L :=
  ((1 / 2 : ℚ)) • (x + H.B_gal L (conjAut hL) x)

/-- Conjugation-anti-invariant (`-`) projection `x⁻ := ½ (x - c(x))` in `B(L)_ℚ`. -/
def BlochRegulatorInput.minusPart (H : BlochRegulatorInput)
    {L : IntermediateField ℚ ℂ} [FiniteDimensional ℚ L] (hL : IsConjStable L) (x : H.B L) :
    H.B L :=
  ((1 / 2 : ℚ)) • (x - H.B_gal L (conjAut hL) x)

/-- Neumann--Yang invariant data of an oriented finite-volume hyperbolic 3-manifold `M`
(`[NY99, Thms. 1.1–1.3, Cor. 6.2]`, REFEREED). -/
structure HyperbolicManifoldData (H : BlochRegulatorInput) where
  kM : IntermediateField ℚ ℂ
  finDim : FiniteDimensional ℚ kM
  betaM : H.B kM
  vol : ℝ
  cs : ℝ
  vol_pos : 0 < vol
  vol_eq_D2 : vol = H.D2 kM betaM
  ny_reg : ModPiSqQ (2 * (Real.pi : ℂ) ^ 2 * H.rhoLift kM betaM) (Complex.I * (vol : ℂ) - (cs : ℂ))

attribute [instance] HyperbolicManifoldData.finDim

/-- Nonorientable finite-volume hyperbolic 3-manifold data via its oriented double cover `M̃`
with `vol(M) = ½ vol(M̃)`. -/
structure NonorientableHyperbolicData (H : BlochRegulatorInput) where
  cover : HyperbolicManifoldData H
  vol : ℝ
  vol_eq_half : vol = cover.vol / 2

/-! ## §5 Cyclotomic MZVs, Deligne--Glanois Levels, and Table 2 Basis Index Sets -/

/-- The five Deligne--Glanois levels of Theorem 1.3(2) and Table 2. -/
inductive DeligneLevel where
  | N2 : DeligneLevel
  | N3 : DeligneLevel
  | N4 : DeligneLevel
  | N6unr : DeligneLevel
  | N8 : DeligneLevel
  deriving DecidableEq, Repr

/-- Exact weight-`w` dimension `d_w^N` from Table 2: `F_{w+1}` for `N ∈ {2, 6_unr}`,
`2^w` for `N ∈ {3, 4}`, and `3^w` for `N = 8`. -/
def deligneDim : DeligneLevel → ℕ → ℕ
  | .N2, w => Nat.fib (w + 1)
  | .N3, w => 2 ^ w
  | .N4, w => 2 ^ w
  | .N6unr, w => Nat.fib (w + 1)
  | .N8, w => 3 ^ w

/-- Explicit Table 2 weight-`w` basis index tuples (including depth `p = 0`):
- `N = 2`: `(y₁, ..., y_p)` with `y_i ≥ 0` and `s ≥ 0` such that `∑ (2y_i + 1) + 2s = w`.
- `N = 3, 4`: `(x₁, ..., x_p)` with `x_i ≥ 1` and `s ≥ 0` such that `∑ x_i + s = w`.
- `N = 6_unr`: `(x₁, ..., x_p)` with `x_i ≥ 2` and `s ≥ 0` such that `∑ x_i + s = w`.
- `N = 8`: `((x₁, ε₁), ..., (x_p, ε_p))` with `x_i ≥ 1`, `ε_i ∈ Bool` (`±1`), and `s ≥ 0`
  such that `∑ x_i + s = w`. -/
def DeligneBasisIdx : DeligneLevel → ℕ → Type
  | .N2, w => {p : List ℕ × ℕ // (p.1.map (fun y => 2 * y + 1)).sum + 2 * p.2 = w}
  | .N3, w => {p : List ℕ × ℕ // (∀ x ∈ p.1, 1 ≤ x) ∧ p.1.sum + p.2 = w}
  | .N4, w => {p : List ℕ × ℕ // (∀ x ∈ p.1, 1 ≤ x) ∧ p.1.sum + p.2 = w}
  | .N6unr, w => {p : List ℕ × ℕ // (∀ x ∈ p.1, 2 ≤ x) ∧ p.1.sum + p.2 = w}
  | .N8, w => {p : List (ℕ × Bool) × ℕ // (∀ x ∈ p.1, 1 ≤ x.1) ∧ (p.1.map Prod.fst).sum + p.2 = w}

/-- Weight-`w` Hilbert series `∑_{w ≥ 0} d_w^N t^w ∈ ℚ⟦t⟧` for the five Deligne levels. -/
def deligneHilbertSeries (lvl : DeligneLevel) : PowerSeries ℚ :=
  PowerSeries.mk (fun w => (deligneDim lvl w : ℚ))

/-- Underlying `ℚ`-algebras `(H_N, O_MTM)` for a CMZV level. -/
structure CMZVBaseAlgebras where
  H : Type
  commRingH : CommRing H
  algQH : Algebra ℚ H
  OMTM : Type
  commRingO : CommRing OMTM
  algQO : Algebra ℚ OMTM

attribute [instance] CMZVBaseAlgebras.commRingH CMZVBaseAlgebras.algQH
  CMZVBaseAlgebras.commRingO CMZVBaseAlgebras.algQO

/-- Motivic CMZV level data combining:
- **REFEREED** `[DM82, Prop. 2.21(a)]` & `[DG05, arXiv Prop. 2.10]`: weight-graded motivic CMZV
  `ℚ`-algebra `H_N = ⨁_w H_{N,w}` with injective faithfully flat Tannakian pullback
  `H_N ↪ O_MTM(ℚ(ζ_N))`.
- **UNREFEREED** `[Goe26a, Thm. 1.1]`: injectivity of the period homomorphism
  `per : ℚ̄ ⊗_ℚ O_MTM(ℚ(ζ_N)) ↪ ℂ`.
**Scope note:** This interface formalizes the algebraic transfer from `E ⊗_ℚ H_N` onto its
numerical period image `E · per(H_N) ⊂ ℂ` (for `E ∈ {ℚ, ℚ̄}`); identifying the period images of
motivic CMZV generators with concrete analytic nested sums belongs to the motivic CMZV literature
(`[Del10, Gla16]`). -/
structure CMZVLevelData where
  base : CMZVBaseAlgebras
  /-- Weight grading `H_N = ⨁_{w ≥ 0} H_{N, w}` over `ℚ`. -/
  Hw : ℕ → Submodule ℚ base.H
  Hw_internal : DirectSum.IsInternal Hw
  /-- Faithfully flat Tannakian pullback `H_N ↪ O_MTM` (`[DM82, Prop. 2.21(a)]`, REFEREED). -/
  pullback : base.H →ₐ[ℚ] base.OMTM
  pullback_injective : Function.Injective pullback
  /-- Period homomorphism `per_{ℚ̄} : ℚ̄ ⊗_ℚ O_MTM →ₐ[ℚ̄] ℂ` (`[DG05, arXiv Prop. 2.10]` +
  `[Goe26a, Thm. 1.1]`, UNREFEREED). -/
  perQbar : (Qbar ⊗[ℚ] base.OMTM) →ₐ[Qbar] ℂ
  perQbar_injective : Function.Injective perQbar

/-- The motivic CMZV `ℚ`-algebra `H_N` of `D`. -/
abbrev CMZVLevelData.H (D : CMZVLevelData) : Type := D.base.H

/-- The composite `ℚ̄`-algebra period homomorphism `per_{ℚ̄} : ℚ̄ ⊗_ℚ H_N →ₐ[ℚ̄] ℂ`. -/
def CMZVLevelData.perH_Qbar (D : CMZVLevelData) : (Qbar ⊗[ℚ] D.H) →ₐ[Qbar] ℂ :=
  D.perQbar.comp (Algebra.TensorProduct.map (AlgHom.id Qbar Qbar) D.pullback)

/-- The composite `ℚ`-algebra period homomorphism `per_ℚ : H_N →ₐ[ℚ] ℂ`. -/
def CMZVLevelData.perH_Q (D : CMZVLevelData) : D.H →ₐ[ℚ] ℂ :=
  (D.perH_Qbar.restrictScalars ℚ).comp Algebra.TensorProduct.includeRight

/-- The numerical `ℚ`-algebra `𝒵_N := per_ℚ(H_N) ⊂ ℂ`. -/
def CMZVLevelData.ZN_Q (D : CMZVLevelData) : Subalgebra ℚ ℂ :=
  D.perH_Q.range

/-- The numerical `ℚ̄`-algebra `ℚ̄ · 𝒵_N := per_{ℚ̄}(ℚ̄ ⊗_ℚ H_N) ⊂ ℂ`. -/
def CMZVLevelData.ZN_Qbar (D : CMZVLevelData) : Subalgebra Qbar ℂ :=
  D.perH_Qbar.range

/-- The weight-`w` numerical `ℚ`-subspace `𝒵_{N,w} := per_ℚ(H_{N,w}) ⊂ 𝒵_N`. -/
def CMZVLevelData.ZNw_Q (D : CMZVLevelData) (w : ℕ) : Submodule ℚ D.ZN_Q :=
  (D.Hw w).map D.perH_Q.rangeRestrict.toLinearMap

/-- The weight-`w` numerical `ℚ̄`-subspace `ℚ̄ · 𝒵_{N,w} ⊂ ℚ̄ · 𝒵_N`. -/
def CMZVLevelData.ZNw_Qbar (D : CMZVLevelData) (w : ℕ) : Submodule Qbar D.ZN_Qbar :=
  ((D.Hw w).baseChange Qbar).map D.perH_Qbar.rangeRestrict.toLinearMap

end CatalanTranscendence
