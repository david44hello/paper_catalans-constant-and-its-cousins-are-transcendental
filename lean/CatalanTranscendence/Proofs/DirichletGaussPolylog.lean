/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import CatalanTranscendence.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.ZMod
public import Mathlib.Analysis.PSeries

/-! # Section 3(a): Unconditional Gauss-Sum Polylogarithm Formula (Lemma 3.1) & Catalan Character

Pure-Mathlib unconditional proofs of:
- `conjChar_apply`, `conjChar_isPrimitive`, `gaussSumC_orthogonality`, `gaussSumC_norm_sq`,
  `gaussSumC_ne_zero`, `gaussSumC_mem_Qbar`.
- Uniform Abel summation-by-parts bound (`abel_partial_sum_bound`), proving both
  `polylog 1 z = -Complex.log (1 - z)` for `‖z‖ = 1, z ≠ 1` and ordered partial-sum convergence
  of `dirichletLPartial χ 1` to `χ.LFunction 1` for `χ ≠ 1`.
- **Lemma 3.1(1), (2), (3)** (`lemma_3_1_part1_proved`, `lemma_3_1_part2_proved`,
  `lemma_3_1_part3_proved`).
- `chiNeg4_isPrimitive`, `catalanG_eq_LFunction`, and `LFunction_conjChar_eq_conj`.
-/

@[expose] public section
noncomputable section

namespace CatalanTranscendence.Proofs

open Complex Finset Filter Topology CatalanTranscendence

/-! ## Elementary Properties of `zetaN`, `conjChar`, and `gaussSumC` -/

/-- `zetaN N ^ m = exp (2πi * m / N)`. -/
theorem zetaN_pow (N m : ℕ) :
    (zetaN N) ^ m = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (N : ℂ)) := by
  rw [zetaN, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- `zetaN N` agrees with Mathlib's `ZMod.stdAddChar` on `ZMod N`. -/
theorem stdAddChar_eq_zetaN_pow {N : ℕ} [NeZero N] (x : ZMod N) :
    ZMod.stdAddChar x = (zetaN N) ^ x.val := by
  have h := ZMod.toCircle_intCast (N := N) (x.val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [ZMod.stdAddChar_apply, h, zetaN_pow]
  congr 1

/-- `‖zetaN N‖ = 1`. -/
theorem norm_zetaN (N : ℕ) : ‖zetaN N‖ = 1 := by
  rw [zetaN]
  have h : (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) = ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- `starRingEnd ℂ (zetaN N) = (zetaN N)⁻¹`. -/
theorem conj_zetaN (N : ℕ) : starRingEnd ℂ (zetaN N) = (zetaN N)⁻¹ := by
  rw [zetaN, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

/-- `zetaN N ^ a = 1` iff `N ∣ a` (for `N ≠ 0`). -/
theorem zetaN_pow_eq_one_iff {N : ℕ} [NeZero N] (a : ℕ) :
    (zetaN N) ^ a = 1 ↔ N ∣ a := by
  rw [zetaN_pow, Complex.exp_eq_one_iff]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    have h1 : (a : ℂ) = (n : ℂ) * (N : ℂ) := by
      have hmul := congrArg (fun z => z * (N : ℂ)) hn
      rw [div_mul_cancel₀ _ hN] at hmul
      have hfac : (2 * (Real.pi : ℂ) * Complex.I) * (a : ℂ) =
          (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (N : ℂ)) := by
        calc (2 * (Real.pi : ℂ) * Complex.I) * (a : ℂ)
            = 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) := rfl
          _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (N : ℂ) := hmul
          _ = (2 * (Real.pi : ℂ) * Complex.I) * ((n : ℂ) * (N : ℂ)) := by ring
      exact mul_left_cancel₀ h2piI hfac
    have h2 : (a : ℤ) = n * (N : ℤ) := by exact_mod_cast h1
    have h3 : (N : ℤ) ∣ (a : ℤ) := ⟨n, by linarith⟩
    exact Int.ofNat_dvd.mp h3
  · rintro ⟨k, rfl⟩
    refine ⟨(k : ℤ), ?_⟩
    push_cast
    field_simp [hN]

/-- For `N ≥ 2` and any unit `a : (ZMod N)ˣ`, `zetaN N ^ a.val.val ≠ 1`. -/
theorem zetaN_pow_unit_ne_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) (a : (ZMod N)ˣ) :
    (zetaN N) ^ a.val.val ≠ 1 := by
  intro h
  have hdvd : N ∣ a.val.val := (zetaN_pow_eq_one_iff a.val.val).mp h
  have hlt : a.val.val < N := ZMod.val_lt a.val
  have h0 : a.val.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  have ha0 : (a.val : ZMod N) = 0 := by
    rw [← ZMod.natCast_zmod_val a.val, h0, Nat.cast_zero]
  have h1 : (1 : ZMod N) = 0 := by
    have := congrArg (fun x => x * (a⁻¹).val) ha0
    simpa using this
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  exact one_ne_zero h1

/-- For any unit `a : (ZMod N)ˣ`, `zetaN N ^ ((-a : (ZMod N)ˣ).val.val) = starRingEnd ℂ (zetaN N ^ a.val.val)`. -/
theorem zetaN_pow_neg_unit {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) :
    (zetaN N) ^ ((-a : (ZMod N)ˣ).val.val) = starRingEnd ℂ ((zetaN N) ^ a.val.val) := by
  have h1 : ((zetaN N) ^ ((-a : (ZMod N)ˣ).val.val)) * ((zetaN N) ^ a.val.val) = 1 := by
    rw [← pow_add, zetaN_pow_eq_one_iff]
    have hmod : (((-a : (ZMod N)ˣ).val.val + a.val.val : ℕ) : ZMod N) = 0 := by
      push_cast
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).mp hmod
  rw [map_pow, conj_zetaN, inv_pow]
  exact eq_inv_of_mul_eq_one_left h1

/-- Pointwise complex conjugation equals `conjChar χ = χ⁻¹`. -/
theorem conjChar_apply {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x : ZMod N) :
    conjChar χ x = starRingEnd ℂ (χ x) := by
  by_cases hx : IsUnit x
  · rcases hx with ⟨u, rfl⟩
    have hpow : (χ u) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm : ‖χ u‖ = 1 := by
      have hnp : ‖χ u‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
        rw [← norm_pow, hpow, norm_one]
      have hpos : 0 < Fintype.card (ZMod N)ˣ := Fintype.card_pos
      nlinarith [pow_eq_one_iff_of_nonneg (norm_nonneg (χ u)) hpos.ne' |>.mp hnp]
    have hmul : starRingEnd ℂ (χ u) * χ u = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      simp
    have hinv : conjChar χ u = (χ u)⁻¹ := by
      change (χ⁻¹) u = (χ u)⁻¹
      rw [MulChar.inv_apply_eq_inv χ u, Ring.inverse_eq_inv]
    rw [hinv]
    exact (eq_inv_of_mul_eq_one_left hmul).symm
  · change (χ⁻¹) x = starRingEnd ℂ (χ x)
    rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx, map_zero]

/-- `conjChar χ` is primitive whenever `χ` is primitive. -/
theorem conjChar_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) : (conjChar χ).IsPrimitive := by
  unfold DirichletCharacter.IsPrimitive conjChar at *
  rw [DirichletCharacter.conductor_inv]
  exact hχ

/-- `gaussSumC χ` equals Mathlib's `gaussSum χ ZMod.stdAddChar`. -/
theorem gaussSumC_eq_gaussSum {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    gaussSumC χ = gaussSum χ ZMod.stdAddChar := by
  unfold gaussSumC gaussSum
  symm
  calc ∑ x : ZMod N, χ x * ZMod.stdAddChar x
      = ∑ x ∈ (Finset.univ.filter IsUnit), χ x * ZMod.stdAddChar x := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ IsUnit]
        have hzero : ∑ x ∈ Finset.univ.filter (fun x : ZMod N => ¬IsUnit x),
            χ x * ZMod.stdAddChar x = 0 := by
          refine Finset.sum_eq_zero (fun x hx => ?_)
          rw [MulChar.map_nonunit χ (Finset.mem_filter.mp hx).2, zero_mul]
        rw [hzero, add_zero]
    _ = ∑ a : (ZMod N)ˣ, χ a * (zetaN N) ^ a.val.val := by
        refine Finset.sum_nbij' (fun x => if hx : IsUnit x then hx.unit else 1)
          (fun a => (a : ZMod N)) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isUnit⟩
        · intro x hx
          have hxu : IsUnit x := (Finset.mem_filter.mp hx).2
          simp [hxu]
        · intro a _
          ext
          simp [a.isUnit]
        · intro x hx
          have hxu : IsUnit x := (Finset.mem_filter.mp hx).2
          simp only [hxu, ↓reduceDIte, IsUnit.unit_spec, stdAddChar_eq_zetaN_pow]

/-- **Gauss-sum orthogonality (for ALL `m : ℕ`, no coprimality restriction):**
For any primitive `χ` of conductor `N ≥ 1` and every `m : ℕ`,
`∑_{a ∈ (ℤ/Nℤ)ˣ} χ̄(a) ζ_N^{a m} = τ(χ̄) χ(m)`. -/
theorem gaussSumC_orthogonality {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (m : ℕ) :
    ∑ a : (ZMod N)ˣ, (conjChar χ) a * (zetaN N) ^ (a.val.val * m) =
      gaussSumC (conjChar χ) * χ (m : ZMod N) := by
  have hprim : (conjChar χ).IsPrimitive := conjChar_isPrimitive hχ
  have hms := _root_.gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hprim (m : ZMod N)
  have hinv : (conjChar χ)⁻¹ = χ := inv_inv χ
  rw [hinv, ← gaussSumC_eq_gaussSum, mul_comm] at hms
  rw [← hms]
  unfold gaussSum
  symm
  calc ∑ x : ZMod N, conjChar χ x * (ZMod.stdAddChar.mulShift (m : ZMod N)) x
      = ∑ x ∈ Finset.univ.filter IsUnit, conjChar χ x * (ZMod.stdAddChar.mulShift (m : ZMod N)) x := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ IsUnit]
        have hzero : ∑ x ∈ Finset.univ.filter (fun x : ZMod N => ¬IsUnit x),
            conjChar χ x * (ZMod.stdAddChar.mulShift (m : ZMod N)) x = 0 := by
          refine Finset.sum_eq_zero (fun x hx => ?_)
          rw [MulChar.map_nonunit (conjChar χ) (Finset.mem_filter.mp hx).2, zero_mul]
        rw [hzero, add_zero]
    _ = ∑ a : (ZMod N)ˣ, conjChar χ a * (zetaN N) ^ (a.val.val * m) := by
        refine Finset.sum_nbij' (fun x => if hx : IsUnit x then hx.unit else 1)
          (fun a => (a : ZMod N)) ?_ ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isUnit⟩
        · intro x hx
          have hxu : IsUnit x := (Finset.mem_filter.mp hx).2
          simp [hxu]
        · intro a _
          ext; simp [a.isUnit]
        · intro x hx
          have hxu : IsUnit x := (Finset.mem_filter.mp hx).2
          simp only [hxu, ↓reduceDIte, IsUnit.unit_spec, AddChar.mulShift_apply,
            stdAddChar_eq_zetaN_pow]
          congr 1
          have hmod : (((m : ZMod N) * x).val : ℕ) % N = (x.val * m) % N := by
            rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
            have h1 : (((m : ZMod N) * x).val : ZMod N) = ((x.val * m : ℕ) : ZMod N) := by
              rw [ZMod.natCast_zmod_val]; push_cast; rw [ZMod.natCast_zmod_val, mul_comm]
            have h2 := congrArg ZMod.val h1
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt _)] at h2
          rw [← Nat.div_add_mod (((m : ZMod N) * x).val) N, pow_add, pow_mul, zetaN_pow_eq_one,
            one_pow, one_mul, ← Nat.div_add_mod (x.val * m) N, pow_add, pow_mul, zetaN_pow_eq_one,
            one_pow, one_mul, hmod]

/-- For primitive `χ` of conductor `N ≥ 1`, `‖τ(χ̄)‖² = N`. -/
theorem gaussSumC_norm_sq {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) : ‖gaussSumC (conjChar χ)‖ ^ 2 = (N : ℝ) := by
  -- Compute ∑_{m : ZMod N} ‖∑_a χ̄(a) e(a m)‖² in two ways!
  have h1 : ∑ m : ZMod N, ‖gaussSumC (conjChar χ) * χ m‖ ^ 2 =
      ‖gaussSumC (conjChar χ)‖ ^ 2 * (Fintype.card (ZMod N)ˣ : ℝ) := by
    calc ∑ m : ZMod N, ‖gaussSumC (conjChar χ) * χ m‖ ^ 2
        = ∑ m : ZMod N, ‖gaussSumC (conjChar χ)‖ ^ 2 * ‖χ m‖ ^ 2 := by
          refine Finset.sum_congr rfl (fun m _ => ?_); rw [norm_mul, mul_pow]
      _ = ‖gaussSumC (conjChar χ)‖ ^ 2 * ∑ m : ZMod N, ‖χ m‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = ‖gaussSumC (conjChar χ)‖ ^ 2 * (Fintype.card (ZMod N)ˣ : ℝ) := by
          congr 1
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ IsUnit]
          have h0 : ∑ m ∈ Finset.univ.filter (fun m : ZMod N => ¬IsUnit m), ‖χ m‖ ^ 2 = 0 := by
            refine Finset.sum_eq_zero (fun m hm => ?_)
            rw [MulChar.map_nonunit χ (Finset.mem_filter.mp hm).2, norm_zero, zero_pow (by norm_num)]
          rw [h0, add_zero]
          have h1u : ∀ m ∈ Finset.univ.filter IsUnit, ‖χ m‖ ^ 2 = (1 : ℝ) := by
            intro m hm
            rcases (Finset.mem_filter.mp hm).2 with ⟨u, rfl⟩
            have hpow : (χ u) ^ Fintype.card (ZMod N)ˣ = 1 := by
              rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
            have hnorm : ‖χ u‖ = 1 := by
              have hnp : ‖χ u‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
                rw [← norm_pow, hpow, norm_one]
              exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hnp
            rw [hnorm, one_pow]
          rw [Finset.sum_congr rfl h1u, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun x => (Finset.mem_filter.mp x.2).2.unit
              invFun := fun u => ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩⟩
              left_inv := fun x => by ext; exact (Finset.mem_filter.mp x.2).2.unit_spec
              right_inv := fun u => by ext; simp }
  -- On the other hand, parseval sum over m : ZMod N equals N * φ(N)
  have h2 : ∑ m : ZMod N, ‖gaussSumC (conjChar χ) * χ m‖ ^ 2 =
      (N : ℝ) * (Fintype.card (ZMod N)ˣ : ℝ) := by
    have hcast : (∑ m : ZMod N, (‖gaussSumC (conjChar χ) * χ m‖ ^ 2 : ℂ)) =
        ((N : ℂ) * (Fintype.card (ZMod N)ˣ : ℂ)) := by
      have hterm : ∀ m : ZMod N, (‖gaussSumC (conjChar χ) * χ m‖ ^ 2 : ℂ) =
          (∑ a : (ZMod N)ˣ, (conjChar χ) a * ZMod.stdAddChar (a.val * m)) *
          (∑ b : (ZMod N)ˣ, χ b * ZMod.stdAddChar (-(b.val * m))) := by
        intro m
        have horth : gaussSumC (conjChar χ) * χ m =
            ∑ a : (ZMod N)ˣ, (conjChar χ) a * ZMod.stdAddChar (a.val * m) := by
          have hm := gaussSumC_orthogonality hχ m.val
          rw [ZMod.natCast_zmod_val] at hm
          rw [← hm]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          congr 1
          rw [stdAddChar_eq_zetaN_pow]
          have hmod : (a.val * m).val % N = (a.val.val * m.val) % N := by
            rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
            have h1 : (((a.val * m).val : ℕ) : ZMod N) = ((a.val.val * m.val : ℕ) : ZMod N) := by
              rw [ZMod.natCast_zmod_val]; push_cast; simp
            have h2 := congrArg ZMod.val h1
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt _)] at h2
          rw [← Nat.div_add_mod (a.val.val * m.val) N, pow_add, pow_mul, zetaN_pow_eq_one,
            one_pow, one_mul, ← hmod]
          symm
          rw [← Nat.div_add_mod (a.val * m).val N, pow_add, pow_mul, zetaN_pow_eq_one,
            one_pow, one_mul, Nat.div_add_mod]
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, horth, map_sum]
        congr 1
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [map_mul, ← conjChar_apply, show conjChar (conjChar χ) = χ from inv_inv χ]
        congr 1
        rw [stdAddChar_eq_zetaN_pow, stdAddChar_eq_zetaN_pow, map_pow, conj_zetaN, inv_pow]
        have hprod : (zetaN N) ^ (-(b.val * m)).val * (zetaN N) ^ (b.val * m).val = 1 := by
          rw [← pow_add, zetaN_pow_eq_one_iff]
          exact (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; simp)
        exact (eq_inv_of_mul_eq_one_left hprod).symm
      simp_rw [hterm, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      trans (∑ a : (ZMod N)ˣ, ∑ b : (ZMod N)ˣ,
        ((conjChar χ) a * χ b) * ∑ m : ZMod N, ZMod.stdAddChar ((a.val - b.val) * m))
      · refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        have hadd : ZMod.stdAddChar (a.val * m) * ZMod.stdAddChar (-(b.val * m)) =
            ZMod.stdAddChar ((a.val - b.val) * m) := by
          rw [← AddChar.map_add_eq_mul]
          congr 1
          ring
        calc (conjChar χ) a * ZMod.stdAddChar (a.val * m) *
              (χ b * ZMod.stdAddChar (-(b.val * m)))
            = ((conjChar χ) a * χ b) *
                (ZMod.stdAddChar (a.val * m) * ZMod.stdAddChar (-(b.val * m))) := by ring
          _ = ((conjChar χ) a * χ b) * ZMod.stdAddChar ((a.val - b.val) * m) := by rw [hadd]
      · have hinner : ∀ a b : (ZMod N)ˣ,
            ∑ m : ZMod N, ZMod.stdAddChar ((a.val - b.val) * m) = if a = b then (N : ℂ) else 0 := by
          intro a b
          have hms := AddChar.sum_mulShift (a.val - b.val) (ZMod.isPrimitive_stdAddChar N)
          have hsum_eq : ∑ m : ZMod N, ZMod.stdAddChar ((a.val - b.val) * m) =
              ∑ m : ZMod N, ZMod.stdAddChar (m * (a.val - b.val)) :=
            Finset.sum_congr rfl (fun m _ => by rw [mul_comm])
          rw [hsum_eq, hms, ZMod.card]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : (a.val - b.val : ZMod N) ≠ 0 := by
              intro h0; exact hab (Units.ext (sub_eq_zero.mp h0))
            simp [hab, hne]
        simp_rw [hinner, mul_ite, mul_zero, Finset.sum_ite_eq]
        have hdiag : ∀ a : (ZMod N)ˣ,
            (if a ∈ (Finset.univ : Finset (ZMod N)ˣ) then (conjChar χ) a * χ a * (N : ℂ) else 0) =
              (N : ℂ) := by
          intro a
          have hca : (conjChar χ) a * χ a = 1 := by
            change (χ⁻¹) a * χ a = 1
            have hne : χ a ≠ 0 := by
              have hmul : χ a * χ (a⁻¹ : (ZMod N)ˣ) = 1 := by
                rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
              exact left_ne_zero_of_mul_eq_one hmul
            rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv, inv_mul_cancel₀ hne]
          simp [hca]
        simp_rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact_mod_cast hcast
  have hphi : (Fintype.card (ZMod N)ˣ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact mul_right_cancel₀ hphi (h1.symm.trans h2)

/-- For primitive `χ` of conductor `N ≥ 1`, `τ(χ̄) ≠ 0`. -/
theorem gaussSumC_ne_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) : gaussSumC (conjChar χ) ≠ 0 := by
  intro h0
  have hsq := gaussSumC_norm_sq hχ
  rw [h0, norm_zero, zero_pow (by norm_num)] at hsq
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  exact hN hsq.symm

/-- Every Gauss sum `τ(χ)` lies in `Qbar`. -/
theorem gaussSumC_mem_Qbar {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    gaussSumC χ ∈ Qbar := by
  unfold gaussSumC
  refine Qbar.sum_mem (fun a _ => Qbar.mul_mem (dirChar_mem_Qbar χ a) ?_)
  exact Qbar.pow_mem (isIntegral_zetaN N) a.val.val

/-! ## Uniform Abel Summation by Parts & Convergence of Polylogs and `L(k, χ)` -/

/-- Elementary Abel summation-by-parts bound: if partial sums `∑_{j=1}^n f j` are bounded by `B`
and `w : ℕ → ℝ` is nonnegative and antitone, then for all `N ≤ M`,
`‖∑_{m ∈ Icc (N+1) M} (w m : ℂ) * f m‖ ≤ 2 * B * w (N + 1)`. -/
theorem abel_partial_sum_bound
    (f : ℕ → ℂ) (w : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ n : ℕ, ‖∑ j ∈ Finset.Icc 1 n, f j‖ ≤ B)
    (hw_nn : ∀ m : ℕ, 0 ≤ w m)
    (hw_anti : ∀ m : ℕ, 1 ≤ m → w (m + 1) ≤ w m)
    {N M : ℕ} (hNM : N ≤ M) :
    ‖∑ m ∈ Finset.Icc (N + 1) M, (w m : ℂ) * f m‖ ≤ 2 * B * w (N + 1) := by
  let S : ℕ → ℂ := fun n => ∑ j ∈ Finset.Icc 1 n, f j
  have hS_step : ∀ m : ℕ, 1 ≤ m → f m = S m - S (m - 1) := by
    intro m hm
    dsimp only [S]
    cases m with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      ring
  by_cases hlt : N = M
  · subst hlt
    simp only [Finset.Icc_eq_empty (by omega : ¬N + 1 ≤ N), Finset.sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hB) (hw_nn _)
  · have hNM' : N + 1 ≤ M := by omega
    -- Exact telescoping identity by induction on M ≥ N + 1
    have htele : ∀ K : ℕ, N + 1 ≤ K →
        ∑ m ∈ Finset.Icc (N + 1) K, (w m : ℂ) * f m =
          (w K : ℂ) * S K - (w (N + 1) : ℂ) * S N +
            ∑ m ∈ Finset.Icc (N + 1) (K - 1), ((w m - w (m + 1) : ℝ) : ℂ) * S m := by
      intro K hK
      induction K, hK using Nat.le_induction with
      | base =>
        have hIcc1 : Finset.Icc (N + 1) (N + 1) = {N + 1} := Finset.Icc_self (N + 1)
        have hIcc2 : Finset.Icc (N + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hIcc1, Finset.sum_singleton, Nat.add_sub_cancel, hIcc2, Finset.sum_empty, add_zero,
          hS_step (N + 1) (by omega), Nat.add_sub_cancel]
        ring
      | succ K hK ih =>
        have hIcc1 : Finset.Icc (N + 1) (K + 1) = insert (K + 1) (Finset.Icc (N + 1) K) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc (N + 1) K = insert K (Finset.Icc (N + 1) (K - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc1, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel,
          hIcc2, Finset.sum_insert (by simp; omega), hS_step (K + 1) (by omega),
          Nat.add_sub_cancel]
        push_cast
        ring
    rw [htele M hNM']
    have hnorm1 : ‖(w M : ℂ) * S M‖ ≤ w M * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn M)]
      exact mul_le_mul_of_nonneg_left (hf M) (hw_nn M)
    have hnorm2 : ‖(w (N + 1) : ℂ) * S N‖ ≤ w (N + 1) * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn (N + 1))]
      exact mul_le_mul_of_nonneg_left (hf N) (hw_nn (N + 1))
    have hnorm3 : ‖∑ m ∈ Finset.Icc (N + 1) (M - 1), ((w m - w (m + 1) : ℝ) : ℂ) * S m‖ ≤
        (w (N + 1) - w M) * B := by
      calc ‖∑ m ∈ Finset.Icc (N + 1) (M - 1), ((w m - w (m + 1) : ℝ) : ℂ) * S m‖
          ≤ ∑ m ∈ Finset.Icc (N + 1) (M - 1), ‖((w m - w (m + 1) : ℝ) : ℂ) * S m‖ :=
            norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.Icc (N + 1) (M - 1), (w m - w (m + 1)) * B := by
            refine Finset.sum_le_sum (fun m hm => ?_)
            have hm1 : 1 ≤ m := by rw [Finset.mem_Icc] at hm; omega
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hw_anti m hm1))]
            exact mul_le_mul_of_nonneg_left (hf m) (sub_nonneg.mpr (hw_anti m hm1))
        _ = (∑ m ∈ Finset.Icc (N + 1) (M - 1), (w m - w (m + 1))) * B := by
            rw [← Finset.sum_mul]
        _ = (w (N + 1) - w M) * B := by
            congr 1
            clear hnorm1 hnorm2 htele hNM hlt
            induction M, hNM' using Nat.le_induction with
            | base =>
              rw [Nat.add_sub_cancel, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
            | succ K hK ih =>
              have hIcc : Finset.Icc (N + 1) K = insert K (Finset.Icc (N + 1) (K - 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert (by simp; omega), ih]
              ring
    have htri : ‖(w M : ℂ) * S M - (w (N + 1) : ℂ) * S N +
        ∑ m ∈ Finset.Icc (N + 1) (M - 1), ((w m - w (m + 1) : ℝ) : ℂ) * S m‖ ≤
        ‖(w M : ℂ) * S M‖ + ‖(w (N + 1) : ℂ) * S N‖ +
        ‖∑ m ∈ Finset.Icc (N + 1) (M - 1), ((w m - w (m + 1) : ℝ) : ℂ) * S m‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith

/-- For `‖z‖ = 1` and `z ≠ 1`, partial sums `∑_{j=1}^n z^j` are bounded by `2 / ‖1 - z‖`. -/
private lemma norm_geom_sum_le {z : ℂ} (hz1 : ‖z‖ = 1) (hzne : z ≠ 1) (n : ℕ) :
    ‖∑ j ∈ Finset.Icc 1 n, z ^ j‖ ≤ 2 / ‖1 - z‖ := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hzne.symm
  have hgeom : (1 - z) * (∑ j ∈ Finset.Icc 1 n, z ^ j) = z - z ^ (n + 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
      ring
  have hnorm : ‖1 - z‖ * ‖∑ j ∈ Finset.Icc 1 n, z ^ j‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    calc ‖z - z ^ (n + 1)‖ ≤ ‖z‖ + ‖z ^ (n + 1)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_pow, hz1, one_pow]
      _ = 2 := by norm_num
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr h1z
  exact (le_div_iff₀' hpos).mpr hnorm

/-- For `‖z‖ = 1` and `z ≠ 1`, `1 - z` lies in `Complex.slitPlane` (`Re(1 - z) > 0`). -/
private lemma one_sub_mem_slitPlane {z : ℂ} (hz1 : ‖z‖ = 1) (hzne : z ≠ 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  simp only [Complex.sub_re, Complex.one_re, sub_pos]
  have hre_le : z.re ≤ 1 := (Complex.re_le_norm z).trans hz1.le
  refine lt_of_le_of_ne hre_le ?_
  intro hre
  apply hzne
  have him : z.im = 0 := by
    have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.normSq_apply z
      rw [Complex.normSq_eq_norm_sq, hz1, one_pow] at this
      nlinarith
    nlinarith
  exact Complex.ext hre him

/-- **Ordered partial-sum convergence of `Li_1(z) = -log(1 - z)` on the unit circle `|z| = 1, z ≠ 1`:**
Proved unconditionally via uniform Abel summation by parts and radial limit `r → 1⁻`. -/
theorem tendsto_polylogPartial_one {z : ℂ} (hz1 : ‖z‖ = 1) (hzne : z ≠ 1) :
    Tendsto (polylogPartial 1 z) atTop (nhds (-Complex.log (1 - z))) := by
  let B : ℝ := 2 / ‖1 - z‖
  have hB : 0 ≤ B := div_nonneg (by norm_num) (norm_nonneg _)
  -- Uniform tail bound for `r ∈ [0, 1]`
  have htail : ∀ (r : ℝ), 0 ≤ r → r ≤ 1 → ∀ (N M : ℕ), N ≤ M →
      ‖∑ m ∈ Finset.Icc (N + 1) M, ((r ^ m / (m : ℝ) : ℝ) : ℂ) * z ^ m‖ ≤ 2 * B / ((N + 1 : ℕ) : ℝ) := by
    intro r hr0 hr1 N M hNM
    have hw_nn : ∀ m : ℕ, 0 ≤ r ^ m / (m : ℝ) := fun m => div_nonneg (pow_nonneg hr0 m) (Nat.cast_nonneg m)
    have hw_anti : ∀ m : ℕ, 1 ≤ m → r ^ (m + 1) / ((m + 1 : ℕ) : ℝ) ≤ r ^ m / (m : ℝ) := by
      intro m hm
      cases m with
      | zero => omega
      | succ k =>
        have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        have hk2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
        rw [div_le_div_iff₀ hk2 hk1]
        have hpow : r ^ (k + 2) ≤ r ^ (k + 1) := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg hr0 _) hr1
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
        calc r ^ (k + 2) * ((k + 1 : ℕ) : ℝ) ≤ r ^ (k + 1) * ((k + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hpow hk1.le
          _ ≤ r ^ (k + 1) * ((k + 2 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hcast (pow_nonneg hr0 _)
    have hbound := abel_partial_sum_bound (fun m => z ^ m) (fun m => r ^ m / (m : ℝ)) B hB
      (norm_geom_sum_le hz1 hzne) hw_nn hw_anti hNM
    refine hbound.trans ?_
    have hrpow : r ^ (N + 1) ≤ 1 := pow_le_one₀ hr0 hr1
    have hdiv : r ^ (N + 1) / ((N + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hrpow (by positivity)
    calc 2 * B * (r ^ (N + 1) / ((N + 1 : ℕ) : ℝ))
        ≤ 2 * B * (1 / ((N + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 2 * B / ((N + 1 : ℕ) : ℝ) := by ring
  -- Step 1: For any `r ∈ (0, 1)`, `∑_{m=1}^∞ (r z)^m / m = -log(1 - r z)`
  have hradial : ∀ r : ℝ, 0 < r → r < 1 →
      Tendsto (fun M : ℕ => ∑ m ∈ Finset.Icc 1 M, ((r ^ m / (m : ℝ) : ℝ) : ℂ) * z ^ m)
        atTop (nhds (-Complex.log (1 - (r : ℂ) * z))) := by
    intro r hr0 hr1
    have hnorm_rz : ‖(r : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hz1, mul_one]; exact hr1
    have hhs := Complex.hasSum_taylorSeries_neg_log hnorm_rz
    have hts : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (M + 1), ((r : ℂ) * z) ^ n / (n : ℂ))
        atTop (nhds (-Complex.log (1 - (r : ℂ) * z))) :=
      hhs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    convert hts using 1
    ext M
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, div_zero, add_zero]
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro n hn; rw [Finset.mem_range] at hn; exact ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hms : m - 1 + 1 = m := by omega
      rw [hms, mul_pow]
      push_cast
      ring
  -- Step 2: Estimate ‖polylogPartial 1 z N - (-log(1 - z))‖ via triangle inequality with r → 1⁻
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, 2 * B / ((N₀ + 1 : ℕ) : ℝ) < ε / 3 := by
    have hlim : Tendsto (fun N : ℕ => 2 * B / ((N + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.div_atTop h1
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N₀, hN₀⟩ := hlim (ε / 3) (by linarith)
    refine ⟨N₀, ?_⟩
    have h := hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  refine ⟨N₀, fun N hN => ?_⟩
  have hcont : ContinuousAt (fun r : ℝ => -Complex.log (1 - (r : ℂ) * z)) (1 : ℝ) := by
    have hsub : ContinuousAt (fun r : ℝ => 1 - (r : ℂ) * z) (1 : ℝ) :=
      continuousAt_const.sub ((Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).mul continuousAt_const)
    have h1 : (1 - ((1 : ℝ) : ℂ) * z) ∈ Complex.slitPlane := by
      simpa using one_sub_mem_slitPlane hz1 hzne
    have hcomp : ContinuousAt (fun r : ℝ => Complex.log (1 - (r : ℂ) * z)) (1 : ℝ) :=
      ContinuousAt.comp (f := fun r : ℝ => 1 - (r : ℂ) * z) (g := Complex.log)
        (Complex.differentiableAt_log h1).continuousAt hsub
    exact hcomp.neg
  have hfin_cont : ContinuousAt
      (fun r : ℝ => ∑ m ∈ Finset.Icc 1 N, ((r ^ m / (m : ℝ) : ℝ) : ℂ) * z ^ m) (1 : ℝ) := by
    have hcont_all : Continuous (fun r : ℝ => ∑ m ∈ Finset.Icc 1 N, ((r ^ m / (m : ℝ) : ℝ) : ℂ) * z ^ m) :=
      continuous_finsetSum _ (fun m _ =>
        (Complex.continuous_ofReal.comp ((continuous_pow m).div_const _)).mul continuous_const)
    exact hcont_all.continuousAt
  -- Pick r ∈ (0, 1) close enough to 1 that both finite-sum and log differences are < ε / 3
  have hnbhd1 : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ),
      dist (-Complex.log (1 - (r : ℂ) * z)) (-Complex.log (1 - z)) < ε / 3 := by
    have h := Metric.tendsto_nhds.mp hcont.tendsto (ε / 3) (by linarith)
    simpa only [Complex.ofReal_one, one_mul] using h
  have hnbhd2 : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ),
      dist (∑ m ∈ Finset.Icc 1 N, ((r ^ m / (m : ℝ) : ℝ) : ℂ) * z ^ m) (polylogPartial 1 z N) < ε / 3 := by
    have h := Metric.tendsto_nhds.mp hfin_cont.tendsto (ε / 3) (by linarith)
    have hat1 : ∑ m ∈ Finset.Icc 1 N, (((1 : ℝ) ^ m / (m : ℝ) : ℝ) : ℂ) * z ^ m = polylogPartial 1 z N := by
      unfold polylogPartial
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp [div_eq_mul_inv, mul_comm]
    rwa [hat1] at h
  have hnbhd := hnbhd1.and hnbhd2
  rw [Metric.eventually_nhds_iff] at hnbhd
  rcases hnbhd with ⟨δ, hδ, hδp⟩
  let r : ℝ := max (1 / 2) (1 - δ / 2)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
  have hrdist : dist r 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith), neg_sub]
    have : 1 - δ / 2 ≤ r := le_max_right _ _
    linarith
  obtain ⟨hd1, hd2⟩ := hδp hrdist
  -- For this r, tail from N+1 to ∞ has norm ≤ 2B / (N+1) < ε / 3
  have htail_lim : ‖-Complex.log (1 - (r : ℂ) * z) -
      ∑ m ∈ Finset.Icc 1 N, ((r ^ m / (m : ℝ) : ℝ) : ℂ) * z ^ m‖ ≤ 2 * B / ((N + 1 : ℕ) : ℝ) := by
    have ht := (hradial r hr0 hr1).sub
      (tendsto_const_nhds (x := ∑ m ∈ Finset.Icc (1 : ℕ) N, ((r ^ m / (m : ℝ) : ℝ) : ℂ) * z ^ m))
    have hle : ∀ᶠ M : ℕ in atTop,
        ‖(∑ m ∈ Finset.Icc (1 : ℕ) M, ((r ^ m / (m : ℝ) : ℝ) : ℂ) * z ^ m) -
         (∑ m ∈ Finset.Icc (1 : ℕ) N, ((r ^ m / (m : ℝ) : ℝ) : ℂ) * z ^ m)‖ ≤
          2 * B / ((N + 1 : ℕ) : ℝ) := by
      filter_upwards [eventually_ge_atTop N] with M hNM
      have hsplit : ∑ m ∈ Finset.Icc 1 M, ((r ^ m / (m : ℝ) : ℝ) : ℂ) * z ^ m =
          (∑ m ∈ Finset.Icc 1 N, ((r ^ m / (m : ℝ) : ℝ) : ℂ) * z ^ m) +
          (∑ m ∈ Finset.Icc (N + 1) M, ((r ^ m / (m : ℝ) : ℝ) : ℂ) * z ^ m) := by
        rw [← Finset.sum_union]
        · congr 1; ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hsplit, add_sub_cancel_left]
      exact htail r hr0.le hr1.le N M hNM
    exact le_of_tendsto ht.norm hle
  have hNbound : 2 * B / ((N + 1 : ℕ) : ℝ) < ε / 3 := by
    refine lt_of_le_of_lt ?_ hN₀
    have hle : ((N₀ + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hN 1
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle
  rw [dist_eq_norm] at hd1 hd2 ⊢
  calc ‖polylogPartial 1 z N - -Complex.log (1 - z)‖
      = ‖(polylogPartial 1 z N - ∑ m ∈ Finset.Icc 1 N, ((r ^ m / (m : ℝ) : ℝ) : ℂ) * z ^ m) +
         ((∑ m ∈ Finset.Icc 1 N, ((r ^ m / (m : ℝ) : ℝ) : ℂ) * z ^ m) - -Complex.log (1 - (r : ℂ) * z)) +
         (-Complex.log (1 - (r : ℂ) * z) - -Complex.log (1 - z))‖ := by congr 1; ring
    _ ≤ ‖polylogPartial 1 z N - ∑ m ∈ Finset.Icc 1 N, ((r ^ m / (m : ℝ) : ℝ) : ℂ) * z ^ m‖ +
        ‖(∑ m ∈ Finset.Icc 1 N, ((r ^ m / (m : ℝ) : ℝ) : ℂ) * z ^ m) - -Complex.log (1 - (r : ℂ) * z)‖ +
        ‖-Complex.log (1 - (r : ℂ) * z) - -Complex.log (1 - z)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by
      rw [norm_sub_rev] at hd2 htail_lim
      linarith
    _ = ε := by ring

/-- Exact evaluation `polylog 1 z = -Complex.log (1 - z)` for `‖z‖ = 1, z ≠ 1`. -/
theorem polylog_one_eq_neg_log {z : ℂ} (hz1 : ‖z‖ = 1) (hzne : z ≠ 1) :
    polylog 1 z = -Complex.log (1 - z) :=
  (tendsto_polylogPartial_one hz1 hzne).limUnder_eq

/-- For `‖z‖ ≤ 1` and `k ≥ 2`, `polylogPartial k z` converges absolutely to `∑' m, if m = 0 then 0 else z^m / m^k`. -/
theorem tendsto_polylogPartial_ge_two {z : ℂ} (hz : ‖z‖ ≤ 1) {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (polylogPartial k z) atTop
      (nhds (∑' m : ℕ, if m = 0 then (0 : ℂ) else z ^ m / (m : ℂ) ^ k)) := by
  have hsum : Summable (fun m : ℕ => if m = 0 then (0 : ℂ) else z ^ m / (m : ℂ) ^ k) := by
    have hp : Summable (fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ (2 : ℕ)) := by
      simp only [one_div]
      exact Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    refine Summable.of_norm_bounded (g := fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ (2 : ℕ)) hp (fun m => ?_)
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte, norm_div, norm_pow, Complex.norm_natCast]
      have hzp : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
      have hmp : ((m : ℝ) ^ 2) ≤ ((m : ℝ) ^ k) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
        exact pow_le_pow_right₀ hm1 hk
      have hpos2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      calc ‖z‖ ^ m / (m : ℝ) ^ k ≤ 1 / (m : ℝ) ^ k :=
            div_le_div_of_nonneg_right hzp (by positivity)
        _ ≤ 1 / (m : ℝ) ^ 2 := one_div_le_one_div_of_le hpos2 hmp
  have hts := hsum.hasSum.tendsto_sum_nat
  have heq : (fun R => ∑ m ∈ Finset.range (R + 1), if m = 0 then (0 : ℂ) else z ^ m / (m : ℂ) ^ k) =
      polylogPartial k z := by
    ext R
    unfold polylogPartial
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, add_zero]
    refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_range] at hn; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ h; omega
    · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro n _; simp
  rw [← heq]
  exact hts.comp (tendsto_add_atTop_nat 1)

/-- For `k ≥ 2`, `polylog k 1 = riemannZeta k`. -/
theorem polylog_one_arg_eq_zeta {k : ℕ} (hk : 2 ≤ k) :
    polylog k 1 = riemannZeta (k : ℂ) := by
  have ht := tendsto_polylogPartial_ge_two (z := (1 : ℂ)) (by simp) hk
  unfold polylog
  rw [ht.limUnder_eq]
  have h1lt : 1 < ((k : ℂ)).re := by simp; exact_mod_cast (by omega : 1 < k)
  rw [← LSeries_one_eq_riemannZeta h1lt, LSeries]
  congr 1
  ext m
  by_cases hm : m = 0
  · simp [hm, LSeries.term]
  · simp [hm, LSeries.term, Complex.cpow_natCast]

/-- Ordered partial-sum convergence of `dirichletLPartial χ 1` to `χ.LFunction 1` for `χ ≠ 1`. -/
theorem tendsto_dirichletLPartial_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχne : χ ≠ 1) :
    Tendsto (dirichletLPartial χ 1) atTop (nhds (χ.LFunction 1)) := by
  -- Step 1: Partial sums of χ are bounded by N since ∑_{x : ZMod N} χ x = 0
  have hsum0 : ∑ x : ZMod N, χ x = 0 := MulChar.sum_eq_zero_of_ne_one hχne
  have hB_bound : ∀ n : ℕ, ‖∑ j ∈ Finset.Icc 1 n, χ (j : ZMod N)‖ ≤ (N : ℝ) := by
    intro n
    have hblock : ∀ q : ℕ, ∑ j ∈ Finset.Icc 1 (q * N), χ (j : ZMod N) = 0 := by
      intro q
      induction q with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Icc 1 ((k + 1) * N) =
            Finset.Icc 1 (k * N) ∪ Finset.Icc (k * N + 1) ((k + 1) * N) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]
          have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
          have hmul : (k + 1) * N = k * N + N := by ring
          omega
        rw [hsplit, Finset.sum_union, ih, zero_add]
        · have hbij : ∑ j ∈ Finset.Icc (k * N + 1) ((k + 1) * N), χ (j : ZMod N) =
              ∑ x : ZMod N, χ x := by
            refine Finset.sum_bij (fun j _ => (j : ZMod N)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
            · intro a ha b hb hab
              simp only [Finset.mem_Icc] at ha hb
              have hmul : (k + 1) * N = k * N + N := by ring
              have hdvd : (N : ℤ) ∣ ((a : ℤ) - (b : ℤ)) :=
                (ZMod.intCast_eq_intCast_iff_dvd_sub (b : ℤ) (a : ℤ) N).mp (by push_cast; exact hab.symm)
              rcases hdvd with ⟨t, ht⟩
              have hlt1 : -(N : ℤ) < (a : ℤ) - (b : ℤ) := by omega
              have hlt2 : (a : ℤ) - (b : ℤ) < (N : ℤ) := by omega
              have ht0 : t = 0 := by nlinarith
              have habZ : (a : ℤ) = (b : ℤ) := by nlinarith
              exact_mod_cast habZ
            · intro x _
              have hxlt : x.val < N := ZMod.val_lt x
              have hmul : (k + 1) * N = k * N + N := by ring
              by_cases hx0 : x.val = 0
              · refine ⟨(k + 1) * N, Finset.mem_Icc.mpr ⟨by have := Nat.pos_of_ne_zero (NeZero.ne N); omega, le_rfl⟩, ?_⟩
                rw [Nat.cast_mul, ZMod.natCast_self, mul_zero, ← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]
              · refine ⟨k * N + x.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
                push_cast; rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
          rw [hbij, hsum0]
        · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    let q := n / N
    have hsplit : Finset.Icc 1 n = Finset.Icc 1 (q * N) ∪ Finset.Icc (q * N + 1) n := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]
      have hqn : q * N ≤ n := Nat.div_mul_le_self n N
      omega
    rw [hsplit, Finset.sum_union, hblock q, zero_add]
    · calc ‖∑ j ∈ Finset.Icc (q * N + 1) n, χ (j : ZMod N)‖
          ≤ ∑ j ∈ Finset.Icc (q * N + 1) n, ‖χ (j : ZMod N)‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.Icc (q * N + 1) n, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            by_cases hu : IsUnit (j : ZMod N)
            · rcases hu with ⟨u, hu⟩
              rw [← hu]
              have hpow : (χ u) ^ Fintype.card (ZMod N)ˣ = 1 := by
                rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
              have hnorm : ‖χ u‖ = 1 :=
                (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp
                  (by rw [← norm_pow, hpow, norm_one])
              exact hnorm.le
            · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num
        _ = ((Finset.Icc (q * N + 1) n).card : ℝ) := by simp
        _ ≤ (N : ℝ) := by
            have hcard : (Finset.Icc (q * N + 1) n).card ≤ N := by
              rw [Nat.card_Icc]
              have hlt : n < q * N + N := by
                have := Nat.lt_div_mul_add (a := n) (Nat.pos_of_ne_zero (NeZero.ne N))
                simpa [q] using this
              omega
            exact_mod_cast hcard
    · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  -- Step 2: Uniform tail bound for real `s ≥ 1`
  have htail : ∀ (s : ℝ), 1 ≤ s → ∀ (K M : ℕ), K ≤ M →
      ‖∑ m ∈ Finset.Icc (K + 1) M, (((m : ℝ) ^ (-s) : ℝ) : ℂ) * χ (m : ZMod N)‖ ≤
        2 * (N : ℝ) / ((K + 1 : ℕ) : ℝ) := by
    intro s hs K M hKM
    have hw_nn : ∀ m : ℕ, 0 ≤ (m : ℝ) ^ (-s) := fun m => Real.rpow_nonneg (Nat.cast_nonneg m) (-s)
    have hw_anti : ∀ m : ℕ, 1 ≤ m → ((m + 1 : ℕ) : ℝ) ^ (-s) ≤ (m : ℝ) ^ (-s) := by
      intro m hm
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      exact Real.rpow_le_rpow_of_nonpos hmpos hle (by linarith)
    have hbound := abel_partial_sum_bound (fun m => χ (m : ZMod N)) (fun m => (m : ℝ) ^ (-s))
      (N : ℝ) (Nat.cast_nonneg N) hB_bound hw_nn hw_anti hKM
    refine hbound.trans ?_
    have hK1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
    have hrpow : ((K + 1 : ℕ) : ℝ) ^ (-s) ≤ ((K + 1 : ℕ) : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
    rw [Real.rpow_neg_one] at hrpow
    calc 2 * (N : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-s)
        ≤ 2 * (N : ℝ) * ((K + 1 : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = 2 * (N : ℝ) / ((K + 1 : ℕ) : ℝ) := by ring
  -- Step 3: For real `s > 1`, `∑_{m=1}^M m^{-s} χ(m) → χ.LFunction s`
  have hreal_gt1 : ∀ s : ℝ, 1 < s →
      Tendsto (fun M : ℕ => ∑ m ∈ Finset.Icc 1 M, (((m : ℝ) ^ (-s) : ℝ) : ℂ) * χ (m : ZMod N))
        atTop (nhds (χ.LFunction (s : ℂ))) := by
    intro s hs
    have h1lt : 1 < (s : ℂ).re := by simpa using hs
    have hsum : LSeriesSummable (fun m => χ (m : ZMod N)) (s : ℂ) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ h1lt
    have hts := hsum.hasSum.tendsto_sum_nat
    have heq_lim : ∑' m : ℕ, LSeries.term (fun n => χ (n : ZMod N)) (s : ℂ) m = χ.LFunction (s : ℂ) := by
      rw [DirichletCharacter.LFunction_eq_LSeries χ h1lt, LSeries]
    rw [heq_lim] at hts
    have hfun : (fun M : ℕ => ∑ m ∈ Finset.Icc 1 M, (((m : ℝ) ^ (-s) : ℝ) : ℂ) * χ (m : ZMod N)) =
        (fun M : ℕ => ∑ m ∈ Finset.range (M + 1), LSeries.term (fun n => χ (n : ZMod N)) (s : ℂ) m) := by
      ext M
      rw [Finset.sum_range_succ']
      simp only [LSeries.term_zero, add_zero]
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
      · intro n hn; rw [Finset.mem_range] at hn; exact ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        rw [Finset.mem_Icc] at hm
        have hm0 : m ≠ 0 := by omega
        have hms : m - 1 + 1 = m := by omega
        rw [hms, LSeries.term_of_ne_zero hm0]
        have hcpow : ((m : ℂ) ^ (s : ℂ))⁻¹ = (((m : ℝ) ^ (-s) : ℝ) : ℂ) := by
          rw [← Complex.cpow_neg, Complex.ofReal_cpow (Nat.cast_nonneg m)]
          simp
        rw [div_eq_mul_inv, hcpow, mul_comm]
    rw [hfun]
    exact hts.comp (tendsto_add_atTop_nat 1)
  -- Step 4: Triangle inequality as `s → 1⁺` using continuity of `χ.LFunction` at `1`
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℕ, 2 * (N : ℝ) / ((K₀ + 1 : ℕ) : ℝ) < ε / 3 := by
    have hlim : Tendsto (fun K : ℕ => 2 * (N : ℝ) / ((K + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun K : ℕ => ((K + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.div_atTop h1
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨K₀, hK₀⟩ := hlim (ε / 3) (by linarith)
    refine ⟨K₀, ?_⟩
    have h := hK₀ K₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  refine ⟨K₀, fun K hK => ?_⟩
  have hdiff : DifferentiableAt ℂ (fun z => χ.LFunction z) ((1 : ℝ) : ℂ) := by
    change DifferentiableAt ℂ (ZMod.LFunction χ) ((1 : ℝ) : ℂ)
    rw [Complex.ofReal_one]
    exact ZMod.differentiableAt_LFunction χ 1 (Or.inr hsum0)
  have hcontL : ContinuousAt (fun s : ℝ => χ.LFunction (s : ℂ)) (1 : ℝ) :=
    hdiff.continuousAt.comp (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ)))
  have hcontFin : ContinuousAt
      (fun s : ℝ => ∑ m ∈ Finset.Icc 1 K, (((m : ℝ) ^ (-s) : ℝ) : ℂ) * χ (m : ZMod N)) (1 : ℝ) := by
    have hcont_all : Continuous
        (fun s : ℝ => ∑ m ∈ Finset.Icc 1 K, (((m : ℝ) ^ (-s) : ℝ) : ℂ) * χ (m : ZMod N)) := by
      refine continuous_finsetSum _ (fun m hm => ?_)
      have hm0 : (m : ℝ) ≠ 0 := by rw [Finset.mem_Icc] at hm; exact_mod_cast (by omega : m ≠ 0)
      have h1 : Continuous (fun s : ℝ => (m : ℝ) ^ (-s)) :=
        continuous_const.rpow continuous_neg (fun _ => Or.inl hm0)
      exact (Complex.continuous_ofReal.comp h1).mul continuous_const
    exact hcont_all.continuousAt
  have hnbhd1 : ∀ᶠ s : ℝ in 𝓝 (1 : ℝ), dist (χ.LFunction (s : ℂ)) (χ.LFunction 1) < ε / 3 := by
    have h := Metric.tendsto_nhds.mp hcontL.tendsto (ε / 3) (by linarith)
    simpa only [Complex.ofReal_one] using h
  have hnbhd2 : ∀ᶠ s : ℝ in 𝓝 (1 : ℝ),
      dist (∑ m ∈ Finset.Icc 1 K, (((m : ℝ) ^ (-s) : ℝ) : ℂ) * χ (m : ZMod N))
        (dirichletLPartial χ 1 K) < ε / 3 := by
    have h := Metric.tendsto_nhds.mp hcontFin.tendsto (ε / 3) (by linarith)
    have hat1 : ∑ m ∈ Finset.Icc 1 K, (((m : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) * χ (m : ZMod N) =
        dirichletLPartial χ 1 K := by
      unfold dirichletLPartial
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [Real.rpow_neg_one, pow_one, Complex.ofReal_inv, Complex.ofReal_natCast,
        div_eq_mul_inv, mul_comm]
    rwa [hat1] at h
  have hnbhd := hnbhd1.and hnbhd2
  rw [Metric.eventually_nhds_iff] at hnbhd
  rcases hnbhd with ⟨δ, hδ, hδp⟩
  let s : ℝ := 1 + δ / 2
  have hs_def : s = 1 + δ / 2 := rfl
  have hs1 : 1 < s := by linarith
  have hsdist : dist s 1 < δ := by
    rw [Real.dist_eq, show s - 1 = δ / 2 by linarith, abs_of_pos (by linarith)]
    linarith
  obtain ⟨hd1, hd2⟩ := hδp hsdist
  have htail_lim : ‖χ.LFunction (s : ℂ) -
      ∑ m ∈ Finset.Icc 1 K, (((m : ℝ) ^ (-s) : ℝ) : ℂ) * χ (m : ZMod N)‖ ≤
      2 * (N : ℝ) / ((K + 1 : ℕ) : ℝ) := by
    have ht := (hreal_gt1 s hs1).sub
      (tendsto_const_nhds (x := ∑ m ∈ Finset.Icc 1 K, (((m : ℝ) ^ (-s) : ℝ) : ℂ) * χ (m : ZMod N)))
    have hle : ∀ᶠ M : ℕ in atTop,
        ‖(∑ m ∈ Finset.Icc (1 : ℕ) M, (((m : ℝ) ^ (-s) : ℝ) : ℂ) * χ (m : ZMod N)) -
         (∑ m ∈ Finset.Icc (1 : ℕ) K, (((m : ℝ) ^ (-s) : ℝ) : ℂ) * χ (m : ZMod N))‖ ≤
          2 * (N : ℝ) / ((K + 1 : ℕ) : ℝ) := by
      filter_upwards [eventually_ge_atTop K] with M hKM
      have hsplit : ∑ m ∈ Finset.Icc 1 M, (((m : ℝ) ^ (-s) : ℝ) : ℂ) * χ (m : ZMod N) =
          (∑ m ∈ Finset.Icc 1 K, (((m : ℝ) ^ (-s) : ℝ) : ℂ) * χ (m : ZMod N)) +
          (∑ m ∈ Finset.Icc (K + 1) M, (((m : ℝ) ^ (-s) : ℝ) : ℂ) * χ (m : ZMod N)) := by
        rw [← Finset.sum_union]
        · congr 1; ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hsplit, add_sub_cancel_left]
      exact htail s hs1.le K M hKM
    exact le_of_tendsto ht.norm hle
  have hKbound : 2 * (N : ℝ) / ((K + 1 : ℕ) : ℝ) < ε / 3 := by
    refine lt_of_le_of_lt ?_ hK₀
    have hle : ((K₀ + 1 : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hK 1
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle
  rw [dist_eq_norm] at hd1 hd2 ⊢
  calc ‖dirichletLPartial χ 1 K - χ.LFunction 1‖
      = ‖(dirichletLPartial χ 1 K - ∑ m ∈ Finset.Icc 1 K, (((m : ℝ) ^ (-s) : ℝ) : ℂ) * χ (m : ZMod N)) +
         ((∑ m ∈ Finset.Icc 1 K, (((m : ℝ) ^ (-s) : ℝ) : ℂ) * χ (m : ZMod N)) - χ.LFunction (s : ℂ)) +
         (χ.LFunction (s : ℂ) - χ.LFunction 1)‖ := by congr 1; ring
    _ ≤ ‖dirichletLPartial χ 1 K - ∑ m ∈ Finset.Icc 1 K, (((m : ℝ) ^ (-s) : ℝ) : ℂ) * χ (m : ZMod N)‖ +
        ‖(∑ m ∈ Finset.Icc 1 K, (((m : ℝ) ^ (-s) : ℝ) : ℂ) * χ (m : ZMod N)) - χ.LFunction (s : ℂ)‖ +
        ‖χ.LFunction (s : ℂ) - χ.LFunction 1‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by
      rw [norm_sub_rev] at hd2 htail_lim
      linarith
    _ = ε := by ring

/-- Partial-sum convergence of `dirichletLPartial χ k` to `χ.LFunction k` for `k ≥ 2`. -/
theorem tendsto_dirichletLPartial_ge_two {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (dirichletLPartial χ k) atTop (nhds (χ.LFunction (k : ℂ))) := by
  have h1lt : 1 < ((k : ℂ)).re := by simp; exact_mod_cast (by omega : 1 < k)
  have hsum : LSeriesSummable (fun m => χ (m : ZMod N)) (k : ℂ) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ h1lt
  have hts := hsum.hasSum.tendsto_sum_nat
  have heq : ∑' m : ℕ, LSeries.term (fun n => χ (n : ZMod N)) (k : ℂ) m = χ.LFunction (k : ℂ) := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ h1lt, LSeries]
  rw [heq] at hts
  have hfun : dirichletLPartial χ k =
      (fun R => ∑ m ∈ Finset.range (R + 1), LSeries.term (fun n => χ (n : ZMod N)) (k : ℂ) m) := by
    ext R
    unfold dirichletLPartial
    rw [Finset.sum_range_succ']
    simp only [LSeries.term_zero, add_zero]
    refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
    · intro n hn; rw [Finset.mem_range] at hn; exact ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      rw [Finset.mem_Icc] at hm
      have hm0 : m ≠ 0 := by omega
      have hms : m - 1 + 1 = m := by omega
      rw [hms, LSeries.term_of_ne_zero hm0, Complex.cpow_natCast]
  rw [hfun]
  exact hts.comp (tendsto_add_atTop_nat 1)

/-! ## Proof of Lemma 3.1 (`lem:gauss-polylog`, Parts 1, 2, 3 — UNCONDITIONAL) -/

/-- **Lemma 3.1(1) (`lem:gauss-polylog`, UNCONDITIONAL):**
For `N = 1` (`χ = 1`, `k ≥ 2`), `τ(1̄) L(k, 1) = ζ(k) = Li_k(1)`. -/
theorem lemma_3_1_part1_proved (k : ℕ) (hk : 2 ≤ k) :
    gaussSumC (conjChar (1 : DirichletCharacter ℂ 1)) *
      (1 : DirichletCharacter ℂ 1).LFunction (k : ℂ) = riemannZeta (k : ℂ) ∧
    riemannZeta (k : ℂ) = polylog k 1 := by
  have htau : gaussSumC (conjChar (1 : DirichletCharacter ℂ 1)) = 1 := by
    unfold gaussSumC conjChar
    have huniq : (Finset.univ : Finset (ZMod 1)ˣ) = {1} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim u 1
    rw [huniq, Finset.sum_singleton]
    have hv0 : ((1 : (ZMod 1)ˣ).val).val = 0 := by
      have : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
      simp [this]
    rw [hv0, pow_zero, mul_one, inv_one, Units.val_one]
    exact MulChar.one_apply isUnit_one
  have hL : (1 : DirichletCharacter ℂ 1).LFunction (k : ℂ) = riemannZeta (k : ℂ) := by
    rw [DirichletCharacter.LFunction, ZMod.LFunction_modOne_eq,
      show (0 : ZMod 1) = 1 from Subsingleton.elim _ _, MulChar.one_apply isUnit_one, one_mul]
  exact ⟨by rw [htau, one_mul, hL], (polylog_one_arg_eq_zeta hk).symm⟩

/-- **Lemma 3.1(2) (`lem:gauss-polylog`, UNCONDITIONAL):**
For every primitive `χ` of conductor `N ≥ 2` and `k ≥ 1`,
`τ(χ̄) L(k, χ) = ∑_{a ∈ (ℤ/Nℤ)ˣ} χ̄(a) Li_k(ζ_N^a)`. -/
theorem lemma_3_1_part2_proved
    {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (k : ℕ) (hk : 1 ≤ k) :
    gaussSumC (conjChar χ) * χ.LFunction (k : ℂ) =
      ∑ a : (ZMod N)ˣ, (conjChar χ) a * polylog k ((zetaN N) ^ a.val.val) := by
  -- Finite partial-sum identity for every R : ℕ
  have hpartial : ∀ R : ℕ,
      gaussSumC (conjChar χ) * dirichletLPartial χ k R =
        ∑ a : (ZMod N)ˣ, (conjChar χ) a * polylogPartial k ((zetaN N) ^ a.val.val) R := by
    intro R
    unfold dirichletLPartial polylogPartial
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have horth := gaussSumC_orthogonality hχ m
    calc gaussSumC (conjChar χ) * (χ (m : ZMod N) / (m : ℂ) ^ k)
        = (gaussSumC (conjChar χ) * χ (m : ZMod N)) / (m : ℂ) ^ k := by ring
      _ = (∑ a : (ZMod N)ˣ, (conjChar χ) a * (zetaN N) ^ (a.val.val * m)) / (m : ℂ) ^ k := by
          rw [horth]
      _ = ∑ a : (ZMod N)ˣ, (conjChar χ) a * (((zetaN N) ^ a.val.val) ^ m / (m : ℂ) ^ k) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [← pow_mul]
          ring
  have hχne : χ ≠ 1 := by
    intro h1
    have hc : χ.conductor = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
    have : N = 1 := hχ.symm.trans hc
    omega
  have hLHS : Tendsto (fun R => gaussSumC (conjChar χ) * dirichletLPartial χ k R)
      atTop (nhds (gaussSumC (conjChar χ) * χ.LFunction (k : ℂ))) := by
    refine tendsto_const_nhds.mul ?_
    by_cases hk1 : k = 1
    · subst hk1; simpa using tendsto_dirichletLPartial_one hχne
    · exact tendsto_dirichletLPartial_ge_two χ (by omega)
  have hRHS : Tendsto
      (fun R => ∑ a : (ZMod N)ˣ, (conjChar χ) a * polylogPartial k ((zetaN N) ^ a.val.val) R)
      atTop (nhds (∑ a : (ZMod N)ˣ, (conjChar χ) a * polylog k ((zetaN N) ^ a.val.val))) := by
    refine tendsto_finsetSum _ (fun a _ => tendsto_const_nhds.mul ?_)
    have hnorm : ‖(zetaN N) ^ a.val.val‖ = 1 := by rw [norm_pow, norm_zetaN, one_pow]
    by_cases hk1 : k = 1
    · subst hk1
      have hne := zetaN_pow_unit_ne_one hN a
      rw [polylog_one_eq_neg_log hnorm hne]
      exact tendsto_polylogPartial_one hnorm hne
    · have ht := tendsto_polylogPartial_ge_two (k := k) (z := (zetaN N) ^ a.val.val) hnorm.le (by omega)
      unfold polylog
      rwa [ht.limUnder_eq]
  have hfun : (fun R => gaussSumC (conjChar χ) * dirichletLPartial χ k R) =
      (fun R => ∑ a : (ZMod N)ˣ, (conjChar χ) a * polylogPartial k ((zetaN N) ^ a.val.val) R) :=
    funext hpartial
  rw [hfun] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

/-- **Lemma 3.1(3) (`lem:gauss-polylog`, UNCONDITIONAL):**
Whenever `χ` is primitive of conductor `N ≥ 2` and `χ(-1) = (-1)^{k-1}` (`k ≥ 1`),
`τ(χ̄) L(k, χ) = ½ ∑_{a ∈ (ℤ/Nℤ)ˣ} χ̄(a) (Li_k(ζ_N^a) + (-1)^{k-1} Li_k(ζ_N^{-a}))`. -/
theorem lemma_3_1_part3_proved
    {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)
    (k : ℕ) (hk : 1 ≤ k) (hpar : χ (-1) = (-1 : ℂ) ^ (k - 1)) :
    gaussSumC (conjChar χ) * χ.LFunction (k : ℂ) =
      (1 / 2 : ℂ) * ∑ a : (ZMod N)ˣ,
        (conjChar χ) a *
          (polylog k ((zetaN N) ^ a.val.val) +
            (-1 : ℂ) ^ (k - 1) * polylog k ((zetaN N) ^ ((-a : (ZMod N)ˣ).val.val))) := by
  have h2 := lemma_3_1_part2_proved hN χ hχ k hk
  have hpar_conj : (conjChar χ) (-1 : (ZMod N)ˣ) = (-1 : ℂ) ^ (k - 1) := by
    rw [conjChar_apply]
    have hneg1 : ((-1 : (ZMod N)ˣ) : ZMod N) = -1 := Units.val_neg 1
    rw [hneg1, hpar]
    simp
  have hneg : ∑ a : (ZMod N)ˣ, (conjChar χ) a * polylog k ((zetaN N) ^ a.val.val) =
      ∑ a : (ZMod N)ˣ, (conjChar χ) a *
        ((-1 : ℂ) ^ (k - 1) * polylog k ((zetaN N) ^ ((-a : (ZMod N)ˣ).val.val))) := by
    calc ∑ a : (ZMod N)ˣ, (conjChar χ) a * polylog k ((zetaN N) ^ a.val.val)
        = ∑ a : (ZMod N)ˣ, (conjChar χ) ((-a : (ZMod N)ˣ) : ZMod N) *
            polylog k ((zetaN N) ^ ((-a : (ZMod N)ˣ).val.val)) := by
          refine Fintype.sum_equiv (Equiv.neg (ZMod N)ˣ) _ _ (fun a => ?_)
          simp only [Equiv.neg_apply, neg_neg]
      _ = ∑ a : (ZMod N)ˣ, (conjChar χ) a *
            ((-1 : ℂ) ^ (k - 1) * polylog k ((zetaN N) ^ ((-a : (ZMod N)ˣ).val.val))) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          have hmul : (conjChar χ) ((-a : (ZMod N)ˣ) : ZMod N) =
              (conjChar χ) (-1 : (ZMod N)ˣ) * (conjChar χ) a := by
            have h1 : ((-a : (ZMod N)ˣ) : ZMod N) = ((-1 : (ZMod N)ˣ) : ZMod N) * (a : ZMod N) := by
              simp
            rw [h1, map_mul]
          rw [hmul, hpar_conj]
          ring
  calc gaussSumC (conjChar χ) * χ.LFunction (k : ℂ)
      = (1 / 2 : ℂ) * ((∑ a : (ZMod N)ˣ, (conjChar χ) a * polylog k ((zetaN N) ^ a.val.val)) +
          (∑ a : (ZMod N)ˣ, (conjChar χ) a *
            ((-1 : ℂ) ^ (k - 1) * polylog k ((zetaN N) ^ ((-a : (ZMod N)ˣ).val.val))))) := by
        rw [← hneg, ← h2]; ring
    _ = (1 / 2 : ℂ) * ∑ a : (ZMod N)ˣ,
          (conjChar χ) a *
            (polylog k ((zetaN N) ^ a.val.val) +
              (-1 : ℂ) ^ (k - 1) * polylog k ((zetaN N) ^ ((-a : (ZMod N)ˣ).val.val))) := by
        rw [← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl (fun a _ => by ring)

/-! ## Catalan's Character `chiNeg4`, `catalanG = L(2, χ_{-4})`, and `L(k, χ̄) = conj L(k, χ)` -/

/-- `chiNeg4` evaluates to `1` at `1`, `-1` at `3`, and `0` at `0, 2`. -/
theorem chiNeg4_eval (n : ℕ) :
    chiNeg4 (n : ZMod 4) =
      if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0 := by
  have hmod : (n : ZMod 4) = ((n % 4 : ℕ) : ZMod 4) := by
    rw [← ZMod.natCast_mod]
  rw [hmod]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  interval_cases h : n % 4
  · simp only [Nat.cast_zero, zero_ne_one, ↓reduceIte, OfNat.zero_ne_ofNat]
    have hnu : ¬IsUnit (0 : ZMod 4) := by
      rintro ⟨u, hu⟩
      have h01 : (0 : ZMod 4) = 1 := by
        calc (0 : ZMod 4) = (u : ZMod 4) * ((u⁻¹ : (ZMod 4)ˣ) : ZMod 4) := by rw [hu, zero_mul]
          _ = 1 := u.mul_inv
      exact absurd h01 (by decide)
    exact MulChar.map_nonunit chiNeg4 hnu
  · simp only [Nat.cast_one, ↓reduceIte]
    exact map_one chiNeg4
  · simp only [Nat.cast_ofNat, OfNat.ofNat_ne_one, ↓reduceIte]
    have hnu : ¬IsUnit ((2 : ℕ) : ZMod 4) := by
      rw [ZMod.isUnit_iff_coprime]; decide
    exact MulChar.map_nonunit chiNeg4 (by simpa using hnu)
  · simp only [Nat.cast_ofNat, OfNat.ofNat_ne_one, ↓reduceIte]
    let u3 : (ZMod 4)ˣ := Units.mkOfMulEqOne (3 : ZMod 4) 3 (by decide)
    have h3eq : (3 : ZMod 4) = (u3 : ZMod 4) := rfl
    rw [h3eq]
    have h31 : (u3 : ZMod 4) ≠ 1 := by decide
    have hspec : ((u3.isUnit).unit : ZMod 4) = (u3 : ZMod 4) := u3.isUnit.unit_spec
    simp only [chiNeg4, MulChar.ofUnitHom, MulChar.coe_mk, u3.isUnit, ↓reduceDIte, MonoidHom.coe_mk,
      OneHom.coe_mk, hspec, h31, ↓reduceIte, Units.val_neg, Units.val_one]

/-- `chiNeg4` is primitive of conductor `4`. -/
theorem chiNeg4_isPrimitive : chiNeg4.IsPrimitive := by
  unfold DirichletCharacter.IsPrimitive
  have hdvd : chiNeg4.conductor ∣ 4 := chiNeg4.conductor_dvd_level
  have hne0 : chiNeg4.conductor ≠ 0 := chiNeg4.conductor_ne_zero
  have hle : chiNeg4.conductor ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hne1 : chiNeg4.conductor ≠ 1 := by
    intro h1
    have hone : chiNeg4 = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1
    have h3 := congrFun (congrArg DFunLike.coe hone) (3 : ZMod 4)
    have h3eval := chiNeg4_eval 3
    have h3u : IsUnit (3 : ZMod 4) := (ZMod.isUnit_iff_coprime 3 4).mpr (by decide)
    simp only [Nat.cast_ofNat, Nat.reduceMod, OfNat.ofNat_ne_one, ↓reduceIte] at h3eval
    rw [h3eval, MulChar.one_apply h3u] at h3
    norm_num at h3
  have hne2 : chiNeg4.conductor ≠ 2 := by
    intro h2
    have hft : chiNeg4.FactorsThrough 2 := h2 ▸ chiNeg4.factorsThrough_conductor
    have h3u : IsUnit (3 : ZMod 4) := (ZMod.isUnit_iff_coprime 3 4).mpr (by decide)
    have hker : h3u.unit ∈ (ZMod.unitsMap (by norm_num : 2 ∣ 4)).ker := by
      rw [MonoidHom.mem_ker]
      apply Units.ext
      simp only [ZMod.unitsMap_def, Units.coe_map, Units.val_one, MonoidHom.coe_ofClass, h3u.unit_spec]
      decide
    have hval := (DirichletCharacter.factorsThrough_iff_ker_unitsMap (by norm_num : 2 ∣ 4)).mp hft hker
    rw [MonoidHom.mem_ker] at hval
    have hval' : chiNeg4 (h3u.unit : ZMod 4) = 1 := by
      have := congrArg Units.val hval
      simpa [MulChar.toUnitHom_eq] using this
    have h3eval := chiNeg4_eval 3
    simp only [Nat.cast_ofNat, Nat.reduceMod, OfNat.ofNat_ne_one, ↓reduceIte] at h3eval
    rw [h3u.unit_spec, h3eval] at hval'
    norm_num at hval'
  interval_cases hc : chiNeg4.conductor <;> simp_all

/-- `chiNeg4 (-1) = -1 = (-1)^{2-1}`, so `(2, 4, chiNeg4)` is a `NonCriticalPair`. -/
theorem chiNeg4_nonCritical : NonCriticalPair 2 chiNeg4 := by
  refine ⟨by norm_num, chiNeg4_isPrimitive, by omega, ?_⟩
  have hneg1 : (-1 : ZMod 4) = ((3 : ℕ) : ZMod 4) := by decide
  rw [hneg1, chiNeg4_eval 3]
  norm_num

/-- Catalan's constant equals `chiNeg4.LFunction 2`. -/
theorem catalanG_eq_LFunction : catalanG = chiNeg4.LFunction 2 := by
  have h1lt : 1 < (2 : ℂ).re := by norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries chiNeg4 h1lt, LSeries, catalanG]
  have hsumL : LSeriesSummable (fun n => chiNeg4 (n : ZMod 4)) 2 :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re chiNeg4 h1lt
  have hsumG : Summable (fun n : ℕ => (-1 : ℂ) ^ n / ((2 * n + 1 : ℂ) ^ 2)) := by
    have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    have hp : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) ^ (2 : ℕ))) := by
      have h1 := (summable_nat_add_iff 1).mpr h0
      refine h1.congr (fun n => ?_)
      simp only [one_div, Nat.cast_add, Nat.cast_one]
    refine Summable.of_norm_bounded (g := fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) ^ (2 : ℕ))) hp (fun n => ?_)
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow]
    have hge : (n + 1 : ℝ) ≤ ‖(2 * (n : ℂ) + 1)‖ := by
      have hre : (2 * (n : ℂ) + 1) = ((2 * n + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hre, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hsq : (n + 1 : ℝ) ^ 2 ≤ ‖(2 * (n : ℂ) + 1)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge 2
    exact one_div_le_one_div_of_le (by positivity) hsq
  -- Compare partial sums on `2 * M` vs `M`
  have hlimG := hsumG.hasSum.tendsto_sum_nat
  have hlimL := hsumL.hasSum.tendsto_sum_nat
  have heq_sub : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, (-1 : ℂ) ^ n / ((2 * n + 1 : ℂ) ^ 2) =
      ∑ m ∈ Finset.range (2 * M), LSeries.term (fun k => chiNeg4 (k : ZMod 4)) 2 m := by
    intro M
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have heven : LSeries.term (fun j => chiNeg4 (j : ZMod 4)) 2 (2 * k) = 0 := by
        by_cases hk0 : k = 0
        · simp [hk0]
        · rw [LSeries.term_of_ne_zero (by omega), chiNeg4_eval]
          have hmod : (2 * k) % 4 = 0 ∨ (2 * k) % 4 = 2 := by omega
          rcases hmod with h | h <;> simp [h]
      have hodd : LSeries.term (fun j => chiNeg4 (j : ZMod 4)) 2 (2 * k + 1) =
          (-1 : ℂ) ^ k / ((2 * (k : ℂ) + 1) ^ 2) := by
        rw [LSeries.term_of_ne_zero (by omega), chiNeg4_eval]
        have hcpow : ((2 * k + 1 : ℕ) : ℂ) ^ (2 : ℂ) = ((2 * (k : ℂ) + 1) ^ 2) := by
          rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
        rw [hcpow]
        by_cases hpar : k % 2 = 0
        · have hmod : (2 * k + 1) % 4 = 1 := by omega
          have hevk : Even k := Nat.even_iff.mpr hpar
          simp [hmod, hevk.neg_one_pow]
        · have hmod : (2 * k + 1) % 4 = 3 := by omega
          have hoddk : Odd k := Nat.odd_iff.mpr (by omega)
          simp [hmod, hoddk.neg_one_pow]
      rw [heven, hodd, add_zero]
  have hsub_lim : Tendsto (fun M => ∑ m ∈ Finset.range (2 * M),
      LSeries.term (fun k => chiNeg4 (k : ZMod 4)) 2 m) atTop
      (nhds (∑' m : ℕ, LSeries.term (fun k => chiNeg4 (k : ZMod 4)) 2 m)) :=
    hlimL.comp (tendsto_atTop_atTop_of_monotone (fun a b h => by omega) (fun b => ⟨b, by omega⟩))
  have hfun : (fun M => ∑ n ∈ Finset.range M, (-1 : ℂ) ^ n / ((2 * n + 1 : ℂ) ^ 2)) =
      (fun M => ∑ m ∈ Finset.range (2 * M), LSeries.term (fun k => chiNeg4 (k : ZMod 4)) 2 m) :=
    funext heq_sub
  rw [hfun] at hlimG
  exact tendsto_nhds_unique hlimG hsub_lim

/-- For any non-critical pair `(k, χ)`, `L(k, χ̄) = starRingEnd ℂ (L(k, χ))`. -/
theorem LFunction_conjChar_eq_conj
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (k : ℕ)
    (hnc : NonCriticalPair k χ) :
    (conjChar χ).LFunction (k : ℂ) = starRingEnd ℂ (χ.LFunction (k : ℂ)) := by
  by_cases hN1 : N = 1
  · subst hN1
    have hχ1 : χ = 1 := Subsingleton.elim χ 1
    subst hχ1
    have hk2 : 2 ≤ k := by rcases hnc with ⟨hk1, _, hne, _⟩; omega
    have h1 := (lemma_3_1_part1_proved k hk2).1
    have hc1 : conjChar (1 : DirichletCharacter ℂ 1) = 1 := inv_one
    rw [hc1, DirichletCharacter.LFunction, ZMod.LFunction_modOne_eq,
      show (0 : ZMod 1) = 1 from Subsingleton.elim _ _, MulChar.one_apply isUnit_one, one_mul]
    have h1lt : 1 < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have him := riemannZeta_im_eq_zero_of_one_lt h1lt
    have him' : (riemannZeta (k : ℂ)).im = 0 := by simpa using him
    exact Complex.ext (by simp) (by simp [him'])
  · have hχne : χ ≠ 1 := by
      intro h1
      have hc := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
      exact hN1 (hnc.2.1.symm.trans hc)
    have hconjne : conjChar χ ≠ 1 := by
      intro h1
      have : χ = 1 := by rw [← inv_inv χ]; change (conjChar χ)⁻¹ = 1; rw [h1, inv_one]
      exact hχne this
    have hk1le : 1 ≤ k := hnc.1
    have ht1 : Tendsto (dirichletLPartial χ k) atTop (nhds (χ.LFunction (k : ℂ))) := by
      by_cases hk1 : k = 1
      · subst hk1; simpa using tendsto_dirichletLPartial_one hχne
      · exact tendsto_dirichletLPartial_ge_two χ (by omega)
    have ht2 : Tendsto (dirichletLPartial (conjChar χ) k) atTop
        (nhds ((conjChar χ).LFunction (k : ℂ))) := by
      by_cases hk1 : k = 1
      · subst hk1; simpa using tendsto_dirichletLPartial_one hconjne
      · exact tendsto_dirichletLPartial_ge_two (conjChar χ) (by omega)
    have ht1_conj : Tendsto (fun R => starRingEnd ℂ (dirichletLPartial χ k R)) atTop
        (nhds (starRingEnd ℂ (χ.LFunction (k : ℂ)))) :=
      Complex.continuous_conj.continuousAt.tendsto.comp ht1
    have hfun : dirichletLPartial (conjChar χ) k =
        fun R => starRingEnd ℂ (dirichletLPartial χ k R) := by
      ext R
      unfold dirichletLPartial
      rw [map_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [map_div₀, map_pow, Complex.conj_natCast, conjChar_apply]
    rw [hfun] at ht2
    exact tendsto_nhds_unique ht2 ht1_conj

/-- Conjugate of `polylog k (ζ_N^a)` equals `polylog k (ζ_N^{-a})` for `N ≥ 2` and `k ≥ 1`. -/
theorem conj_polylog_zetaN {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (k : ℕ) (hk : 1 ≤ k) (a : (ZMod N)ˣ) :
    starRingEnd ℂ (polylog k ((zetaN N) ^ a.val.val)) =
      polylog k ((zetaN N) ^ ((-a : (ZMod N)ˣ).val.val)) := by
  have hnorm1 : ‖(zetaN N) ^ a.val.val‖ = 1 := by rw [norm_pow, norm_zetaN, one_pow]
  have hnorm2 : ‖(zetaN N) ^ ((-a : (ZMod N)ˣ).val.val)‖ = 1 := by rw [norm_pow, norm_zetaN, one_pow]
  have ht1 : Tendsto (polylogPartial k ((zetaN N) ^ a.val.val)) atTop
      (nhds (polylog k ((zetaN N) ^ a.val.val))) := by
    by_cases hk1 : k = 1
    · subst hk1
      rw [polylog_one_eq_neg_log hnorm1 (zetaN_pow_unit_ne_one hN a)]
      exact tendsto_polylogPartial_one hnorm1 (zetaN_pow_unit_ne_one hN a)
    · have ht := tendsto_polylogPartial_ge_two (k := k) (z := (zetaN N) ^ a.val.val) hnorm1.le (by omega)
      unfold polylog
      rwa [ht.limUnder_eq]
  have ht2 : Tendsto (polylogPartial k ((zetaN N) ^ ((-a : (ZMod N)ˣ).val.val))) atTop
      (nhds (polylog k ((zetaN N) ^ ((-a : (ZMod N)ˣ).val.val)))) := by
    by_cases hk1 : k = 1
    · subst hk1
      rw [polylog_one_eq_neg_log hnorm2 (zetaN_pow_unit_ne_one hN (-a))]
      exact tendsto_polylogPartial_one hnorm2 (zetaN_pow_unit_ne_one hN (-a))
    · have ht := tendsto_polylogPartial_ge_two (k := k)
        (z := (zetaN N) ^ ((-a : (ZMod N)ˣ).val.val)) hnorm2.le (by omega)
      unfold polylog
      rwa [ht.limUnder_eq]
  have ht1c : Tendsto (fun R => starRingEnd ℂ (polylogPartial k ((zetaN N) ^ a.val.val) R)) atTop
      (nhds (starRingEnd ℂ (polylog k ((zetaN N) ^ a.val.val)))) :=
    Complex.continuous_conj.continuousAt.tendsto.comp ht1
  have hfun : (fun R => starRingEnd ℂ (polylogPartial k ((zetaN N) ^ a.val.val) R)) =
      polylogPartial k ((zetaN N) ^ ((-a : (ZMod N)ˣ).val.val)) := by
    ext R
    unfold polylogPartial
    rw [map_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [map_div₀, map_pow, ← zetaN_pow_neg_unit, map_pow, Complex.conj_natCast]
  rw [hfun] at ht1c
  exact tendsto_nhds_unique ht1c ht2

end CatalanTranscendence.Proofs

