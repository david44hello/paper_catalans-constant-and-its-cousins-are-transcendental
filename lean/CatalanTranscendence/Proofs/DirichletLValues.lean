/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import CatalanTranscendence.Defs.Core
public import CatalanTranscendence.Proofs.PrimitiveAlgebra
public import CatalanTranscendence.Proofs.DirichletGaussPolylog
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Section 3(b): Galois Eigenspace Nonvanishing (Lemma 3.2) and Theorem 1.1

Pure-Mathlib proofs of:
- **Lemma 3.2 (`lem:galois-nonvanishing`)**: `lemma_3_2_galois_nonvanishing_proved`
  (Cases 1, 2, 3: conductor 1 odd `k ≥ 3`, weight 1 even `χ ≠ 1`, higher weight `k ≥ 2, N ≥ 3`).
- Inflation distinctness of primitive Dirichlet characters into `(ℤ/Dℤ)ˣ`, character-eigenspace
  linear independence (including trivial eigenspace unioned with nontrivial eigenspaces), and
  unique-prime-factorization linear independence of prime Kummer classes in `ℚ̄ ⊗_ℚ V_1(ℚ)`.
- **Theorem 1.1 (`thm:dirichlet`)**: `thm_1_1_dirichlet_independence_proved`.
- **Theorem 1.1(1)**: `thm_1_1_part1_catalan_proved` (Catalan's constant `G = L(2, χ_{-4})`).
- **Theorem 1.1(2)**: `thm_1_1_part2_conjugate_pairs_proved` (`(L(k, χ), L(k, χ̄))` and
  `(Re L(k, χ), Im L(k, χ))` over `ℚ̄(π)`).
-/

@[expose] public section
noncomputable section

namespace CatalanTranscendence.Proofs

open scoped TensorProduct
open Complex Finset CatalanTranscendence

/-! ## Basic Period & Parity Helpers -/

/-- `T_const ^ k + (-1)^(k-1) * conj(T_const ^ k) = 0` for every `k ≥ 1`. -/
theorem T_const_pow_parity_cancel {k : ℕ} (hk : 1 ≤ k) :
    T_const ^ k + (-1 : ℂ) ^ (k - 1) * starRingEnd ℂ (T_const ^ k) = 0 := by
  have hconjT : starRingEnd ℂ T_const = -T_const := by
    unfold T_const
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [map_pow, hconjT, neg_eq_neg_one_mul T_const, mul_pow, ← mul_assoc, ← pow_add]
  have hodd : Odd (k - 1 + k) := ⟨k - 1, by omega⟩
  rw [hodd.neg_one_pow]
  ring

/-- For odd `k`, `Re(T_const ^ k) = 0`. -/
theorem T_const_pow_re_eq_zero_of_odd {k : ℕ} (hodd : Odd k) :
    (T_const ^ k).re = 0 := by
  have hk1 : 1 ≤ k := by rcases hodd with ⟨m, rfl⟩; omega
  have hcancel := T_const_pow_parity_cancel hk1
  have heven : Even (k - 1) := by rcases hodd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
  rw [heven.neg_one_pow, one_mul] at hcancel
  have hre := congrArg Complex.re hcancel
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre
  linarith

/-- `ModTkQ k z w → ModTkQbar k z w`. -/
theorem modTkQ_toQbar {k : ℕ} {z w : ℂ} (h : ModTkQ k z w) : ModTkQbar k z w := by
  rcases h with ⟨q, hq⟩
  exact ⟨⟨(q : ℂ), Qbar.algebraMap_mem q⟩, hq⟩

/-- Transitivity of `ModTkQbar`. -/
theorem modTkQbar_trans {k : ℕ} {x y z : ℂ} (h1 : ModTkQbar k x y) (h2 : ModTkQbar k y z) :
    ModTkQbar k x z := by
  rcases h1 with ⟨c1, hc1⟩
  rcases h2 with ⟨c2, hc2⟩
  refine ⟨c1 + c2, ?_⟩
  change x - z = ((c1 : ℂ) + (c2 : ℂ)) * T_const ^ k
  calc x - z = (x - y) + (y - z) := by ring
    _ = (c1 : ℂ) * T_const ^ k + (c2 : ℂ) * T_const ^ k := by rw [hc1, hc2]
    _ = ((c1 : ℂ) + (c2 : ℂ)) * T_const ^ k := by ring

/-- Scaling of `ModTkQbar` by an element of `Qbar`. -/
theorem modTkQbar_mul_left {k : ℕ} {z w : ℂ} (c : Qbar) (h : ModTkQbar k z w) :
    ModTkQbar k ((c : ℂ) * z) ((c : ℂ) * w) := by
  rcases h with ⟨d, hd⟩
  refine ⟨c * d, ?_⟩
  change (c : ℂ) * z - (c : ℂ) * w = ((c : ℂ) * (d : ℂ)) * T_const ^ k
  calc (c : ℂ) * z - (c : ℂ) * w = (c : ℂ) * (z - w) := by ring
    _ = (c : ℂ) * ((d : ℂ) * T_const ^ k) := by rw [hd]
    _ = ((c : ℂ) * (d : ℂ)) * T_const ^ k := by ring

/-- Finite sum preserves `ModTkQbar`. -/
theorem modTkQbar_sum {k : ℕ} {α : Type*} (s : Finset α) (f g : α → ℂ)
    (h : ∀ a ∈ s, ModTkQbar k (f a) (g a)) :
    ModTkQbar k (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rcases h a (Finset.mem_insert_self a s) with ⟨c1, hc1⟩
    rcases ih (fun b hb => h b (Finset.mem_insert_of_mem hb)) with ⟨c2, hc2⟩
    refine ⟨c1 + c2, ?_⟩
    change (f a + ∑ x ∈ s, f x) - (g a + ∑ x ∈ s, g x) = ((c1 : ℂ) + (c2 : ℂ)) * T_const ^ k
    calc (f a + ∑ x ∈ s, f x) - (g a + ∑ x ∈ s, g x)
        = (f a - g a) + (∑ x ∈ s, f x - ∑ x ∈ s, g x) := by ring
      _ = (c1 : ℂ) * T_const ^ k + (c2 : ℂ) * T_const ^ k := by rw [hc1, hc2]
      _ = ((c1 : ℂ) + (c2 : ℂ)) * T_const ^ k := by ring

/-- Negation preserves `ModTkQbar`. -/
theorem modTkQbar_neg {k : ℕ} {z w : ℂ} (h : ModTkQbar k z w) : ModTkQbar k (-z) (-w) := by
  rcases h with ⟨c, hc⟩
  refine ⟨-c, ?_⟩
  change -z - -w = (-(c : ℂ)) * T_const ^ k
  calc -z - -w = -(z - w) := by ring
    _ = -((c : ℂ) * T_const ^ k) := by rw [hc]
    _ = (-(c : ℂ)) * T_const ^ k := by ring

/-- Symmetry of `ModTkQbar`. -/
theorem modTkQbar_symm {k : ℕ} {z w : ℂ} (h : ModTkQbar k z w) : ModTkQbar k w z := by
  rcases h with ⟨c, hc⟩
  refine ⟨-c, ?_⟩
  change w - z = (-(c : ℂ)) * T_const ^ k
  calc w - z = -(z - w) := by ring
    _ = -((c : ℂ) * T_const ^ k) := by rw [hc]
    _ = (-(c : ℂ)) * T_const ^ k := by ring

/-- `dirCharToQbar (conjChar χ) (a * b⁻¹) = dirCharToQbar χ b * dirCharToQbar (conjChar χ) a`. -/
private lemma dirCharToQbar_conj_mul_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (a b : (ZMod N)ˣ) :
    dirCharToQbar (conjChar χ) (a * b⁻¹) = dirCharToQbar χ b * dirCharToQbar (conjChar χ) a := by
  apply Subtype.ext
  change (conjChar χ) ((a * b⁻¹ : (ZMod N)ˣ) : ZMod N) = χ b * (conjChar χ) a
  rw [Units.val_mul, map_mul, mul_comm]
  congr 1
  change (χ⁻¹) ((b⁻¹ : (ZMod N)ˣ) : ZMod N) = χ b
  rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv]
  have hmul : χ b * χ (b⁻¹ : (ZMod N)ˣ) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  exact (eq_inv_of_mul_eq_one_left hmul).symm

/-- No primitive Dirichlet character has conductor `2`. -/
theorem not_isPrimitive_mod_two (χ : DirichletCharacter ℂ 2) : ¬χ.IsPrimitive := by
  intro hprim
  have huniq : ∀ u : (ZMod 2)ˣ, u = 1 := fun u => by
    have hlt : u.val.val < 2 := ZMod.val_lt u.val
    have hcop : Nat.Coprime u.val.val 2 := (ZMod.isUnit_iff_coprime u.val.val 2).mp (by simpa using u.isUnit)
    interval_cases h : u.val.val
    · exfalso; norm_num at hcop
    · apply Units.ext; rw [← ZMod.natCast_zmod_val u.val, h]; simp
  have hone : χ = 1 := by
    apply MulChar.ext
    intro u
    rw [huniq u, Units.val_one, map_one, MulChar.one_apply isUnit_one]
  have hc : χ.conductor = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp hone
  have : (2 : ℕ) = 1 := hprim.symm.trans hc
  omega

/-- Cyclotomic Galois action `sigmaCyc N b` sends `ζ_N^a` to `ζ_N^(a*b)`. -/
private lemma sigmaCyc_zetaN_pow {E : MotivicExtSystem} (hD : DirichletMotivicInput E)
    {N : ℕ} [NeZero N] (a b : (ZMod N)ˣ) :
    (hD.sigmaCyc N b
      ⟨(zetaN N) ^ a.val.val,
        (cycField N).pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (zetaN N)) a.val.val⟩).1 =
      (zetaN N) ^ (a * b).val.val := by
  have hpow :
      (⟨(zetaN N) ^ a.val.val,
        (cycField N).pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (zetaN N)) a.val.val⟩ :
        cycField N) =
      (⟨zetaN N, IntermediateField.mem_adjoin_simple_self ℚ (zetaN N)⟩ : cycField N) ^ a.val.val := by
    apply Subtype.ext; simp
  rw [hpow, map_pow]
  have h1 : ((hD.sigmaCyc N b ⟨zetaN N, IntermediateField.mem_adjoin_simple_self ℚ (zetaN N)⟩ ^ a.val.val :
      cycField N) : ℂ) =
      ((hD.sigmaCyc N b ⟨zetaN N, IntermediateField.mem_adjoin_simple_self ℚ (zetaN N)⟩).1) ^ a.val.val := by
    simp
  rw [h1, hD.sigmaCyc_zeta N b, ← pow_mul]
  have hmod : (b.val.val * a.val.val) % N = (a * b).val.val % N := by
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
    have hEq : (((b.val.val * a.val.val : ℕ) : ZMod N)) = (((a * b).val.val : ℕ) : ZMod N) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm]
    have hval := congrArg ZMod.val hEq
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt _)] at hval
  rw [← Nat.div_add_mod (b.val.val * a.val.val) N, pow_add, pow_mul, zetaN_pow_eq_one,
    one_pow, one_mul, hmod, Nat.mod_eq_of_lt (ZMod.val_lt _)]

/-! ## Proof of Lemma 3.2 (`lem:galois-nonvanishing`) -/

/-- Complete proof of **Lemma 3.2 (`lem:galois-nonvanishing`)** covering all three cases. -/
theorem lemma_3_2_galois_nonvanishing_proved
    (E : MotivicExtSystem)
    (hD : DirichletMotivicInput E)
    (k : ℕ) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hnc : NonCriticalPair k χ) :
    ∃ v : Qbar ⊗[ℚ] E.V (cycField N) k,
      v ≠ 0 ∧
      (∀ b : (ZMod N)ˣ,
        E.galActQbar (cycField N) k (hD.sigmaCyc N b) v = dirCharToQbar χ b • v) ∧
      ModTkQbar k (E.zPerQbar (cycField N) k v) (gaussSumC (conjChar χ) * χ.LFunction (k : ℂ)) := by
  rcases hnc with ⟨hk1, hprim, hnot11, hpar⟩
  by_cases hN1 : N = 1
  · -- Case 1: N = 1 (χ = 1, k ≥ 3 odd)
    subst hN1
    have hχ1 : χ = 1 := Subsingleton.elim χ 1
    subst hχ1
    have hk2 : 2 ≤ k := by omega
    have hodd : Odd k := by
      have h1 : (-1 : ℂ) ^ (k - 1) = 1 := by
        have hneg1 : (-1 : ZMod 1) = 1 := Subsingleton.elim _ _
        rw [hneg1, MulChar.one_apply isUnit_one] at hpar
        exact hpar.symm
      by_contra hev
      have hodd' : Odd (k - 1) := by
        rw [Nat.not_odd_iff_even] at hev
        rcases hev with ⟨m, hm⟩
        exact ⟨m - 1, by omega⟩
      rw [hodd'.neg_one_pow] at h1
      norm_num at h1
    have hk3 : 3 ≤ k := by rcases hodd with ⟨m, rfl⟩; omega
    let ell : E.V (cycField 1) k :=
      E.baseChange (F₁ := (⊥ : IntermediateField ℚ ℂ)) (F₂ := cycField 1) bot_le k
        (hD.ell1Odd k hk3 hodd)
    let v : Qbar ⊗[ℚ] E.V (cycField 1) k := (1 : Qbar) ⊗ₜ[ℚ] ell
    have hperQ : ModTkQ k (E.zPer (cycField 1) k ell) (riemannZeta (k : ℂ)) := by
      rcases E.baseChange_period (F₁ := (⊥ : IntermediateField ℚ ℂ)) (F₂ := cycField 1)
        bot_le k (hD.ell1Odd k hk3 hodd) with ⟨q1, hq1⟩
      rcases hD.ell1Odd_period k hk3 hodd with ⟨q2, hq2⟩
      refine ⟨q1 + q2, ?_⟩
      push_cast
      calc E.zPer (cycField 1) k ell - riemannZeta (k : ℂ)
          = (E.zPer (cycField 1) k ell - E.zPer ⊥ k (hD.ell1Odd k hk3 hodd)) +
            (E.zPer ⊥ k (hD.ell1Odd k hk3 hodd) - riemannZeta (k : ℂ)) := by ring
        _ = (q1 : ℂ) * T_const ^ k + (q2 : ℂ) * T_const ^ k := by rw [hq1, hq2]
        _ = ((q1 : ℂ) + (q2 : ℂ)) * T_const ^ k := by ring
    have hv_per_eq : E.zPerQbar (cycField 1) k v = E.zPer (cycField 1) k ell := by
      simp [v, MotivicExtSystem.zPerQbar]
    refine ⟨v, ?_, ?_, ?_⟩
    · intro hv0
      have hz0 : E.zPer (cycField 1) k ell = 0 := by
        rw [← hv_per_eq, hv0, map_zero]
      rcases hperQ with ⟨q, hq⟩
      rw [hz0, zero_sub] at hq
      have hre := congrArg Complex.re hq
      simp only [Complex.neg_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im,
        zero_mul, sub_zero, T_const_pow_re_eq_zero_of_odd hodd, mul_zero] at hre
      have hpos : 0 < (riemannZeta (k : ℂ)).re := by
        have h1lt : 1 < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
        simpa using riemannZeta_re_pos_of_one_lt h1lt
      linarith
    · intro b
      have hb1 : b = 1 := Subsingleton.elim b 1
      subst hb1
      have hsig1 : hD.sigmaCyc 1 1 = 1 := map_one (hD.sigmaCyc 1)
      have hchi1 : dirCharToQbar (1 : DirichletCharacter ℂ 1) 1 = 1 := by
        apply Subtype.ext
        change (1 : DirichletCharacter ℂ 1) 1 = 1
        exact MulChar.one_apply isUnit_one
      rw [hsig1, hchi1, one_smul]
      simp [MotivicExtSystem.galActQbar, map_one]
    · rw [hv_per_eq, (lemma_3_1_part1_proved k hk2).1]
      exact modTkQ_toQbar hperQ
  · -- N ≥ 2
    have hN2 : 2 ≤ N := by have := NeZero.ne N; omega
    have hχne : χ ≠ 1 := by
      intro h1
      have hc := DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
      exact hN1 (hprim.symm.trans hc)
    by_cases hk1_eq : k = 1
    · -- Case 2: N ≥ 2, k = 1 (χ ≠ 1, χ(-1) = 1)
      subst hk1_eq
      let u : (ZMod N)ˣ → (cycField N)ˣ := fun a =>
        Units.mk0
          ⟨1 - (zetaN N) ^ a.val.val,
            (cycField N).sub_mem (cycField N).one_mem
              ((cycField N).pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (zetaN N)) a.val.val)⟩
          (by
            intro h0
            have hval := congrArg Subtype.val h0
            exact zetaN_pow_unit_ne_one hN2 a (sub_eq_zero.mp hval).symm)
      let v : Qbar ⊗[ℚ] E.V (cycField N) 1 :=
        - ∑ a : (ZMod N)ˣ,
            dirCharToQbar (conjChar χ) a ⊗ₜ[ℚ] Multiplicative.toAdd (hD.kummer (cycField N) (u a))
      refine ⟨v, ?_, ?_, ?_⟩
      · -- Nonvanishing via realLog extension Λ(v) = τ(χ̄) L(1, χ) ≠ 0
        let Λ : (Qbar ⊗[ℚ] E.V (cycField N) 1) →ₗ[Qbar] ℂ :=
          TensorProduct.AlgebraTensorModule.lift
            { toFun := fun c =>
                { toFun := fun w => (c : ℂ) * ((hD.realLog (cycField N) w : ℝ) : ℂ)
                  map_add' := fun x y => by rw [map_add]; push_cast; ring
                  map_smul' := fun q x => by
                    simp only [map_smul, RingHom.id_apply, Algebra.smul_def]
                    change (c : ℂ) * (((q : ℝ) * hD.realLog (cycField N) x : ℝ) : ℂ) =
                      (q : ℂ) * ((c : ℂ) * ((hD.realLog (cycField N) x : ℝ) : ℂ))
                    push_cast; ring }
              map_add' := fun c₁ c₂ => by ext w; simp [add_mul]
              map_smul' := fun q c => by
                ext w
                simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
                  Algebra.smul_def, RingHom.id_apply]
                change ((q : ℂ) * (c : ℂ)) * _ = (q : ℂ) * ((c : ℂ) * _)
                ring }
        have hΛv : Λ v = gaussSumC (conjChar χ) * χ.LFunction 1 := by
          have h3 := lemma_3_1_part3_proved hN2 χ hprim 1 le_rfl hpar
          simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one] at h3
          rw [h3]
          simp only [v, map_neg, map_sum]
          rw [← Finset.sum_neg_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          have hΛt : Λ (dirCharToQbar (conjChar χ) a ⊗ₜ[ℚ]
              Multiplicative.toAdd (hD.kummer (cycField N) (u a))) =
              ((conjChar χ) a) * (Real.log ‖(1 : ℂ) - (zetaN N) ^ a.val.val‖ : ℂ) := by
            simp only [Λ, TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk,
              AddHom.coe_mk, hD.realLog_kummer]
            rfl
          rw [hΛt]
          have hnorm : ‖(zetaN N) ^ a.val.val‖ = 1 := by rw [norm_pow, norm_zetaN, one_pow]
          have hne : (zetaN N) ^ a.val.val ≠ 1 := zetaN_pow_unit_ne_one hN2 a
          have hpoly1 : polylog 1 ((zetaN N) ^ a.val.val) = -Complex.log (1 - (zetaN N) ^ a.val.val) :=
            polylog_one_eq_neg_log hnorm hne
          have hpoly_neg : polylog 1 ((zetaN N) ^ ((-a : (ZMod N)ˣ).val.val)) =
              starRingEnd ℂ (polylog 1 ((zetaN N) ^ a.val.val)) :=
            (conj_polylog_zetaN hN2 1 le_rfl a).symm
          have hadd_re : polylog 1 ((zetaN N) ^ a.val.val) +
              polylog 1 ((zetaN N) ^ ((-a : (ZMod N)ˣ).val.val)) =
              2 * (-Real.log ‖(1 : ℂ) - (zetaN N) ^ a.val.val‖ : ℂ) := by
            rw [hpoly_neg, Complex.add_conj, hpoly1, Complex.neg_re, Complex.log_re]
            push_cast
            ring
          rw [hadd_re]
          ring
        intro hv0
        have h0 : gaussSumC (conjChar χ) * χ.LFunction 1 = 0 := by
          rw [← hΛv, hv0, map_zero]
        exact mul_ne_zero (gaussSumC_ne_zero hprim) (DirichletCharacter.LFunction_apply_one_ne_zero hχne) h0
      · -- Galois equivariance σ_b(v) = χ(b) • v
        intro b
        have hsig_u : ∀ a : (ZMod N)ˣ,
            Units.map (hD.sigmaCyc N b).toMonoidHom (u a) = u (a * b) := by
          intro a
          apply Units.ext
          apply Subtype.ext
          let za : cycField N :=
            ⟨(zetaN N) ^ a.val.val,
              (cycField N).pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (zetaN N)) a.val.val⟩
          have hsub : (u a : cycField N) = 1 - za := Subtype.ext rfl
          change (hD.sigmaCyc N b (u a : cycField N)).1 = 1 - (zetaN N) ^ (a * b).val.val
          rw [hsub, map_sub, map_one]
          change 1 - (hD.sigmaCyc N b za).1 = 1 - (zetaN N) ^ (a * b).val.val
          rw [sigmaCyc_zetaN_pow hD a b]
        simp only [v, map_neg, map_sum, smul_neg, Finset.smul_sum]
        congr 1
        have hstep : ∀ a : (ZMod N)ˣ,
            E.galActQbar (cycField N) 1 (hD.sigmaCyc N b)
              (dirCharToQbar (conjChar χ) a ⊗ₜ[ℚ] Multiplicative.toAdd (hD.kummer (cycField N) (u a))) =
            dirCharToQbar (conjChar χ) a ⊗ₜ[ℚ] Multiplicative.toAdd (hD.kummer (cycField N) (u (a * b))) := by
          intro a
          simp only [MotivicExtSystem.galActQbar, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
            hD.kummer_galAct, hsig_u a]
        simp_rw [hstep]
        calc ∑ a : (ZMod N)ˣ,
              dirCharToQbar (conjChar χ) a ⊗ₜ[ℚ] Multiplicative.toAdd (hD.kummer (cycField N) (u (a * b)))
            = ∑ a' : (ZMod N)ˣ,
                dirCharToQbar (conjChar χ) (a' * b⁻¹) ⊗ₜ[ℚ]
                  Multiplicative.toAdd (hD.kummer (cycField N) (u a')) := by
              refine Fintype.sum_equiv (Equiv.mulRight b) _ _ (fun a => by simp)
          _ = ∑ a' : (ZMod N)ˣ,
                dirCharToQbar χ b •
                  (dirCharToQbar (conjChar χ) a' ⊗ₜ[ℚ]
                    Multiplicative.toAdd (hD.kummer (cycField N) (u a'))) := by
              refine Finset.sum_congr rfl (fun a' _ => ?_)
              rw [dirCharToQbar_conj_mul_inv χ a' b, TensorProduct.smul_tmul', smul_eq_mul]
      · -- Period congruence per(v) ≡ τ(χ̄) L(1, χ) (mod T Qbar)
        have h2 := lemma_3_1_part2_proved hN2 χ hprim 1 le_rfl
        rw [h2]
        simp only [v, map_neg, map_sum]
        have hneg_sum : -(∑ a : (ZMod N)ˣ, (conjChar χ) a * Complex.log (1 - (zetaN N) ^ a.val.val)) =
            ∑ a : (ZMod N)ˣ, (conjChar χ) a * polylog 1 ((zetaN N) ^ a.val.val) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          have hnorm : ‖(zetaN N) ^ a.val.val‖ = 1 := by rw [norm_pow, norm_zetaN, one_pow]
          rw [polylog_one_eq_neg_log hnorm (zetaN_pow_unit_ne_one hN2 a)]
          ring
        rw [← hneg_sum]
        refine modTkQbar_neg (modTkQbar_sum Finset.univ _ _ (fun a _ => ?_))
        have ht : E.zPerQbar (cycField N) 1
            (dirCharToQbar (conjChar χ) a ⊗ₜ[ℚ] Multiplicative.toAdd (hD.kummer (cycField N) (u a))) =
            ((dirCharToQbar (conjChar χ) a : ℂ) *
              E.zPer (cycField N) 1 (Multiplicative.toAdd (hD.kummer (cycField N) (u a)))) := by
          simp [MotivicExtSystem.zPerQbar]
        rw [ht]
        exact modTkQbar_mul_left (dirCharToQbar (conjChar χ) a)
          (modTkQ_toQbar (hD.kummer_period (cycField N) (u a)))
    · -- Case 3: N ≥ 3, k ≥ 2
      have hk2 : 2 ≤ k := by omega
      have hN3 : 3 ≤ N := by
        by_contra hlt
        have hN_eq2 : N = 2 := by omega
        subst hN_eq2
        exact not_isPrimitive_mod_two χ hprim
      let v : Qbar ⊗[ℚ] E.V (cycField N) k :=
        ∑ a : (ZMod N)ˣ, dirCharToQbar (conjChar χ) a ⊗ₜ[ℚ] (hD.ellCyc N hN3 k hk2 a)
      refine ⟨v, ?_, ?_, ?_⟩
      · -- Nonvanishing via pr_k projection: r_k^ℂ(v) = τ(χ̄) L(k, χ) ≠ 0
        let pr : ℂ → ℂ := fun z => (1 / 2 : ℂ) * (z + (-1 : ℂ) ^ (k - 1) * starRingEnd ℂ z)
        have hpr_add : ∀ x y : ℂ, pr (x + y) = pr x + pr y := fun x y => by
          simp only [pr, map_add]; ring
        have hpr_qsmul : ∀ (q : ℚ) (x : ℂ), pr ((q : ℂ) * x) = (q : ℂ) * pr x := fun q x => by
          have hcq : starRingEnd ℂ (q : ℂ) = (q : ℂ) := by
            rw [← Complex.ofReal_ratCast, Complex.conj_ofReal]
          simp only [pr, map_mul, hcq]; ring
        have hpr_Tk : ∀ q : ℚ, pr ((q : ℂ) * T_const ^ k) = 0 := fun q => by
          rw [hpr_qsmul]
          simp only [pr, T_const_pow_parity_cancel hk1, mul_zero]
        let rk : (Qbar ⊗[ℚ] E.V (cycField N) k) →ₗ[Qbar] ℂ :=
          TensorProduct.AlgebraTensorModule.lift
            { toFun := fun c =>
                { toFun := fun w => (c : ℂ) * pr (E.zPer (cycField N) k w)
                  map_add' := fun x y => by rw [map_add, hpr_add, mul_add]
                  map_smul' := fun q x => by
                    simp only [map_smul, RingHom.id_apply, Algebra.smul_def]
                    change (c : ℂ) * pr ((q : ℂ) * E.zPer (cycField N) k x) =
                      (q : ℂ) * ((c : ℂ) * pr (E.zPer (cycField N) k x))
                    rw [hpr_qsmul]; ring }
              map_add' := fun c₁ c₂ => by ext w; simp [add_mul]
              map_smul' := fun q c => by
                ext w
                simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
                  Algebra.smul_def, RingHom.id_apply]
                change ((q : ℂ) * (c : ℂ)) * _ = (q : ℂ) * ((c : ℂ) * _)
                ring }
        have hrkv : rk v = gaussSumC (conjChar χ) * χ.LFunction (k : ℂ) := by
          rw [lemma_3_1_part3_proved hN2 χ hprim k hk1 hpar]
          simp only [v, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          have hrt : rk (dirCharToQbar (conjChar χ) a ⊗ₜ[ℚ] hD.ellCyc N hN3 k hk2 a) =
              ((conjChar χ) a) * pr (E.zPer (cycField N) k (hD.ellCyc N hN3 k hk2 a)) := by
            simp only [rk, TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk,
              AddHom.coe_mk]
            rfl
          rw [hrt]
          rcases hD.ellCyc_period N hN3 k hk2 a with ⟨q, hq⟩
          have hz_eq : E.zPer (cycField N) k (hD.ellCyc N hN3 k hk2 a) =
              polylog k ((zetaN N) ^ a.val.val) + (q : ℂ) * T_const ^ k :=
            sub_eq_iff_eq_add'.mp hq
          rw [hz_eq, hpr_add, hpr_Tk q, add_zero]
          simp only [pr, conj_polylog_zetaN hN2 k hk1 a]
          ring
        intro hv0
        have h0 : gaussSumC (conjChar χ) * χ.LFunction (k : ℂ) = 0 := by
          rw [← hrkv, hv0, map_zero]
        have hLne : χ.LFunction (k : ℂ) ≠ 0 :=
          DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχne)
            (by simp; exact_mod_cast hk1)
        exact mul_ne_zero (gaussSumC_ne_zero hprim) hLne h0
      · -- Galois equivariance σ_b(v) = χ(b) • v
        intro b
        simp only [v, map_sum, Finset.smul_sum]
        have hstep : ∀ a : (ZMod N)ˣ,
            E.galActQbar (cycField N) k (hD.sigmaCyc N b)
              (dirCharToQbar (conjChar χ) a ⊗ₜ[ℚ] hD.ellCyc N hN3 k hk2 a) =
            dirCharToQbar (conjChar χ) a ⊗ₜ[ℚ] hD.ellCyc N hN3 k hk2 (a * b) := by
          intro a
          simp only [MotivicExtSystem.galActQbar, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
            hD.ellCyc_galAct]
        simp_rw [hstep]
        calc ∑ a : (ZMod N)ˣ, dirCharToQbar (conjChar χ) a ⊗ₜ[ℚ] hD.ellCyc N hN3 k hk2 (a * b)
            = ∑ a' : (ZMod N)ˣ, dirCharToQbar (conjChar χ) (a' * b⁻¹) ⊗ₜ[ℚ]
                hD.ellCyc N hN3 k hk2 a' := by
              refine Fintype.sum_equiv (Equiv.mulRight b) _ _ (fun a => by simp)
          _ = ∑ a' : (ZMod N)ˣ,
                dirCharToQbar χ b • (dirCharToQbar (conjChar χ) a' ⊗ₜ[ℚ] hD.ellCyc N hN3 k hk2 a') := by
              refine Finset.sum_congr rfl (fun a' _ => ?_)
              rw [dirCharToQbar_conj_mul_inv χ a' b, TensorProduct.smul_tmul', smul_eq_mul]
      · -- Period congruence per(v) ≡ τ(χ̄) L(k, χ) (mod T^k Qbar)
        rw [lemma_3_1_part2_proved hN2 χ hprim k hk1]
        simp only [v, map_sum]
        refine modTkQbar_sum Finset.univ _ _ (fun a _ => ?_)
        have ht : E.zPerQbar (cycField N) k
            (dirCharToQbar (conjChar χ) a ⊗ₜ[ℚ] hD.ellCyc N hN3 k hk2 a) =
            (dirCharToQbar (conjChar χ) a : ℂ) * E.zPer (cycField N) k (hD.ellCyc N hN3 k hk2 a) := by
          simp [MotivicExtSystem.zPerQbar]
        rw [ht]
        exact modTkQbar_mul_left (dirCharToQbar (conjChar χ) a)
          (modTkQ_toQbar (hD.ellCyc_period N hN3 k hk2 a))

/-! ## Eigenspace Linear Independence, Inflation Distinctness, & Prime Kummer Independence -/

/-- Nonzero eigenvectors for pairwise distinct characters of a group `G` acting on a `K`-vector
space `M` are `K`-linearly independent. -/
theorem linearIndependent_eigenvectors
    {K M G ι : Type*} [Field K] [AddCommGroup M] [Module K M] [Group G]
    (act : G →* (M →ₗ[K] M))
    (ψ : ι → (G → K))
    (v : ι → M)
    (hv_ne : ∀ i, v i ≠ 0)
    (heig : ∀ i g, act g (v i) = ψ i g • v i)
    (hdist : Function.Injective ψ) :
    LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro c hsum i hi
    by_cases hcard : s.card ≤ 1
    · have hs : s = {i} := by
        ext x
        simp only [Finset.mem_singleton]
        exact ⟨fun hx => Finset.card_le_one.mp hcard x hx i hi, fun h => h ▸ hi⟩
      rw [hs, Finset.sum_singleton] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right (hv_ne i)
    · have hex : ∃ j ∈ s, j ≠ i := by
        by_contra hno
        push Not at hno
        have hs_sub : s ⊆ {i} := fun x hx => Finset.mem_singleton.mpr (hno x hx)
        have : s.card ≤ 1 := (Finset.card_le_card hs_sub).trans (by simp)
        exact hcard this
      rcases hex with ⟨j, hj, hji⟩
      have hψne : ψ j ≠ ψ i := fun h => hji (hdist h)
      have hdiff : ∃ g : G, ψ j g ≠ ψ i g := by
        by_contra hall
        push Not at hall
        exact hψne (funext hall)
      rcases hdiff with ⟨g, hg⟩
      have hdrop : ∑ x ∈ s.erase j, (c x * (ψ x g - ψ j g)) • v x = 0 := by
        have h1 : act g (∑ x ∈ s, c x • v x) - ψ j g • (∑ x ∈ s, c x • v x) = 0 := by
          rw [hsum, map_zero, smul_zero, sub_self]
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
        have hterm : ∀ x ∈ s, act g (c x • v x) - ψ j g • (c x • v x) =
            (c x * (ψ x g - ψ j g)) • v x := by
          intro x _
          rw [map_smul, heig x g, smul_smul, smul_smul, ← sub_smul]
          congr 1; ring
        rw [Finset.sum_congr rfl hterm] at h1
        rw [← Finset.add_sum_erase s _ hj] at h1
        simpa using h1
      have hssub : s.erase j ⊂ s := Finset.erase_ssubset hj
      have hi' : i ∈ s.erase j := Finset.mem_erase.mpr ⟨hji.symm, hi⟩
      have hci := ih (s.erase j) hssub (fun x => c x * (ψ x g - ψ j g)) hdrop i hi'
      exact (mul_eq_zero.mp hci).resolve_right (sub_ne_zero.mpr hg.symm)

/-- Combining a `K`-linearly independent family `u` in the trivial eigenspace (`ψ = 1`) with
nonzero eigenvectors `v` for pairwise distinct nontrivial characters (`ψ i ≠ 1`) preserves
`K`-linear independence. -/
theorem linearIndependent_trivial_union_nontrivial
    {K M G α β : Type*} [Field K] [AddCommGroup M] [Module K M] [Group G]
    (act : G →* (M →ₗ[K] M))
    (u : α → M) (hu_li : LinearIndependent K u) (hu_triv : ∀ a g, act g (u a) = u a)
    (ψ : β → (G → K)) (v : β → M)
    (hv_ne : ∀ b, v b ≠ 0)
    (hv_eig : ∀ b g, act g (v b) = ψ b g • v b)
    (hψ_nontriv : ∀ b, ψ b ≠ fun _ => 1)
    (hψ_inj : Function.Injective ψ) :
    LinearIndependent K (Sum.elim u v) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum x hx
  let w0 : M := ∑ z ∈ s.filter (fun z => z.isLeft = true), c z • Sum.elim u v z
  have hw0_triv : ∀ g : G, act g w0 = w0 := by
    intro g
    dsimp only [w0]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    cases z with
    | inl a => simp [hu_triv a g]
    | inr b => simp at hz
  let sR : Finset β := s.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
  have hsplit : w0 + ∑ b ∈ sR, c (Sum.inr b) • v b = 0 := by
    have h1 := Finset.sum_filter_add_sum_filter_not s (fun z => z.isLeft = true) (fun z => c z • Sum.elim u v z)
    rw [hsum] at h1
    rw [← h1]
    congr 1
    refine Finset.sum_bij (fun b _ => Sum.inr b) ?_ ?_ ?_ ?_
    · intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hb, by simp⟩
    · intro _ _ _ _ h; exact Sum.inr.inj h
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzs, hnotL⟩
      cases z with
      | inl a => simp at hnotL
      | inr b => exact ⟨b, Finset.mem_preimage.mpr hzs, rfl⟩
    · intro _ _; rfl
  have hw0_and_R : w0 = 0 ∧ ∀ b ∈ sR, c (Sum.inr b) = 0 := by
    by_cases hw0 : w0 = 0
    · refine ⟨hw0, fun b hb => ?_⟩
      rw [hw0, zero_add] at hsplit
      have hv_li := linearIndependent_eigenvectors act ψ v hv_ne hv_eig hψ_inj
      exact linearIndependent_iff'.mp hv_li sR (fun b => c (Sum.inr b)) hsplit b hb
    · exfalso
      let ψ' : Option β → (G → K) := fun o => Option.elim o (fun _ => 1) ψ
      let v' : Option β → M := fun o => Option.elim o w0 v
      have hv'_ne : ∀ o, v' o ≠ 0 := fun o => by cases o <;> simp [v', hw0, hv_ne]
      have hv'_eig : ∀ o g, act g (v' o) = ψ' o g • v' o := fun o g => by
        cases o with
        | none => simp [v', ψ', hw0_triv g]
        | some b => exact hv_eig b g
      have hψ'_inj : Function.Injective ψ' := by
        intro o₁ o₂ h
        cases o₁ with
        | none =>
          cases o₂ with
          | none => rfl
          | some b => exact absurd h.symm (hψ_nontriv b)
        | some b₁ =>
          cases o₂ with
          | none => exact absurd h (hψ_nontriv b₁)
          | some b₂ => exact congrArg some (hψ_inj h)
      have hli' := linearIndependent_eigenvectors act ψ' v' hv'_ne hv'_eig hψ'_inj
      let t : Finset (Option β) := insert none (sR.image some)
      let c' : Option β → K := fun o => Option.elim o 1 (fun b => c (Sum.inr b))
      have hsum' : ∑ o ∈ t, c' o • v' o = 0 := by
        rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
        simpa [c', v'] using hsplit
      have h10 : (1 : K) = 0 :=
        linearIndependent_iff'.mp hli' t c' hsum' none (Finset.mem_insert_self none _)
      exact one_ne_zero h10
  cases x with
  | inr b => exact hw0_and_R.2 b (Finset.mem_preimage.mpr hx)
  | inl a =>
    let sL' : Finset α := s.preimage Sum.inl (fun _ _ _ _ h => Sum.inl.inj h)
    have hsumL : ∑ a' ∈ sL', c (Sum.inl a') • u a' = 0 := by
      rw [← hw0_and_R.1]
      dsimp only [w0]
      refine Finset.sum_bij (fun a' _ => Sum.inl a') ?_ ?_ ?_ ?_
      · intro a' ha'
        exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp ha', by simp⟩
      · intro _ _ _ _ h; exact Sum.inl.inj h
      · intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzs, hL⟩
        cases z with
        | inl a' => exact ⟨a', Finset.mem_preimage.mpr hzs, rfl⟩
        | inr b => simp at hL
      · intro _ _; rfl
    exact linearIndependent_iff'.mp hu_li sL' (fun a' => c (Sum.inl a')) hsumL a
      (Finset.mem_preimage.mpr hx)

/-- Prime Kummer classes in `V_1(ℚ)` are `ℚ`-linearly independent by unique prime factorization. -/
theorem kummer_primes_linearIndependent
    (E : MotivicExtSystem) (hD : DirichletMotivicInput E) :
    LinearIndependent ℚ
      (fun p : {n : ℕ // Nat.Prime n} =>
        Multiplicative.toAdd (hD.kummer (⊥ : IntermediateField ℚ ℂ)
          (Units.mk0 (algebraMap ℚ (⊥ : IntermediateField ℚ ℂ) (p.1 : ℚ))
            (by
              intro h0
              have : (p.1 : ℚ) = 0 := (algebraMap ℚ (⊥ : IntermediateField ℚ ℂ)).injective (by simpa using h0)
              exact p.2.ne_zero (Nat.cast_eq_zero.mp this))))) := by
  classical
  let uP : {n : ℕ // Nat.Prime n} → (⊥ : IntermediateField ℚ ℂ)ˣ := fun p =>
    Units.mk0 (algebraMap ℚ (⊥ : IntermediateField ℚ ℂ) (p.1 : ℚ))
      (by
        intro h0
        have : (p.1 : ℚ) = 0 := (algebraMap ℚ (⊥ : IntermediateField ℚ ℂ)).injective (by simpa using h0)
        exact p.2.ne_zero (Nat.cast_eq_zero.mp this))
  rw [linearIndependent_iff']
  intro s c hsum p hp
  let M : ℕ := ∏ q ∈ s, (c q).den
  have hMpos : 0 < M := Finset.prod_pos (fun q _ => (c q).pos)
  let a : {n : ℕ // Nat.Prime n} → ℤ := fun q => (c q * (M : ℚ)).num
  have ha_eq : ∀ q ∈ s, ((a q : ℤ) : ℚ) = c q * (M : ℚ) := by
    intro q hq
    have hdvd : (c q).den ∣ M := Finset.dvd_prod_of_mem _ hq
    rcases hdvd with ⟨k, hk⟩
    have hmul : c q * (M : ℚ) = ((c q).num * (k : ℤ) : ℚ) := by
      have hnd : c q * ((c q).den : ℚ) = ((c q).num : ℚ) := Rat.mul_den_eq_num (c q)
      rw [hk, Nat.cast_mul, ← mul_assoc, hnd]
      push_cast; ring
    have hden1 : (c q * (M : ℚ)).den = 1 := by
      rw [hmul]; exact_mod_cast Rat.den_intCast ((c q).num * (k : ℤ))
    have hnum : ((c q * (M : ℚ)).num : ℚ) = c q * (M : ℚ) := by
      rw [← Rat.num_div_den (c q * (M : ℚ)), hden1]; simp
    exact hnum
  have hsum_int : ∑ q ∈ s, (a q : ℤ) • Multiplicative.toAdd (hD.kummer ⊥ (uP q)) = 0 := by
    have h1 : (M : ℚ) • (∑ q ∈ s, c q • Multiplicative.toAdd (hD.kummer ⊥ (uP q))) = 0 := by
      rw [hsum, smul_zero]
    rw [Finset.smul_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [smul_smul, mul_comm (M : ℚ), ← ha_eq q hq, Int.cast_smul_eq_zsmul ℚ]
  have hprod_ker : Multiplicative.toAdd (hD.kummer ⊥ (∏ q ∈ s, (uP q) ^ (a q))) = 0 := by
    have hhom : ∀ t : Finset {n : ℕ // Nat.Prime n},
        Multiplicative.toAdd (hD.kummer ⊥ (∏ q ∈ t, (uP q) ^ (a q))) =
          ∑ q ∈ t, (a q : ℤ) • Multiplicative.toAdd (hD.kummer ⊥ (uP q)) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert q t hqt ih =>
        rw [Finset.prod_insert hqt, map_mul, toAdd_mul, map_zpow, toAdd_zpow, ih,
          Finset.sum_insert hqt]
    rw [hhom s, hsum_int]
  obtain ⟨n, hn_pos, hn_pow⟩ := hD.kummer_ker_torsion ⊥ _ hprod_ker
  have hval_pos : ∀ q : {n : ℕ // Nat.Prime n}, ((uP q : (⊥ : IntermediateField ℚ ℂ)) : ℂ) = (q.1 : ℂ) :=
    fun q => by simp [uP]
  have hprod_C : (∏ q ∈ s, ((q.1 : ℂ) ^ (a q))) ^ n = 1 := by
    let φ : (⊥ : IntermediateField ℚ ℂ)ˣ →* ℂ :=
      (⊥ : IntermediateField ℚ ℂ).val.toMonoidHom.comp (Units.coeHom (⊥ : IntermediateField ℚ ℂ))
    have h1 := congrArg φ hn_pow
    rw [map_pow, map_one, map_prod] at h1
    have hterm : ∀ q ∈ s, φ ((uP q) ^ (a q)) = (q.1 : ℂ) ^ (a q) := by
      intro q _
      change (((((uP q) ^ (a q) : (⊥ : IntermediateField ℚ ℂ)ˣ) : (⊥ : IntermediateField ℚ ℂ)) : ℂ)) = _
      have hcoe : (((uP q) ^ (a q) : (⊥ : IntermediateField ℚ ℂ)ˣ) : (⊥ : IntermediateField ℚ ℂ)) =
          ((uP q : (⊥ : IntermediateField ℚ ℂ)) ^ (a q)) := Units.val_zpow_eq_zpow_val (uP q) (a q)
      rw [hcoe]
      change (⊥ : IntermediateField ℚ ℂ).val ((uP q : (⊥ : IntermediateField ℚ ℂ)) ^ (a q)) = _
      rw [map_zpow₀, ← hval_pos q]
      rfl
    rwa [Finset.prod_congr rfl hterm] at h1
  let e : {n : ℕ // Nat.Prime n} → ℤ := fun q => (n : ℤ) * a q
  have hprod_Q : (∏ q ∈ s.filter (fun q => 0 ≤ e q), (q.1 : ℕ) ^ (e q).toNat) =
      (∏ q ∈ s.filter (fun q => e q < 0), (q.1 : ℕ) ^ (-e q).toNat) := by
    have hC_eq : ((∏ q ∈ s.filter (fun q => 0 ≤ e q), (q.1 : ℕ) ^ (e q).toNat : ℕ) : ℂ) =
        ((∏ q ∈ s.filter (fun q => e q < 0), (q.1 : ℕ) ^ (-e q).toNat : ℕ) : ℂ) := by
      have hmul_pos : ∏ q ∈ s, (q.1 : ℂ) ^ (e q) = 1 := by
        rw [← Finset.prod_pow] at hprod_C
        rw [← hprod_C]
        refine Finset.prod_congr rfl (fun q _ => ?_)
        rw [← zpow_natCast, ← zpow_mul, mul_comm]
      have hsplit := Finset.prod_filter_mul_prod_filter_not s (fun q => 0 ≤ e q) (fun q => (q.1 : ℂ) ^ (e q))
      rw [hmul_pos] at hsplit
      have hL : ((∏ q ∈ s.filter (fun q => 0 ≤ e q), (q.1 : ℕ) ^ (e q).toNat : ℕ) : ℂ) =
          ∏ q ∈ s.filter (fun q => 0 ≤ e q), (q.1 : ℂ) ^ (e q) := by
        push_cast
        refine Finset.prod_congr rfl (fun q hq => ?_)
        have h0 : 0 ≤ e q := (Finset.mem_filter.mp hq).2
        rw [← zpow_natCast, Int.toNat_of_nonneg h0]
      have hR : ((∏ q ∈ s.filter (fun q => e q < 0), (q.1 : ℕ) ^ (-e q).toNat : ℕ) : ℂ) *
          (∏ q ∈ s.filter (fun q => ¬0 ≤ e q), (q.1 : ℂ) ^ (e q)) = 1 := by
        have hfilt : s.filter (fun q => ¬0 ≤ e q) = s.filter (fun q => e q < 0) := by
          ext q; simp only [Finset.mem_filter, not_le]
        rw [hfilt]
        push_cast
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one (fun q hq => ?_)
        have hlt : e q < 0 := (Finset.mem_filter.mp hq).2
        have hqne : (q.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.2.ne_zero
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -e q), ← zpow_add₀ hqne,
          neg_add_cancel, zpow_zero]
      rw [hL]
      calc (∏ q ∈ s.filter (fun q => 0 ≤ e q), (q.1 : ℂ) ^ (e q))
          = (∏ q ∈ s.filter (fun q => 0 ≤ e q), (q.1 : ℂ) ^ (e q)) * 1 := (mul_one _).symm
        _ = (∏ q ∈ s.filter (fun q => 0 ≤ e q), (q.1 : ℂ) ^ (e q)) *
            (((∏ q ∈ s.filter (fun q => e q < 0), (q.1 : ℕ) ^ (-e q).toNat : ℕ) : ℂ) *
              (∏ q ∈ s.filter (fun q => ¬0 ≤ e q), (q.1 : ℂ) ^ (e q))) := by rw [hR]
        _ = ((∏ q ∈ s.filter (fun q => e q < 0), (q.1 : ℕ) ^ (-e q).toNat : ℕ) : ℂ) *
            ((∏ q ∈ s.filter (fun q => 0 ≤ e q), (q.1 : ℂ) ^ (e q)) *
              (∏ q ∈ s.filter (fun q => ¬0 ≤ e q), (q.1 : ℂ) ^ (e q))) := by ring
        _ = ((∏ q ∈ s.filter (fun q => e q < 0), (q.1 : ℕ) ^ (-e q).toNat : ℕ) : ℂ) := by
            rw [hsplit, mul_one]
    exact_mod_cast hC_eq
  have hfac := congrArg (fun k : ℕ => k.factorization p.1) hprod_Q
  have hfac_prod : ∀ (t : Finset {n : ℕ // Nat.Prime n}) (f : {n : ℕ // Nat.Prime n} → ℕ),
      (∏ q ∈ t, q.1 ^ f q).factorization p.1 = if p ∈ t then f p else 0 := by
    intro t f
    have hne : ∀ q ∈ t, q.1 ^ f q ≠ 0 := fun q _ => pow_ne_zero _ q.2.ne_zero
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
    have hterm : ∀ q ∈ t, (q.1 ^ f q).factorization p.1 = if q = p then f q else 0 := by
      intro q _
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, q.2.factorization]
      by_cases hqp : q = p
      · subst hqp; simp
      · have hvalne : q.1 ≠ p.1 := fun h => hqp (Subtype.ext h)
        simp only [hqp, ↓reduceIte]
        rw [Finsupp.single_eq_of_ne hvalne.symm, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  rw [hfac_prod, hfac_prod] at hfac
  have hep : e p = 0 := by
    by_cases h0 : 0 ≤ e p
    · have hp1 : p ∈ s.filter (fun q => 0 ≤ e q) := Finset.mem_filter.mpr ⟨hp, h0⟩
      have hp2 : p ∉ s.filter (fun q => e q < 0) := by simp [not_lt.mpr h0]
      simp only [hp1, hp2, ↓reduceIte] at hfac
      omega
    · have hlt : e p < 0 := not_le.mp h0
      have hp1 : p ∉ s.filter (fun q => 0 ≤ e q) := by simp [h0]
      have hp2 : p ∈ s.filter (fun q => e q < 0) := Finset.mem_filter.mpr ⟨hp, hlt⟩
      simp only [hp1, hp2, ↓reduceIte] at hfac
      omega
  have hap : a p = 0 := (mul_eq_zero.mp hep).resolve_left (Int.natCast_ne_zero.mpr hn_pos.ne')
  have hcm : c p * (M : ℚ) = 0 := by rw [← ha_eq p hp, hap, Int.cast_zero]
  exact (mul_eq_zero.mp hcm).resolve_right (Nat.cast_ne_zero.mpr hMpos.ne')

/-! ## Cyclotomic Inclusion `cycField N ≤ cycField D` and Inflation Distinctness -/

/-- If `N ∣ D` (`N, D ≠ 0`), then `cycField N ≤ cycField D`. -/
theorem cycField_le_of_dvd {N D : ℕ} [NeZero N] [NeZero D] (hND : N ∣ D) :
    cycField N ≤ cycField D := by
  rcases hND with ⟨q, hq⟩
  have hzeta : zetaN N = (zetaN D) ^ q := by
    rw [zetaN_pow, zetaN, hq]
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hq0 : (q : ℂ) ≠ 0 := by
      intro h0
      have : q = 0 := Nat.cast_eq_zero.mp h0
      rw [this, mul_zero] at hq
      exact NeZero.ne D hq
    congr 1
    push_cast
    field_simp [hN, hq0]
  rw [cycField, IntermediateField.adjoin_le_iff]
  rintro _ rfl
  rw [hzeta]
  exact (cycField D).pow_mem (IntermediateField.mem_adjoin_simple_self ℚ (zetaN D)) q

/-- `hD.sigmaCyc D b` restricts on `cycField N` (`N ∣ D`) to `hD.sigmaCyc N (ZMod.unitsMap hND b)`. -/
private lemma sigmaCyc_restrict {E : MotivicExtSystem} (hD : DirichletMotivicInput E)
    {N D : ℕ} [NeZero N] [NeZero D] (hND : N ∣ D) (b : (ZMod D)ˣ) :
    ∀ x : cycField N,
      (hD.sigmaCyc D b ⟨x.1, cycField_le_of_dvd hND x.2⟩).1 =
        (hD.sigmaCyc N (ZMod.unitsMap hND b) x).1 := by
  let Φ₁ : cycField N →ₐ[ℚ] ℂ :=
    (cycField D).val.comp ((hD.sigmaCyc D b).toAlgHom.comp (IntermediateField.inclusion (cycField_le_of_dvd hND)))
  let Φ₂ : cycField N →ₐ[ℚ] ℂ :=
    (cycField N).val.comp (hD.sigmaCyc N (ZMod.unitsMap hND b)).toAlgHom
  have hgen : Φ₁ ⟨zetaN N, IntermediateField.mem_adjoin_simple_self ℚ (zetaN N)⟩ =
      Φ₂ ⟨zetaN N, IntermediateField.mem_adjoin_simple_self ℚ (zetaN N)⟩ := by
    rcases hND with ⟨q, hq⟩
    have hzeta : zetaN N = (zetaN D) ^ q := by
      rw [zetaN_pow, zetaN, hq]
      have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hq0 : (q : ℂ) ≠ 0 := by
        intro h0; have : q = 0 := Nat.cast_eq_zero.mp h0; rw [this, mul_zero] at hq; exact NeZero.ne D hq
      congr 1; push_cast; field_simp [hN, hq0]
    have hLHS : Φ₁ ⟨zetaN N, IntermediateField.mem_adjoin_simple_self ℚ (zetaN N)⟩ =
        (zetaN N) ^ b.val.val := by
      change (hD.sigmaCyc D b ⟨zetaN N, _⟩).1 = (zetaN N) ^ b.val.val
      have hpow : (⟨zetaN N, cycField_le_of_dvd ⟨q, hq⟩ (IntermediateField.mem_adjoin_simple_self ℚ (zetaN N))⟩ :
          cycField D) =
          (⟨zetaN D, IntermediateField.mem_adjoin_simple_self ℚ (zetaN D)⟩ : cycField D) ^ q := by
        apply Subtype.ext; exact hzeta
      rw [hpow, map_pow]
      have hcoe : ((hD.sigmaCyc D b ⟨zetaN D, IntermediateField.mem_adjoin_simple_self ℚ (zetaN D)⟩ ^ q :
          cycField D) : ℂ) =
          ((hD.sigmaCyc D b ⟨zetaN D, IntermediateField.mem_adjoin_simple_self ℚ (zetaN D)⟩).1) ^ q := by
        simp
      rw [hcoe, hD.sigmaCyc_zeta D b, ← pow_mul, mul_comm, pow_mul, ← hzeta]
    have hRHS : Φ₂ ⟨zetaN N, IntermediateField.mem_adjoin_simple_self ℚ (zetaN N)⟩ =
        (zetaN N) ^ (ZMod.unitsMap ⟨q, hq⟩ b).val.val := by
      change (hD.sigmaCyc N (ZMod.unitsMap ⟨q, hq⟩ b) ⟨zetaN N, _⟩).1 = _
      exact hD.sigmaCyc_zeta N (ZMod.unitsMap ⟨q, hq⟩ b)
    rw [hLHS, hRHS]
    have hmod : b.val.val % N = (ZMod.unitsMap ⟨q, hq⟩ b).val.val % N := by
      rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
      have h1 : ((b.val.val : ℕ) : ZMod N) = (ZMod.unitsMap ⟨q, hq⟩ b).val := by
        simp only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass]
        have h2 := map_natCast (ZMod.castHom ⟨q, hq⟩ (ZMod N)) b.val.val
        rw [ZMod.natCast_zmod_val] at h2
        exact h2.symm
      have h2 := congrArg ZMod.val h1
      rwa [ZMod.val_natCast] at h2
    rw [← Nat.div_add_mod b.val.val N, pow_add, pow_mul, zetaN_pow_eq_one, one_pow, one_mul,
      hmod, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  -- Equalizer of Φ₁ and Φ₂ is an IntermediateField containing zetaN N, hence all of cycField N!
  let eqSub : IntermediateField ℚ ℂ :=
    { carrier := {z : ℂ | ∃ hz : z ∈ cycField N, Φ₁ ⟨z, hz⟩ = Φ₂ ⟨z, hz⟩}
      mul_mem' := fun {x y} hx hy => by
        rcases hx with ⟨hx, hfx⟩; rcases hy with ⟨hy, hfy⟩
        exact ⟨(cycField N).mul_mem hx hy, by
          change Φ₁ (⟨x, hx⟩ * ⟨y, hy⟩) = Φ₂ (⟨x, hx⟩ * ⟨y, hy⟩)
          rw [map_mul, map_mul, hfx, hfy]⟩
      one_mem' := ⟨(cycField N).one_mem, by
        change Φ₁ 1 = Φ₂ 1; rw [map_one, map_one]⟩
      add_mem' := fun {x y} hx hy => by
        rcases hx with ⟨hx, hfx⟩; rcases hy with ⟨hy, hfy⟩
        exact ⟨(cycField N).add_mem hx hy, by
          change Φ₁ (⟨x, hx⟩ + ⟨y, hy⟩) = Φ₂ (⟨x, hx⟩ + ⟨y, hy⟩)
          rw [map_add, map_add, hfx, hfy]⟩
      zero_mem' := ⟨(cycField N).zero_mem, by
        change Φ₁ 0 = Φ₂ 0; rw [map_zero, map_zero]⟩
      inv_mem' := fun {x} hx => by
        rcases hx with ⟨hx, hfx⟩
        exact ⟨(cycField N).inv_mem hx, by
          change Φ₁ (⟨x, hx⟩⁻¹) = Φ₂ (⟨x, hx⟩⁻¹)
          rw [map_inv₀, map_inv₀, hfx]⟩
      algebraMap_mem' := fun q => ⟨(cycField N).algebraMap_mem q, by
        change Φ₁ (algebraMap ℚ (cycField N) q) = Φ₂ (algebraMap ℚ (cycField N) q)
        rw [AlgHom.commutes, AlgHom.commutes]⟩ }
  have hle : cycField N ≤ eqSub := by
    rw [cycField, IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact ⟨IntermediateField.mem_adjoin_simple_self ℚ (zetaN N), hgen⟩
  intro x
  rcases hle x.2 with ⟨_, hfx⟩
  exact hfx

/-- Distinct primitive `NonCriticalIndex` pairs of the same weight `k` inflate to distinct
characters of `(ℤ/Dℤ)ˣ`. -/
private lemma inflated_chars_injective
    {D : ℕ} [NeZero D]
    {idx₁ idx₂ : NonCriticalIndex}
    (hk : idx₁.k = idx₂.k)
    (h1 : idx₁.N ∣ D) (h2 : idx₂.N ∣ D)
    (heq : (fun b : (ZMod D)ˣ => dirCharToQbar (DirichletCharacter.changeLevel h1 idx₁.χ) b) =
           (fun b : (ZMod D)ˣ => dirCharToQbar (DirichletCharacter.changeLevel h2 idx₂.χ) b)) :
    idx₁ = idx₂ := by
  have hch : DirichletCharacter.changeLevel h1 idx₁.χ = DirichletCharacter.changeLevel h2 idx₂.χ := by
    apply MulChar.ext
    intro u
    exact congrArg Subtype.val (congrFun heq u)
  have hN : idx₁.N = idx₂.N := by
    have hc1 : (DirichletCharacter.changeLevel h1 idx₁.χ).conductor = idx₁.N := by
      rw [DirichletCharacter.conductor_changeLevel]; exact idx₁.hnc.2.1
    have hc2 : (DirichletCharacter.changeLevel h2 idx₂.χ).conductor = idx₂.N := by
      rw [DirichletCharacter.conductor_changeLevel]; exact idx₂.hnc.2.1
    rw [← hc1, hch, hc2]
  rcases idx₁ with ⟨k₁, N₁, hN₁, χ₁, hnc₁⟩
  rcases idx₂ with ⟨k₂, N₂, hN₂, χ₂, hnc₂⟩
  dsimp only at hk hN hch h1 h2
  subst hk
  subst hN
  have hinst : hN₁ = hN₂ := Subsingleton.elim _ _
  subst hinst
  have hχ : χ₁ = χ₂ := DirichletCharacter.changeLevel_injective h1 hch
  subst hχ
  rfl

/-- `LinearMap.baseChange Qbar f` is injective whenever `f : V₁ →ₗ[ℚ] V₂` is injective (using a
`ℚ`-basis of `Qbar`). -/
theorem baseChangeQbar_injective
    {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂]
    (f : V₁ →ₗ[ℚ] V₂) (hf : Function.Injective f) :
    Function.Injective (f.baseChange Qbar) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ Qbar
  let proj : ∀ {V : Type} [AddCommGroup V] [Module ℚ V],
      (Module.Basis.ofVectorSpaceIndex ℚ Qbar) → (Qbar ⊗[ℚ] V) →ₗ[ℚ] V :=
    fun b => TensorProduct.lift
      { toFun := fun c => (B.repr c b) • LinearMap.id
        map_add' := fun c₁ c₂ => by ext v; simp [add_smul]
        map_smul' := fun r c => by ext v; simp [mul_smul] }
  have hcomm : ∀ (b : Module.Basis.ofVectorSpaceIndex ℚ Qbar) (z : Qbar ⊗[ℚ] V₁),
      proj b (f.baseChange Qbar z) = f (proj b z) := by
    intro b z
    induction z using TensorProduct.inductionOn with
    | tmul c v => simp [proj, LinearMap.baseChange_tmul, map_smul]
    | add x y hx hy => simp [map_add, hx, hy]
  have hex : ∀ z : Qbar ⊗[ℚ] V₁, ∃ T : Finset (Module.Basis.ofVectorSpaceIndex ℚ Qbar),
      z = ∑ b ∈ T, B b ⊗ₜ[ℚ] proj b z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c v =>
      refine ⟨(B.repr c).support, ?_⟩
      have hc : c = ∑ b ∈ (B.repr c).support, (B.repr c b) • B b :=
        (B.linearCombination_repr c).symm
      conv_lhs => rw [hc, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      have hp_val : proj b (c ⊗ₜ[ℚ] v) = (B.repr c b) • v := by
        simp [proj]
      rw [hp_val, TensorProduct.smul_tmul]
    | add x y hx hy =>
      rcases hx with ⟨Tx, hTx⟩; rcases hy with ⟨Ty, hTy⟩
      refine ⟨Tx ∪ Ty, ?_⟩
      have hx' : x = ∑ b ∈ Tx ∪ Ty, B b ⊗ₜ[ℚ] proj b x := by
        conv_lhs => rw [hTx]
        refine Finset.sum_subset (s₁ := Tx) (s₂ := Tx ∪ Ty) Finset.subset_union_left (fun b _ hnot => ?_)
        have h0 : proj b x = 0 := by
          rw [hTx, map_sum]
          refine Finset.sum_eq_zero (fun b' hb' => ?_)
          have hne : b' ≠ b := fun h => hnot (h ▸ hb')
          simp [proj, B.repr_self, Finsupp.single_eq_of_ne hne.symm]
        rw [h0, TensorProduct.tmul_zero]
      have hy' : y = ∑ b ∈ Tx ∪ Ty, B b ⊗ₜ[ℚ] proj b y := by
        conv_lhs => rw [hTy]
        refine Finset.sum_subset (s₁ := Ty) (s₂ := Tx ∪ Ty) Finset.subset_union_right (fun b _ hnot => ?_)
        have h0 : proj b y = 0 := by
          rw [hTy, map_sum]
          refine Finset.sum_eq_zero (fun b' hb' => ?_)
          have hne : b' ≠ b := fun h => hnot (h ▸ hb')
          simp [proj, B.repr_self, Finsupp.single_eq_of_ne hne.symm]
        rw [h0, TensorProduct.tmul_zero]
      conv_lhs => rw [hx', hy']
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun b _ => by rw [map_add, TensorProduct.tmul_add])
  have hrecon : ∀ z : Qbar ⊗[ℚ] V₁, (∀ b, proj b z = 0) → z = 0 := by
    intro z hz
    rcases hex z with ⟨T, hT⟩
    rw [hT]
    refine Finset.sum_eq_zero (fun b _ => by rw [hz b, TensorProduct.tmul_zero])
  intro x y hxy
  suffices h0 : x - y = 0 from sub_eq_zero.mp h0
  refine hrecon (x - y) (fun b => ?_)
  apply hf
  rw [← hcomm b, map_sub, hxy, sub_self, map_zero, map_zero]

/-! ## Proof of Theorem 1.1 (`thm:dirichlet`) and Corollaries 1.1(1) & 1.1(2) -/

/-- A family `f : α → A` is algebraically independent over `K` iff every finite restriction
`s : Finset α` is algebraically independent over `K`. -/
theorem algebraicIndependent_iff_finset
    {K A α : Type*} [CommRing K] [CommRing A] [Algebra K A] {f : α → A} :
    AlgebraicIndependent K f ↔
      ∀ s : Finset α, AlgebraicIndependent K (fun i : s => f i.1) := by
  constructor
  · intro hf s
    exact hf.comp Subtype.val Subtype.val_injective
  · intro hfin
    rw [algebraicIndependent_iff]
    intro p hp
    classical
    let s : Finset α := p.support.biUnion Finsupp.support
    let g : α → MvPolynomial s K := fun i => if hi : i ∈ s then MvPolynomial.X ⟨i, hi⟩ else 0
    let p_s : MvPolynomial s K := MvPolynomial.aeval g p
    have hren : MvPolynomial.rename (Subtype.val : s → α) p_s = p := by
      have hp_sum : p = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) := p.as_sum
      dsimp only [p_s]
      conv_lhs => rw [hp_sum]
      conv_rhs => rw [hp_sum]
      simp only [map_sum]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      simp only [MvPolynomial.aeval_monomial, map_mul, MvPolynomial.algebraMap_eq,
        MvPolynomial.rename_C, map_finsuppProd, map_pow]
      conv_rhs => rw [MvPolynomial.monomial_eq]
      congr 1
      change ∏ i ∈ d.support, (MvPolynomial.rename (Subtype.val : s → α) (g i)) ^ d i =
        ∏ i ∈ d.support, (MvPolynomial.X i) ^ d i
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have his : i ∈ s := Finset.mem_biUnion.mpr ⟨d, hd, hi⟩
      simp [g, his]
    have hp_s_zero : MvPolynomial.aeval (fun i : s => f i.1) p_s = 0 := by
      have hcomp : MvPolynomial.aeval (fun i : s => f i.1) p_s =
          MvPolynomial.aeval f (MvPolynomial.rename Subtype.val p_s) := by
        rw [MvPolynomial.aeval_rename]; rfl
      rw [hcomp, hren, hp]
    have hp_s_eq0 : p_s = 0 := algebraicIndependent_iff.mp (hfin s) p_s hp_s_zero
    rw [← hren, hp_s_eq0, map_zero]

/-- Complete proof of **Theorem 1.1 (`thm:dirichlet`)**:
The full indexed set `𝒮_Dir` is algebraically independent over `ℚ̄`. -/
theorem thm_1_1_dirichlet_independence_proved
    (E : MotivicExtSystem)
    (hGoe : CompanionGoe26aInput E)
    (hD : DirichletMotivicInput E) :
    AlgebraicIndependent Qbar SDirIndex.val := by
  classical
  rw [algebraicIndependent_iff_finset]
  intro s
  let sPrimes : Finset {n : ℕ // Nat.Prime n} :=
    s.filterMap (fun x => match x with | .logPrime p => some p | _ => none)
      (fun a b c ha hb => by cases a <;> cases b <;> simp_all)
  let sL : Finset NonCriticalIndex :=
    s.filterMap (fun x => match x with | .lValue idx => some idx | _ => none)
      (fun a b c ha hb => by cases a <;> cases b <;> simp_all)
  let D : ℕ := sL.lcm (fun idx => idx.N)
  have hD_pos : 0 < D := by
    have hne : D ≠ 0 := by
      rw [Finset.lcm_ne_zero_iff]
      intro idx _
      exact NeZero.ne idx.N
    exact Nat.pos_of_ne_zero hne
  have : NeZero D := ⟨hD_pos.ne'⟩
  have hND : ∀ idx ∈ sL, idx.N ∣ D := fun idx hidx => Finset.dvd_lcm hidx
  let S : Finset ℕ := (if sPrimes.Nonempty then {1} else ∅) ∪ sL.image NonCriticalIndex.k
  have hS : ∀ k ∈ S, 1 ≤ k := by
    intro k hk
    rw [Finset.mem_union] at hk
    rcases hk with h1 | h2
    · split_ifs at h1 <;> simp_all
    · rcases Finset.mem_image.mp h2 with ⟨idx, _, rfl⟩
      exact idx.hnc.1
  have hlem32 : ∀ idx : NonCriticalIndex,
      ∃ v : Qbar ⊗[ℚ] E.V (cycField idx.N) idx.k,
        v ≠ 0 ∧
        (∀ b : (ZMod idx.N)ˣ,
          E.galActQbar (cycField idx.N) idx.k (hD.sigmaCyc idx.N b) v =
            dirCharToQbar idx.χ b • v) ∧
        ModTkQbar idx.k (E.zPerQbar (cycField idx.N) idx.k v)
          (gaussSumC (conjChar idx.χ) * idx.val) :=
    fun idx => lemma_3_2_galois_nonvanishing_proved E hD idx.k idx.χ idx.hnc
  choose vRaw hvRaw_ne hvRaw_eig hvRaw_per using hlem32
  let uP : {n : ℕ // Nat.Prime n} → (⊥ : IntermediateField ℚ ℂ)ˣ := fun p =>
    Units.mk0 (algebraMap ℚ (⊥ : IntermediateField ℚ ℂ) (p.1 : ℚ))
      (by
        intro h0
        have : (p.1 : ℚ) = 0 := (algebraMap ℚ (⊥ : IntermediateField ℚ ℂ)).injective (by simpa using h0)
        exact p.2.ne_zero (Nat.cast_eq_zero.mp this))
  let ι' : S → Type := fun k =>
    {p : {n : ℕ // Nat.Prime n} // p ∈ sPrimes ∧ k.1 = 1} ⊕
    {idx : NonCriticalIndex // idx ∈ sL ∧ idx.k = k.1}
  have hfin_ι' : ∀ k : S, Finite (ι' k) := fun k => by
    have : Finite {p : {n : ℕ // Nat.Prime n} // p ∈ sPrimes ∧ k.1 = 1} :=
      Finite.of_injective (f := fun x : {p : {n : ℕ // Nat.Prime n} // p ∈ sPrimes ∧ k.1 = 1} =>
        (⟨x.1, x.2.1⟩ : {p // p ∈ sPrimes}))
        (fun a b h => Subtype.ext (congrArg (Subtype.val : {p // p ∈ sPrimes} → _) h))
    have : Finite {idx : NonCriticalIndex // idx ∈ sL ∧ idx.k = k.1} :=
      Finite.of_injective (f := fun x : {idx : NonCriticalIndex // idx ∈ sL ∧ idx.k = k.1} =>
        (⟨x.1, x.2.1⟩ : {idx // idx ∈ sL}))
        (fun a b h => Subtype.ext (congrArg (Subtype.val : {idx // idx ∈ sL} → _) h))
    exact inferInstance
  let vec : (k : S) → ι' k → Qbar ⊗[ℚ] E.V (cycField D) k.1 := fun k =>
    Sum.elim
      (fun p =>
        p.2.2.symm ▸
          ((1 : Qbar) ⊗ₜ[ℚ]
            (E.baseChange (F₁ := (⊥ : IntermediateField ℚ ℂ)) (F₂ := cycField D) bot_le 1
              (Multiplicative.toAdd (hD.kummer ⊥ (uP p.1))))))
      (fun idx =>
        idx.2.2 ▸
          (E.baseChangeQbar (cycField_le_of_dvd (hND idx.1 idx.2.1)) idx.1.k (vRaw idx.1)))
  have hbase_eig : ∀ (idx : NonCriticalIndex) (hmem : idx ∈ sL) (b : (ZMod D)ˣ),
      E.galActQbar (cycField D) idx.k (hD.sigmaCyc D b)
        (E.baseChangeQbar (cycField_le_of_dvd (hND idx hmem)) idx.k (vRaw idx)) =
      dirCharToQbar (DirichletCharacter.changeLevel (hND idx hmem) idx.χ) b •
        (E.baseChangeQbar (cycField_le_of_dvd (hND idx hmem)) idx.k (vRaw idx)) := by
    intro idx hmem b
    have hcomm : ∀ z : Qbar ⊗[ℚ] E.V (cycField idx.N) idx.k,
        E.galActQbar (cycField D) idx.k (hD.sigmaCyc D b)
          (E.baseChangeQbar (cycField_le_of_dvd (hND idx hmem)) idx.k z) =
        E.baseChangeQbar (cycField_le_of_dvd (hND idx hmem)) idx.k
          (E.galActQbar (cycField idx.N) idx.k (hD.sigmaCyc idx.N (ZMod.unitsMap (hND idx hmem) b)) z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul c w =>
        simp only [MotivicExtSystem.galActQbar, MotivicExtSystem.baseChangeQbar,
          LinearMap.baseChange_tmul, LinearEquiv.coe_coe]
        congr 1
        exact E.galAct_baseChange (cycField_le_of_dvd (hND idx hmem)) idx.k
          (hD.sigmaCyc D b) (hD.sigmaCyc idx.N (ZMod.unitsMap (hND idx hmem) b))
          (sigmaCyc_restrict hD (hND idx hmem) b) w
      | add x y hx hy => simp [map_add, hx, hy]
    rw [hcomm (vRaw idx), hvRaw_eig idx (ZMod.unitsMap (hND idx hmem) b), map_smul]
    congr 1
    apply Subtype.ext
    change idx.χ (ZMod.unitsMap (hND idx hmem) b) =
      (DirichletCharacter.changeLevel (hND idx hmem) idx.χ) b
    have htu := congrArg Units.val
      (DFunLike.congr_fun (DirichletCharacter.changeLevel_toUnitHom (χ := idx.χ) (hND idx hmem)) b)
    simpa [MulChar.coe_toUnitHom] using htu.symm
  have hvec_li : ∀ k : S, LinearIndependent Qbar (vec k) := by
    intro k
    let act : (ZMod D)ˣ →* (Qbar ⊗[ℚ] E.V (cycField D) k.1 →ₗ[Qbar] Qbar ⊗[ℚ] E.V (cycField D) k.1) :=
      { toFun := fun b => E.galActQbar (cycField D) k.1 (hD.sigmaCyc D b)
        map_one' := by
          apply LinearMap.ext; intro z
          induction z using TensorProduct.inductionOn with
          | tmul c w =>
            change (E.galAct (cycField D) k.1 (hD.sigmaCyc D 1)).toLinearMap.baseChange Qbar (c ⊗ₜ[ℚ] w) =
              c ⊗ₜ[ℚ] w
            rw [LinearMap.baseChange_tmul, map_one, map_one]
            rfl
          | add x y hx hy =>
            change E.galActQbar (cycField D) k.1 (hD.sigmaCyc D 1) (x + y) = x + y
            rw [map_add]; exact congrArg₂ (· + ·) hx hy
        map_mul' := fun b₁ b₂ => by
          apply LinearMap.ext; intro z
          induction z using TensorProduct.inductionOn with
          | tmul c w =>
            change (E.galAct (cycField D) k.1 (hD.sigmaCyc D (b₁ * b₂))).toLinearMap.baseChange Qbar (c ⊗ₜ[ℚ] w) =
              (E.galAct (cycField D) k.1 (hD.sigmaCyc D b₁)).toLinearMap.baseChange Qbar
                ((E.galAct (cycField D) k.1 (hD.sigmaCyc D b₂)).toLinearMap.baseChange Qbar (c ⊗ₜ[ℚ] w))
            rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
              map_mul, map_mul]
            rfl
          | add x y hx hy =>
            change E.galActQbar (cycField D) k.1 (hD.sigmaCyc D (b₁ * b₂)) (x + y) =
              E.galActQbar (cycField D) k.1 (hD.sigmaCyc D b₁)
                (E.galActQbar (cycField D) k.1 (hD.sigmaCyc D b₂) (x + y))
            rw [map_add, map_add, map_add]
            exact congrArg₂ (· + ·) hx hy }
    let u_k : {p : {n : ℕ // Nat.Prime n} // p ∈ sPrimes ∧ k.1 = 1} → Qbar ⊗[ℚ] E.V (cycField D) k.1 :=
      fun p => p.2.2.symm ▸
        ((1 : Qbar) ⊗ₜ[ℚ]
          (E.baseChange (F₁ := (⊥ : IntermediateField ℚ ℂ)) (F₂ := cycField D) bot_le 1
            (Multiplicative.toAdd (hD.kummer ⊥ (uP p.1)))))
    let v_k : {idx : NonCriticalIndex // idx ∈ sL ∧ idx.k = k.1} → Qbar ⊗[ℚ] E.V (cycField D) k.1 :=
      fun idx => idx.2.2 ▸
        (E.baseChangeQbar (cycField_le_of_dvd (hND idx.1 idx.2.1)) idx.1.k (vRaw idx.1))
    let ψ_k : {idx : NonCriticalIndex // idx ∈ sL ∧ idx.k = k.1} → ((ZMod D)ˣ → Qbar) :=
      fun idx b => dirCharToQbar (DirichletCharacter.changeLevel (hND idx.1 idx.2.1) idx.1.χ) b
    have hv_ne : ∀ idx, v_k idx ≠ 0 := by
      rintro ⟨idx, hmem, hk_eq⟩
      rcases k with ⟨k0, hkS⟩
      dsimp only at hk_eq
      subst hk_eq
      intro h0
      have hinj := baseChangeQbar_injective
        (E.baseChange (cycField_le_of_dvd (hND idx hmem)) idx.k)
        (E.baseChange_injective _ _)
      have : vRaw idx = 0 := hinj (by simpa [v_k, MotivicExtSystem.baseChangeQbar] using h0)
      exact hvRaw_ne idx this
    have hv_eig : ∀ idx b, act b (v_k idx) = ψ_k idx b • v_k idx := by
      rintro ⟨idx, hmem, hk_eq⟩ b
      rcases k with ⟨k0, hkS⟩
      dsimp only at hk_eq
      subst hk_eq
      exact hbase_eig idx hmem b
    have hψ_inj : Function.Injective ψ_k := by
      intro ⟨idx₁, hm₁, hk₁⟩ ⟨idx₂, hm₂, hk₂⟩ heq
      apply Subtype.ext
      exact inflated_chars_injective (hk₁.trans hk₂.symm) (hND idx₁ hm₁) (hND idx₂ hm₂) heq
    by_cases hk1 : k.1 = 1
    · have hu_li : LinearIndependent Qbar u_k := by
        rcases k with ⟨k0, hkS⟩
        dsimp only at hk1
        subst hk1
        have hrat_li := kummer_primes_linearIndependent E hD
        have hrat_sub : LinearIndependent ℚ (fun p : {p : {n : ℕ // Nat.Prime n} // p ∈ sPrimes ∧ (1 : ℕ) = 1} =>
            E.baseChange (F₁ := (⊥ : IntermediateField ℚ ℂ)) (F₂ := cycField D) bot_le 1
              (Multiplicative.toAdd (hD.kummer ⊥ (uP p.1)))) := by
          have h1 : LinearIndependent ℚ (fun p : {p : {n : ℕ // Nat.Prime n} // p ∈ sPrimes ∧ (1 : ℕ) = 1} =>
              Multiplicative.toAdd (hD.kummer ⊥ (uP p.1))) :=
            hrat_li.comp Subtype.val Subtype.val_injective
          exact h1.map' (E.baseChange bot_le 1) (LinearMap.ker_eq_bot.mpr (E.baseChange_injective bot_le 1))
        rw [linearIndependent_iff']
        intro t f hf p hp
        let B := Module.Basis.ofVectorSpace ℚ Qbar
        suffices hcoord : ∀ b, B.repr (f p) b = 0 by
          have : B.repr (f p) = 0 := Finsupp.ext hcoord
          exact B.repr.injective (by simpa using this)
        intro b
        let proj : (Qbar ⊗[ℚ] E.V (cycField D) 1) →ₗ[ℚ] E.V (cycField D) 1 :=
          TensorProduct.lift
            { toFun := fun c => (B.repr c b) • LinearMap.id
              map_add' := fun c₁ c₂ => by ext x; simp [add_smul]
              map_smul' := fun r c => by ext x; simp [mul_smul] }
        have hproj0 : ∑ q ∈ t, (B.repr (f q) b) •
            (E.baseChange (F₁ := (⊥ : IntermediateField ℚ ℂ)) (F₂ := cycField D) bot_le 1
              (Multiplicative.toAdd (hD.kummer ⊥ (uP q.1)))) = 0 := by
          have h := congrArg proj hf
          rw [map_zero, map_sum] at h
          rw [← h]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          change (B.repr (f q) b) • _ = proj (f q • ((1 : Qbar) ⊗ₜ[ℚ] _))
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          simp [proj]
        exact linearIndependent_iff'.mp hrat_sub t (fun q => B.repr (f q) b) hproj0 p hp
      have hu_triv : ∀ p b, act b (u_k p) = u_k p := by
        intro ⟨p, hp, hkp⟩ b
        rcases k with ⟨k0, hkS⟩
        dsimp only at hk1 hkp
        subst hk1
        change E.galActQbar (cycField D) 1 (hD.sigmaCyc D b)
          ((1 : Qbar) ⊗ₜ[ℚ] E.baseChange (F₁ := (⊥ : IntermediateField ℚ ℂ)) (F₂ := cycField D)
            bot_le 1 (Multiplicative.toAdd (hD.kummer ⊥ (uP p)))) = _
        simp only [MotivicExtSystem.galActQbar, LinearMap.baseChange_tmul, LinearEquiv.coe_coe]
        congr 1
        have hfix : ∀ x : (⊥ : IntermediateField ℚ ℂ),
            (hD.sigmaCyc D b ⟨x.1, (bot_le : (⊥ : IntermediateField ℚ ℂ) ≤ cycField D) x.2⟩).1 =
              ((AlgEquiv.refl (R := ℚ) (A₁ := (⊥ : IntermediateField ℚ ℂ))) x).1 := by
          intro ⟨x, hx⟩
          rw [IntermediateField.mem_bot] at hx
          rcases hx with ⟨q, rfl⟩
          change (hD.sigmaCyc D b (algebraMap ℚ (cycField D) q)).1 = (q : ℂ)
          rw [AlgEquiv.commutes]
          rfl
        have hgal := E.galAct_baseChange (F₁ := (⊥ : IntermediateField ℚ ℂ)) (F₂ := cycField D)
          bot_le 1 (hD.sigmaCyc D b) (AlgEquiv.refl (R := ℚ) (A₁ := (⊥ : IntermediateField ℚ ℂ))) hfix
          (Multiplicative.toAdd (hD.kummer ⊥ (uP p)))
        have hrefl1 : E.galAct (⊥ : IntermediateField ℚ ℂ) 1
            (AlgEquiv.refl (R := ℚ) (A₁ := (⊥ : IntermediateField ℚ ℂ))) = 1 := map_one _
        rw [hrefl1] at hgal
        exact hgal
      have hψ_nontriv : ∀ idx : {idx : NonCriticalIndex // idx ∈ sL ∧ idx.k = k.1},
          ψ_k idx ≠ fun _ => 1 := by
        intro ⟨idx, hmem, hidxk⟩ htriv
        have hch1 : DirichletCharacter.changeLevel (hND idx hmem) idx.χ = 1 := by
          apply MulChar.ext
          intro u
          have hu := congrArg Subtype.val (congrFun htriv u)
          change (DirichletCharacter.changeLevel (hND idx hmem) idx.χ) u = 1 at hu
          rw [hu, MulChar.one_apply u.isUnit]
        have hc1 : idx.N = 1 := by
          have hc : (DirichletCharacter.changeLevel (hND idx hmem) idx.χ).conductor = idx.χ.conductor :=
            DirichletCharacter.conductor_changeLevel idx.χ (hND idx hmem)
          rw [hch1, DirichletCharacter.conductor_one] at hc
          exact idx.hnc.2.1.symm.trans hc.symm
        exact idx.hnc.2.2.1 ⟨hidxk.trans hk1, hc1⟩
      exact linearIndependent_trivial_union_nontrivial act u_k hu_li hu_triv ψ_k v_k hv_ne hv_eig
        hψ_nontriv hψ_inj
    · have hLempty : IsEmpty {p : {n : ℕ // Nat.Prime n} // p ∈ sPrimes ∧ k.1 = 1} :=
        ⟨fun p => hk1 p.2.2⟩
      have hv_li := linearIndependent_eigenvectors act ψ_k v_k hv_ne hv_eig hψ_inj
      have heq : vec k = v_k ∘ (Equiv.emptySum _ _).toFun := by
        ext x
        rcases x with p | idx
        · exact hLempty.elim p
        · rfl
      rw [heq]
      exact hv_li.comp _ (Equiv.emptySum _ _).injective
  let α : (k : S) → ι' k → ℂ := fun k =>
    Sum.elim
      (fun p => Complex.log (p.1.1 : ℂ))
      (fun idx => gaussSumC (conjChar idx.1.χ) * idx.1.val)
  have hα : ∀ (k : S) (i : ι' k), ModTkQbar k.1 (α k i) (E.zPerQbar (cycField D) k.1 (vec k i)) := by
    intro k i
    rcases i with ⟨p, hp, hkp⟩ | ⟨idx, hmem, hidxk⟩
    · rcases k with ⟨k0, hkS⟩
      dsimp only at hkp
      subst hkp
      have h1 : E.zPerQbar (cycField D) 1 (vec ⟨1, hkS⟩ (Sum.inl ⟨p, hp, rfl⟩)) =
          E.zPer (cycField D) 1
            (E.baseChange (F₁ := (⊥ : IntermediateField ℚ ℂ)) (F₂ := cycField D) bot_le 1
              (Multiplicative.toAdd (hD.kummer ⊥ (uP p)))) := by
        simp [vec, MotivicExtSystem.zPerQbar]
      rw [h1]
      have hbc := modTkQ_toQbar (E.baseChange_period (F₁ := (⊥ : IntermediateField ℚ ℂ))
        (F₂ := cycField D) bot_le 1 (Multiplicative.toAdd (hD.kummer ⊥ (uP p))))
      have hkper := modTkQ_toQbar (hD.kummer_period ⊥ (uP p))
      have huval : ((uP p : (⊥ : IntermediateField ℚ ℂ)) : ℂ) = (p.1 : ℂ) := by simp [uP]
      rw [huval] at hkper
      exact modTkQbar_symm (modTkQbar_trans hbc hkper)
    · rcases k with ⟨k0, hkS⟩
      dsimp only at hidxk
      subst hidxk
      have hbcQbar : ModTkQbar idx.k
          (E.zPerQbar (cycField D) idx.k (E.baseChangeQbar (cycField_le_of_dvd (hND idx hmem)) idx.k (vRaw idx)))
          (E.zPerQbar (cycField idx.N) idx.k (vRaw idx)) := by
        induction (vRaw idx) using TensorProduct.inductionOn with
        | tmul c w =>
          simp only [MotivicExtSystem.baseChangeQbar, LinearMap.baseChange_tmul,
            MotivicExtSystem.zPerQbar, TensorProduct.AlgebraTensorModule.lift_tmul,
            LinearMap.coe_mk, AddHom.coe_mk]
          exact modTkQbar_mul_left c (modTkQ_toQbar
            (E.baseChange_period (cycField_le_of_dvd (hND idx hmem)) idx.k w))
        | add x y hx hy =>
          rw [map_add, map_add, map_add]
          rcases hx with ⟨c1, hc1⟩; rcases hy with ⟨c2, hc2⟩
          refine ⟨c1 + c2, ?_⟩
          change (E.zPerQbar (cycField D) idx.k (E.baseChangeQbar _ idx.k x) +
              E.zPerQbar (cycField D) idx.k (E.baseChangeQbar _ idx.k y)) -
              (E.zPerQbar (cycField idx.N) idx.k x + E.zPerQbar (cycField idx.N) idx.k y) =
            ((c1 : ℂ) + (c2 : ℂ)) * T_const ^ idx.k
          calc _ = (E.zPerQbar (cycField D) idx.k (E.baseChangeQbar _ idx.k x) -
                      E.zPerQbar (cycField idx.N) idx.k x) +
                   (E.zPerQbar (cycField D) idx.k (E.baseChangeQbar _ idx.k y) -
                      E.zPerQbar (cycField idx.N) idx.k y) := by ring
            _ = (c1 : ℂ) * T_const ^ idx.k + (c2 : ℂ) * T_const ^ idx.k := by rw [hc1, hc2]
            _ = ((c1 : ℂ) + (c2 : ℂ)) * T_const ^ idx.k := by ring
      have hv_eq : vec ⟨idx.k, hkS⟩ (Sum.inr ⟨idx, hmem, rfl⟩) =
          E.baseChangeQbar (cycField_le_of_dvd (hND idx hmem)) idx.k (vRaw idx) := rfl
      rw [hv_eq]
      exact modTkQbar_symm (modTkQbar_trans hbcQbar (hvRaw_per idx))
  let lam : (k : S) → ι' k → Qbar := fun k =>
    Sum.elim
      (fun _ => 1)
      (fun idx => (⟨gaussSumC (conjChar idx.1.χ), gaussSumC_mem_Qbar (conjChar idx.1.χ)⟩ : Qbar)⁻¹)
  have hlam : ∀ (k : S) (i : ι' k), lam k i ≠ 0 := by
    intro k i
    rcases i with _ | idx
    · exact one_ne_zero
    · exact inv_ne_zero (fun h0 => gaussSumC_ne_zero idx.1.hnc.2.1 (congrArg Subtype.val h0))
  have hMain := lemma_2_1_prim_criterion_proved E hGoe (cycField D) S hS ι' vec hvec_li α hα lam hlam
    (fun _ _ => 0)
  let emb : s → Option ((k : S) × ι' k) := fun x =>
    match hx : x.1 with
    | .pi => none
    | .logPrime p =>
      have hpS : p ∈ sPrimes := by
        rw [Finset.mem_filterMap]; exact ⟨x.1, x.2, by simp [hx]⟩
      have h1S : (1 : ℕ) ∈ S := by
        apply Finset.mem_union_left
        have hne : sPrimes.Nonempty := ⟨p, hpS⟩
        simp only [hne, ↓reduceIte, Finset.mem_singleton]
      some ⟨⟨1, h1S⟩, Sum.inl ⟨p, hpS, rfl⟩⟩
    | .lValue idx =>
      have hidxL : idx ∈ sL := by
        rw [Finset.mem_filterMap]; exact ⟨x.1, x.2, by simp [hx]⟩
      have hkS : idx.k ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hidxL)
      some ⟨⟨idx.k, hkS⟩, Sum.inr ⟨idx, hidxL, rfl⟩⟩
  have hemb_inj : Function.Injective emb := by
    intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
    apply Subtype.ext
    -- Recover the original SDirIndex directly from Option ((k : S) × ι' k)!
    let dec : Option ((k : S) × ι' k) → SDirIndex := fun o =>
      Option.elim o SDirIndex.pi (fun p => Sum.elim (fun q => SDirIndex.logPrime q.1)
        (fun idx => SDirIndex.lValue idx.1) p.2)
    have hdec : ∀ y : s, dec (emb y) = y.1 := by
      rintro ⟨y, hy⟩
      cases y <;> rfl
    calc x₁ = dec (emb ⟨x₁, hx₁⟩) := (hdec ⟨x₁, hx₁⟩).symm
      _ = dec (emb ⟨x₂, hx₂⟩) := congrArg dec heq
      _ = x₂ := hdec ⟨x₂, hx₂⟩
  have hval_eq : (fun x : s => SDirIndex.val x.1) =
      (fun o : Option ((k : S) × ι' k) =>
        Option.elim o (Real.pi : ℂ)
          (fun p => (lam p.1 p.2 : ℂ) * α p.1 p.2 + (0 : Qbar) * T_const ^ p.1.1)) ∘ emb := by
    ext ⟨x, hx⟩
    cases x with
    | pi => simp [emb, SDirIndex.val]
    | logPrime p => simp [emb, SDirIndex.val, lam, α]
    | lValue idx =>
      simp only [Function.comp_apply, emb, Option.elim_some, SDirIndex.val, lam, α,
        Sum.elim_inr, ZeroMemClass.coe_zero, zero_mul, add_zero]
      change idx.val = (gaussSumC (conjChar idx.χ))⁻¹ * (gaussSumC (conjChar idx.χ) * idx.val)
      rw [inv_mul_cancel_left₀ (gaussSumC_ne_zero idx.hnc.2.1)]
  rw [hval_eq]
  exact hMain.comp emb hemb_inj

/-- Any single element of an algebraically independent family over a field `K` is transcendental
over `K`. -/
theorem algebraicIndependent_transcendental_at
    {K A ι : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    {f : ι → A} (hf : AlgebraicIndependent K f) (i : ι) :
    Transcendental K (f i) := by
  rw [transcendental_iff_injective]
  intro p₁ p₂ h
  have hsub : Polynomial.aeval (f i) (p₁ - p₂) = 0 := by rw [map_sub, h, sub_self]
  suffices h0 : p₁ - p₂ = 0 from sub_eq_zero.mp h0
  let q : MvPolynomial ι K := Polynomial.aeval (MvPolynomial.X i) (p₁ - p₂)
  have hq : MvPolynomial.aeval f q = 0 := by
    have hcomm : MvPolynomial.aeval f q = Polynomial.aeval (f i) (p₁ - p₂) := by
      dsimp only [q]
      rw [← Polynomial.aeval_algHom_apply]
      simp
    rw [hcomm, hsub]
  have hq0 : q = 0 := algebraicIndependent_iff.mp hf q hq
  -- Evaluating q at `j ↦ if j = i then X else 0` recovers `p₁ - p₂`
  classical
  have hrec : MvPolynomial.aeval (fun j : ι => if j = i then Polynomial.X else (0 : Polynomial K)) q =
      p₁ - p₂ := by
    dsimp only [q]
    rw [← Polynomial.aeval_algHom_apply]
    simp [Polynomial.aeval_X_left]
  rw [hq0, map_zero] at hrec
  exact hrec.symm

/-- Complete proof of **Theorem 1.1(1)** (Catalan's constant `G = L(2, χ_{-4})`). -/
theorem thm_1_1_part1_catalan_proved
    (E : MotivicExtSystem)
    (hGoe : CompanionGoe26aInput E)
    (hD : DirichletMotivicInput E) :
    chiNeg4.IsPrimitive ∧
    catalanG = chiNeg4.LFunction 2 ∧
    Transcendental Qbar catalanG ∧
    (∃ idx : NonCriticalIndex, idx.val = catalanG ∧ AlgebraicIndependent Qbar SDirIndex.val) := by
  have hInd := thm_1_1_dirichlet_independence_proved E hGoe hD
  let catIdx : NonCriticalIndex := ⟨2, 4, ⟨by norm_num⟩, chiNeg4, chiNeg4_nonCritical⟩
  have hcatVal : catIdx.val = catalanG := catalanG_eq_LFunction.symm
  have htrans : Transcendental Qbar catalanG := by
    rw [← hcatVal]
    exact algebraicIndependent_transcendental_at hInd (SDirIndex.lValue catIdx)
  exact ⟨chiNeg4_isPrimitive, catalanG_eq_LFunction, htrans, ⟨catIdx, hcatVal, hInd⟩⟩

/-- Every element of `QbarPi = Qbar(π)` is a quotient `num(π) / den(π)` with `num, den ∈ Qbar[X]`
and `den(π) ≠ 0`. -/
private lemma mem_QbarPi_exists_poly_frac (c : QbarPi) :
    ∃ (num den : Polynomial Qbar),
      Polynomial.aeval (Real.pi : ℂ) den ≠ 0 ∧
      (c : ℂ) * Polynomial.aeval (Real.pi : ℂ) den = Polynomial.aeval (Real.pi : ℂ) num := by
  let fracSub : IntermediateField Qbar ℂ :=
    { carrier := {z : ℂ | ∃ (num den : Polynomial Qbar),
        Polynomial.aeval (Real.pi : ℂ) den ≠ 0 ∧
        z * Polynomial.aeval (Real.pi : ℂ) den = Polynomial.aeval (Real.pi : ℂ) num}
      mul_mem' := fun {x y} hx hy => by
        rcases hx with ⟨n₁, d₁, hd₁, h₁⟩; rcases hy with ⟨n₂, d₂, hd₂, h₂⟩
        refine ⟨n₁ * n₂, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_⟩
        rw [map_mul, map_mul]
        calc x * y * (Polynomial.aeval (Real.pi : ℂ) d₁ * Polynomial.aeval (Real.pi : ℂ) d₂)
            = (x * Polynomial.aeval (Real.pi : ℂ) d₁) * (y * Polynomial.aeval (Real.pi : ℂ) d₂) := by ring
          _ = Polynomial.aeval (Real.pi : ℂ) n₁ * Polynomial.aeval (Real.pi : ℂ) n₂ := by rw [h₁, h₂]
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := fun {x y} hx hy => by
        rcases hx with ⟨n₁, d₁, hd₁, h₁⟩; rcases hy with ⟨n₂, d₂, hd₂, h₂⟩
        refine ⟨n₁ * d₂ + n₂ * d₁, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_⟩
        rw [map_mul, map_add, map_mul, map_mul]
        calc (x + y) * (Polynomial.aeval (Real.pi : ℂ) d₁ * Polynomial.aeval (Real.pi : ℂ) d₂)
            = (x * Polynomial.aeval (Real.pi : ℂ) d₁) * Polynomial.aeval (Real.pi : ℂ) d₂ +
              (y * Polynomial.aeval (Real.pi : ℂ) d₂) * Polynomial.aeval (Real.pi : ℂ) d₁ := by ring
          _ = _ := by rw [h₁, h₂]
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      inv_mem' := fun {x} hx => by
        rcases hx with ⟨n, d, hd, h⟩
        by_cases hx0 : x = 0
        · subst hx0; exact ⟨0, 1, by simp, by simp⟩
        · have hn_ne : Polynomial.aeval (Real.pi : ℂ) n ≠ 0 := by
            rw [← h]; exact mul_ne_zero hx0 hd
          refine ⟨d, n, hn_ne, ?_⟩
          rw [← h, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
      algebraMap_mem' := fun r => ⟨Polynomial.C r, 1, by simp, by simp⟩ }
  have hle : QbarPi ≤ fracSub := by
    rw [QbarPi, IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact ⟨Polynomial.X, 1, by simp, by simp⟩
  exact hle c.2

/-- Complete proof of **Theorem 1.1(2)** (Non-real conjugate pairs `(L(k, χ), L(k, χ̄))` and
`(Re L(k, χ), Im L(k, χ))` over `ℚ̄(π)`). -/
theorem thm_1_1_part2_conjugate_pairs_proved
    (E : MotivicExtSystem)
    (hGoe : CompanionGoe26aInput E)
    (hD : DirichletMotivicInput E)
    (k : ℕ) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hnc : NonCriticalPair k χ) (hnonreal : χ ≠ conjChar χ) :
    AlgebraicIndependent QbarPi
      (fun b : Bool => if b then χ.LFunction (k : ℂ) else (conjChar χ).LFunction (k : ℂ)) ∧
    AlgebraicIndependent QbarPi
      (fun b : Bool => if b then ((χ.LFunction (k : ℂ)).re : ℂ) else ((χ.LFunction (k : ℂ)).im : ℂ)) := by
  have hInd := thm_1_1_dirichlet_independence_proved E hGoe hD
  have hnc_conj : NonCriticalPair k (conjChar χ) := by
    refine ⟨hnc.1, conjChar_isPrimitive hnc.2.1, hnc.2.2.1, ?_⟩
    rw [conjChar_apply, hnc.2.2.2]
    simp
  let idx1 : NonCriticalIndex := ⟨k, N, ‹NeZero N›, χ, hnc⟩
  let idx2 : NonCriticalIndex := ⟨k, N, ‹NeZero N›, conjChar χ, hnc_conj⟩
  have hidx_ne : idx1 ≠ idx2 := by
    intro h
    apply hnonreal
    have hχeq : χ = conjChar χ := by
      injection h with _ _ hχ
    exact hχeq
  let emb3 : Option Bool → SDirIndex := fun o =>
    Option.elim o SDirIndex.pi (fun b => if b then SDirIndex.lValue idx1 else SDirIndex.lValue idx2)
  have hemb3_inj : Function.Injective emb3 := by
    intro o₁ o₂ h
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some b => cases b <;> simp [emb3] at h
    | some b₁ =>
      cases o₂ with
      | none => cases b₁ <;> simp [emb3] at h
      | some b₂ =>
        cases b₁ <;> cases b₂ <;> simp [emb3] at h ⊢
        · exact absurd h.symm hidx_ne
        · exact absurd h hidx_ne
  have h3 : AlgebraicIndependent Qbar (SDirIndex.val ∘ emb3) := hInd.comp emb3 hemb3_inj
  let L1 : ℂ := χ.LFunction (k : ℂ)
  let L2 : ℂ := (conjChar χ).LFunction (k : ℂ)
  let fPair : Bool → ℂ := fun b => if b then L1 else L2
  have hPair : AlgebraicIndependent QbarPi fPair := by
    rw [algebraicIndependent_iff]
    intro p hp
    classical
    choose num den hden_ne hden_eq using
      fun d : Bool →₀ ℕ => mem_QbarPi_exists_poly_frac (p.coeff d)
    let D_poly : Polynomial Qbar := ∏ d ∈ p.support, den d
    have hD_ne : Polynomial.aeval (Real.pi : ℂ) D_poly ≠ 0 := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun d _ => hden_ne d)
    let q : MvPolynomial Bool (Polynomial Qbar) :=
      ∑ d ∈ p.support,
        MvPolynomial.monomial d (num d * ∏ d' ∈ p.support.erase d, den d')
    let pLift : MvPolynomial (Option Bool) Qbar := (MvPolynomial.optionEquivRight Qbar Bool).symm q
    have hpLift_zero : MvPolynomial.aeval (SDirIndex.val ∘ emb3) pLift = 0 := by
      have hcomm : MvPolynomial.aeval (SDirIndex.val ∘ emb3) pLift =
          MvPolynomial.eval₂ (Polynomial.aeval (Real.pi : ℂ)).toRingHom fPair q := by
        let e := MvPolynomial.optionEquivRight Qbar Bool
        let Φ₁ : MvPolynomial Bool (Polynomial Qbar) →ₐ[Qbar] ℂ :=
          (MvPolynomial.aeval (SDirIndex.val ∘ emb3)).comp e.symm.toAlgHom
        change Φ₁ q = MvPolynomial.eval₂ (Polynomial.aeval (Real.pi : ℂ)).toRingHom fPair q
        have hΦ : ∀ r : MvPolynomial Bool (Polynomial Qbar),
            Φ₁ r = MvPolynomial.eval₂ (Polynomial.aeval (Real.pi : ℂ)).toRingHom fPair r := by
          intro r
          induction r using MvPolynomial.induction_on with
          | C g =>
            simp only [Φ₁, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.eval₂_C]
            induction g using Polynomial.induction_on' with
            | add g₁ g₂ h1 h2 => simp [map_add, h1, h2]
            | monomial n c =>
              simp [e, MvPolynomial.optionEquivRight, emb3, SDirIndex.val]
          | add r₁ r₂ h1 h2 => simp [map_add, h1, h2]
          | mul_X r b hr =>
            simp only [map_mul, hr, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
            congr 1
            cases b <;>
              simp [Φ₁, e, MvPolynomial.optionEquivRight, emb3, SDirIndex.val, fPair, L1, L2,
                idx1, idx2, NonCriticalIndex.val]
        exact hΦ q
      rw [hcomm]
      have hmap_eq : MvPolynomial.eval₂ (Polynomial.aeval (Real.pi : ℂ)).toRingHom fPair q =
          Polynomial.aeval (Real.pi : ℂ) D_poly * MvPolynomial.aeval fPair p := by
        have hq_eval : MvPolynomial.eval₂ (Polynomial.aeval (Real.pi : ℂ)).toRingHom fPair q =
            ∑ d ∈ p.support,
              (Polynomial.aeval (Real.pi : ℂ) (num d * ∏ d' ∈ p.support.erase d, den d')) *
                ∏ i : Bool, fPair i ^ d i := by
          dsimp only [q]
          rw [MvPolynomial.eval₂_sum]
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [MvPolynomial.eval₂_monomial]
          congr 1
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        have hp_eval : MvPolynomial.aeval fPair p =
            ∑ d ∈ p.support, ((p.coeff d : QbarPi) : ℂ) * ∏ i : Bool, fPair i ^ d i := by
          rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rfl
        rw [hq_eval, hp_eval, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d hd => ?_)
        have hD_split : Polynomial.aeval (Real.pi : ℂ) D_poly =
            Polynomial.aeval (Real.pi : ℂ) (den d) *
              Polynomial.aeval (Real.pi : ℂ) (∏ d' ∈ p.support.erase d, den d') := by
          rw [← map_mul]; congr 1; exact (Finset.mul_prod_erase p.support den hd).symm
        rw [map_mul, hD_split]
        have hcoeff_mul : ((p.coeff d : QbarPi) : ℂ) * Polynomial.aeval (Real.pi : ℂ) (den d) =
            Polynomial.aeval (Real.pi : ℂ) (num d) := hden_eq d
        calc Polynomial.aeval (Real.pi : ℂ) (num d) *
              Polynomial.aeval (Real.pi : ℂ) (∏ d' ∈ p.support.erase d, den d') *
                ∏ i : Bool, fPair i ^ d i
            = (((p.coeff d : QbarPi) : ℂ) * Polynomial.aeval (Real.pi : ℂ) (den d)) *
              Polynomial.aeval (Real.pi : ℂ) (∏ d' ∈ p.support.erase d, den d') *
                ∏ i : Bool, fPair i ^ d i := by rw [hcoeff_mul]
          _ = Polynomial.aeval (Real.pi : ℂ) (den d) *
              Polynomial.aeval (Real.pi : ℂ) (∏ d' ∈ p.support.erase d, den d') *
                (((p.coeff d : QbarPi) : ℂ) * ∏ i : Bool, fPair i ^ d i) := by ring
      rw [hmap_eq, hp, mul_zero]
    have hpLift0 : pLift = 0 := algebraicIndependent_iff.mp h3 pLift hpLift_zero
    have hq0 : q = 0 := (MvPolynomial.optionEquivRight Qbar Bool).symm.injective (by simpa [pLift] using hpLift0)
    apply MvPolynomial.ext
    intro d
    rw [AddMonoidAlgebra.coeff_zero]
    change p.coeff d = 0
    by_contra hcd
    have hd : d ∈ p.support := MvPolynomial.mem_support_iff.mpr hcd
    have hqd : q.coeff d = 0 := by rw [hq0, AddMonoidAlgebra.coeff_zero]; rfl
    have hqd_val : q.coeff d = num d * ∏ d' ∈ p.support.erase d, den d' := by
      simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq' p.support d, ite_eq_left_iff.mpr (fun h => absurd hd h)]
    rw [hqd_val] at hqd
    have heval0 : Polynomial.aeval (Real.pi : ℂ) (num d * ∏ d' ∈ p.support.erase d, den d') = 0 := by
      rw [hqd, map_zero]
    rw [map_mul, map_prod] at heval0
    have hprod_ne : (∏ d' ∈ p.support.erase d, Polynomial.aeval (Real.pi : ℂ) (den d')) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun d' _ => hden_ne d')
    have hnum0 : Polynomial.aeval (Real.pi : ℂ) (num d) = 0 :=
      (mul_eq_zero.mp heval0).resolve_right hprod_ne
    have hmul0 := hden_eq d
    rw [hnum0] at hmul0
    have hc0 : ((p.coeff d : QbarPi) : ℂ) = 0 := (mul_eq_zero.mp hmul0).resolve_right (hden_ne d)
    exact hcd (Subtype.ext hc0)
  refine ⟨hPair, ?_⟩
  let gPair : Bool → ℂ := fun b => if b then (L1.re : ℂ) else (L1.im : ℂ)
  have hL2_eq : L2 = starRingEnd ℂ L1 := LFunction_conjChar_eq_conj χ k hnc
  refine algebraicIndependent_of_adjoin_eq_of_card_eq hPair rfl ?_
  have hhalf : ((1 / 2 : ℂ)) ∈ QbarPi := by
    have hq : ((1 / 2 : ℚ) : ℂ) ∈ Qbar := Qbar.algebraMap_mem (1 / 2 : ℚ)
    exact mem_QbarPi_of_mem_Qbar (by simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hq)
  have hI : Complex.I ∈ QbarPi := mem_QbarPi_of_mem_Qbar I_mem_Qbar
  have hnegI : (-Complex.I / 2 : ℂ) ∈ QbarPi := by
    have : (-Complex.I / 2 : ℂ) = (-Complex.I) * (1 / 2 : ℂ) := by ring
    rw [this]
    exact QbarPi.mul_mem (QbarPi.neg_mem hI) hhalf
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    cases b with
    | true =>
      have hre : (L1.re : ℂ) = (1 / 2 : ℂ) * (L1 + L2) := by
        rw [hL2_eq, Complex.add_conj]; push_cast; ring
      change (L1.re : ℂ) ∈ Algebra.adjoin QbarPi (Set.range fPair)
      rw [hre]
      exact mul_mem (Subalgebra.algebraMap_mem _ (⟨(1 / 2 : ℂ), hhalf⟩ : QbarPi))
        (add_mem (Algebra.subset_adjoin ⟨true, rfl⟩) (Algebra.subset_adjoin ⟨false, rfl⟩))
    | false =>
      have him : (L1.im : ℂ) = (-Complex.I / 2 : ℂ) * (L1 - L2) := by
        rw [hL2_eq, Complex.sub_conj]
        push_cast
        calc (L1.im : ℂ) = -(Complex.I * Complex.I) * (L1.im : ℂ) := by rw [Complex.I_mul_I]; ring
          _ = (-Complex.I / 2 : ℂ) * (2 * (L1.im : ℂ) * Complex.I) := by ring
      change (L1.im : ℂ) ∈ Algebra.adjoin QbarPi (Set.range fPair)
      rw [him]
      exact mul_mem (Subalgebra.algebraMap_mem _ (⟨(-Complex.I / 2 : ℂ), hnegI⟩ : QbarPi))
        (sub_mem (Algebra.subset_adjoin ⟨true, rfl⟩) (Algebra.subset_adjoin ⟨false, rfl⟩))
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨b, rfl⟩
    cases b with
    | true =>
      have h1 : L1 = (L1.re : ℂ) + Complex.I * (L1.im : ℂ) := by
        rw [mul_comm]; exact (Complex.re_add_im L1).symm
      change L1 ∈ Algebra.adjoin QbarPi (Set.range gPair)
      rw [h1]
      exact add_mem (Algebra.subset_adjoin ⟨true, rfl⟩)
        (mul_mem (Subalgebra.algebraMap_mem _ (⟨Complex.I, hI⟩ : QbarPi)) (Algebra.subset_adjoin ⟨false, rfl⟩))
    | false =>
      have h2 : L2 = (L1.re : ℂ) - Complex.I * (L1.im : ℂ) := by
        rw [hL2_eq]
        apply Complex.ext <;> simp
      change L2 ∈ Algebra.adjoin QbarPi (Set.range gPair)
      rw [h2]
      exact sub_mem (Algebra.subset_adjoin ⟨true, rfl⟩)
        (mul_mem (Subalgebra.algebraMap_mem _ (⟨Complex.I, hI⟩ : QbarPi)) (Algebra.subset_adjoin ⟨false, rfl⟩))

end CatalanTranscendence.Proofs
