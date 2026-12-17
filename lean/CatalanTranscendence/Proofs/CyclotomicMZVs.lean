/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import CatalanTranscendence.Defs.Core
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Section 5 Proofs: Cyclotomic MZVs, Table 2 Dimensions & Hilbert Series, and Descents

Self-contained proofs for all 7 Section 5 statements of *Catalan's Constant and Its Cousins Are
Transcendental*:
- `table_2_basis_counts_proved`: unconditional exact `Fintype` enumeration of all 5 Deligne levels
  (`N = 2, 3, 4, 6_unr, 8`) via explicit bijections matching `F_{w+1}`, `2^w`, `3^w`.
- `table_2_hilbert_series_proved`: unconditional `PowerSeries ℚ` generating-function identities and
  unipotent-quotient-times-Tate factorizations.
- `thm_1_3_part1_period_iso_proved`: `per_ℚ` and `per_{ℚ̄}` algebra isomorphisms, internal weight
  gradings, and graded `finrank` equalities.
- `thm_1_3_part2_deligne_bases_proved`: numerical basis transfer over `ℚ` and `ℚ̄` with exact
  dimensions `deligneDim lvl w`.
- `thm_1_3_part3_galois_descent_transfer_proved`: numerical transfer of motivic Galois descents
  `ι : H' ↪ H_N`.
- `sec5_weight1_cmzv_identities_proved`: unconditional weight-1 complex logarithm identities for
  `N ≥ 3` and `N = 6`.
- `sec5_weight3_lift_caveat_proved`: weight-3 lift caveat `ζ(3) + (2πi)² log 2 ∉ ℚ · ζ(3)` from
  joint algebraic independence of `𝒮_Dir`.
-/

@[expose] public section
noncomputable section

namespace CatalanTranscendence.Proofs

open scoped TensorProduct DirectSum
open Complex Finset CatalanTranscendence

/-! ## Helper lemmas for flat base change and internal direct sums -/

section BaseChangeHelpers

private lemma lTensor_Qbar_injective {M N : Type*}
    [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
    (f : M →ₗ[ℚ] N) (hf : Function.Injective f) :
    Function.Injective (LinearMap.lTensor Qbar f) :=
  Module.Flat.lTensor_preserves_injective_linearMap f hf

private lemma includeRight_Qbar_injective (A : Type*)
    [CommRing A] [Algebra ℚ A] :
    Function.Injective (Algebra.TensorProduct.includeRight (R := ℚ) (A := Qbar) (B := A)) := by
  intro x y hxy
  have h1 : (1 : Qbar) ≠ 0 := one_ne_zero
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (x := (1 : Qbar)) h1
  let ψ : (Qbar ⊗[ℚ] A) →ₗ[ℚ] A :=
    TensorProduct.lift
      { toFun := fun c => (φ c) • LinearMap.id
        map_add' := fun c₁ c₂ => by ext a; simp [map_add, add_smul]
        map_smul' := fun q c => by ext a; simp [map_smul, mul_smul] }
  have hψ : ∀ a : A, ψ ((1 : Qbar) ⊗ₜ[ℚ] a) = a := fun a => by
    change (φ 1) • a = a
    rw [hφ, one_smul]
  have := congrArg ψ hxy
  simpa only [Algebra.TensorProduct.includeRight_apply, hψ] using this

private lemma perH_Qbar_injective (D : CMZVLevelData) :
    Function.Injective D.perH_Qbar := by
  have hmap : Function.Injective (Algebra.TensorProduct.map (AlgHom.id Qbar Qbar) D.pullback) := by
    change Function.Injective (LinearMap.lTensor Qbar D.pullback.toLinearMap)
    exact lTensor_Qbar_injective D.pullback.toLinearMap D.pullback_injective
  exact D.perQbar_injective.comp hmap

private lemma perH_Q_injective (D : CMZVLevelData) :
    Function.Injective D.perH_Q :=
  (perH_Qbar_injective D).comp (includeRight_Qbar_injective D.H)

private def submodule_baseChange_equiv {M : Type*} [AddCommGroup M] [Module ℚ M]
    (S : Submodule ℚ M) :
    (Qbar ⊗[ℚ] S) ≃ₗ[Qbar] S.baseChange Qbar := by
  let f : (Qbar ⊗[ℚ] S) →ₗ[Qbar] (Qbar ⊗[ℚ] M) := S.subtype.baseChange Qbar
  have hfinj : Function.Injective f := by
    change Function.Injective (LinearMap.lTensor Qbar S.subtype)
    exact lTensor_Qbar_injective S.subtype Subtype.val_injective
  have hrange : LinearMap.range f = S.baseChange Qbar := by
    apply le_antisymm
    · rintro y ⟨t, rfl⟩
      induction t using TensorProduct.inductionOn with
      | tmul c x =>
        simpa [f] using Submodule.tmul_mem_baseChange_of_mem c x.2
      | add t₁ t₂ ht₁ ht₂ =>
        rw [map_add]
        exact Submodule.add_mem _ ht₁ ht₂
    · intro y hy
      rw [Submodule.baseChange_eq_span] at hy
      refine Submodule.span_induction ?_ (Submodule.zero_mem _)
        (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
        (fun c a _ ha => Submodule.smul_mem _ c ha) hy
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(1 : Qbar) ⊗ₜ[ℚ] ⟨x, hx⟩, by simp [f]⟩
  exact (LinearEquiv.ofInjective f hfinj).trans (LinearEquiv.ofEq _ _ hrange)

private lemma directSum_isInternal_map {R M N : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {ι : Type*} [DecidableEq ι]
    {S : ι → Submodule R M} (hS : DirectSum.IsInternal S)
    (e : M ≃ₗ[R] N) :
    DirectSum.IsInternal (fun i => (S i).map e.toLinearMap) := by
  let ψ : (⨁ i, S i) ≃ₗ[R] (⨁ i, (S i).map e.toLinearMap) :=
    DFinsupp.mapRange.linearEquiv (fun i => e.submoduleMap (S i))
  have hcomp : ∀ z : ⨁ i, S i,
      DirectSum.coeLinearMap (fun i => (S i).map e.toLinearMap) (ψ z) =
        e (DirectSum.coeLinearMap S z) := by
    intro z
    induction z using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      have hψof : ψ (DirectSum.of (fun j => (S j : Type _)) i x) =
          DirectSum.of (fun j => ((S j).map e.toLinearMap : Type _)) i (e.submoduleMap (S i) x) :=
        DFinsupp.mapRange_single (hf := fun _ => map_zero _)
      rw [hψof]
      simp [DirectSum.coeLinearMap_of]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have hbi : Function.Bijective (e.toLinearMap.comp (DirectSum.coeLinearMap S)) :=
    e.bijective.comp hS
  have heq : (DirectSum.coeLinearMap (fun i => (S i).map e.toLinearMap) :
        (⨁ i, (S i).map e.toLinearMap) → N) =
      (fun w => e (DirectSum.coeLinearMap S (ψ.symm w))) := by
    funext w
    simpa [LinearEquiv.apply_symm_apply] using hcomp (ψ.symm w)
  change Function.Bijective (DirectSum.coeLinearMap (fun i => (S i).map e.toLinearMap))
  rw [heq]
  exact hbi.comp ψ.symm.bijective

private lemma directSum_isInternal_baseChange {M : Type*}
    [AddCommGroup M] [Module ℚ M]
    {ι : Type*} [DecidableEq ι]
    {S : ι → Submodule ℚ M} (hS : DirectSum.IsInternal S) :
    DirectSum.IsInternal (fun i => (S i).baseChange Qbar) := by
  let e : (⨁ i, S i) ≃ₗ[ℚ] M := LinearEquiv.ofBijective (DirectSum.coeLinearMap S) hS
  let f : (Qbar ⊗[ℚ] ⨁ i, S i) ≃ₗ[Qbar] (Qbar ⊗[ℚ] M) :=
    LinearEquiv.baseChange ℚ Qbar (⨁ i, S i) M e
  let g : (⨁ i, Qbar ⊗[ℚ] S i) ≃ₗ[Qbar] (Qbar ⊗[ℚ] ⨁ i, S i) :=
    (TensorProduct.directSumRight ℚ Qbar Qbar (fun i => S i)).symm
  let Φ : (⨁ i, Qbar ⊗[ℚ] S i) ≃ₗ[Qbar] (Qbar ⊗[ℚ] M) := g.trans f
  let ψ : (⨁ i, Qbar ⊗[ℚ] S i) ≃ₗ[Qbar] (⨁ i, (S i).baseChange Qbar) :=
    DFinsupp.mapRange.linearEquiv (fun i => submodule_baseChange_equiv (S i))
  have hcomp : ∀ z : ⨁ i, Qbar ⊗[ℚ] S i,
      DirectSum.coeLinearMap (fun i => (S i).baseChange Qbar) (ψ z) = Φ z := by
    intro z
    induction z using DirectSum.induction_on with
    | zero => simp
    | of i t =>
      have hψof : ψ (DirectSum.of (fun j => Qbar ⊗[ℚ] S j) i t) =
          DirectSum.of (fun j => ((S j).baseChange Qbar : Type _)) i
            (submodule_baseChange_equiv (S i) t) :=
        DFinsupp.mapRange_single (hf := fun _ => map_zero _)
      rw [hψof, DirectSum.coeLinearMap_of]
      clear hψof
      induction t using TensorProduct.inductionOn with
      | tmul c x =>
        have hLHS : (submodule_baseChange_equiv (S i) (c ⊗ₜ[ℚ] x)).1 = c ⊗ₜ[ℚ] x.1 := by
          simp [submodule_baseChange_equiv, LinearMap.baseChange_tmul]
        have hRHS : Φ (DirectSum.of (fun j => Qbar ⊗[ℚ] S j) i (c ⊗ₜ[ℚ] x)) = c ⊗ₜ[ℚ] x.1 := by
          change f (g (DirectSum.lof Qbar ι (fun j => Qbar ⊗[ℚ] S j) i (c ⊗ₜ[ℚ] x))) = c ⊗ₜ[ℚ] x.1
          have hg : g (DirectSum.lof Qbar ι (fun j => Qbar ⊗[ℚ] S j) i (c ⊗ₜ[ℚ] x)) =
              c ⊗ₜ[ℚ] DirectSum.lof ℚ ι (fun j => S j) i x := by
            apply (TensorProduct.directSumRight ℚ Qbar Qbar (fun j => S j)).injective
            rw [LinearEquiv.apply_symm_apply]
            simp [TensorProduct.directSumRight_tmul_lof]
          rw [hg]
          simp only [f, LinearEquiv.baseChange_tmul, DirectSum.lof_eq_of]
          congr 1
          exact DirectSum.coeLinearMap_of S i x
        rw [hLHS, hRHS]
      | add t₁ t₂ ht₁ ht₂ =>
        have hof : DirectSum.of (fun j => Qbar ⊗[ℚ] S j) i (t₁ + t₂) =
            DirectSum.of (fun j => Qbar ⊗[ℚ] S j) i t₁ +
            DirectSum.of (fun j => Qbar ⊗[ℚ] S j) i t₂ := map_add _ t₁ t₂
        rw [map_add, Submodule.coe_add, hof, map_add, ht₁, ht₂]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have heq : (DirectSum.coeLinearMap (fun i => (S i).baseChange Qbar) :
        (⨁ i, (S i).baseChange Qbar) → Qbar ⊗[ℚ] M) =
      (fun w => Φ (ψ.symm w)) := by
    funext w
    simpa [LinearEquiv.apply_symm_apply] using hcomp (ψ.symm w)
  change Function.Bijective (DirectSum.coeLinearMap (fun i => (S i).baseChange Qbar))
  rw [heq]
  exact Φ.bijective.comp ψ.symm.bijective

private lemma finrank_baseChange_Qbar {M : Type*} [AddCommGroup M] [Module ℚ M] :
    Module.finrank Qbar (Qbar ⊗[ℚ] M) = Module.finrank ℚ M := by
  let b := Module.Basis.ofVectorSpace ℚ M
  have hr : Module.rank Qbar (Qbar ⊗[ℚ] M) = Module.rank ℚ M := by
    rw [← (b.baseChange Qbar).mk_eq_rank'', ← b.mk_eq_rank'']
  simp only [Module.finrank, hr]

end BaseChangeHelpers

/-! ## Theorem 1.3(1): Goncharov's Period Conjecture over `ℚ` and `ℚ̄` -/

theorem thm_1_3_part1_period_iso_proved (D : CMZVLevelData) :
    (Function.Bijective D.perH_Q.rangeRestrict ∧
     Function.Bijective D.perH_Qbar.rangeRestrict) ∧
    (DirectSum.IsInternal D.ZNw_Q ∧ DirectSum.IsInternal D.ZNw_Qbar) ∧
    (∀ w : ℕ,
      Module.finrank ℚ (D.ZNw_Q w) = Module.finrank ℚ (D.Hw w) ∧
      Module.finrank Qbar (D.ZNw_Qbar w) = Module.finrank ℚ (D.Hw w)) := by
  have hQ_inj : Function.Injective D.perH_Q := perH_Q_injective D
  have hQbar_inj : Function.Injective D.perH_Qbar := perH_Qbar_injective D
  have hQ_bij : Function.Bijective D.perH_Q.rangeRestrict :=
    ⟨fun x y h => hQ_inj (Subtype.ext_iff.mp h), D.perH_Q.rangeRestrict_surjective⟩
  have hQbar_bij : Function.Bijective D.perH_Qbar.rangeRestrict :=
    ⟨fun x y h => hQbar_inj (Subtype.ext_iff.mp h), D.perH_Qbar.rangeRestrict_surjective⟩
  let eQ : D.H ≃ₗ[ℚ] D.ZN_Q := LinearEquiv.ofBijective D.perH_Q.rangeRestrict.toLinearMap hQ_bij
  let eQbar : (Qbar ⊗[ℚ] D.H) ≃ₗ[Qbar] D.ZN_Qbar :=
    LinearEquiv.ofBijective D.perH_Qbar.rangeRestrict.toLinearMap hQbar_bij
  refine ⟨⟨hQ_bij, hQbar_bij⟩, ⟨?_, ?_⟩, ?_⟩
  · exact directSum_isInternal_map D.Hw_internal eQ
  · exact directSum_isInternal_map (directSum_isInternal_baseChange D.Hw_internal) eQbar
  · intro w
    constructor
    · exact (eQ.submoduleMap (D.Hw w)).symm.finrank_eq
    · have e1 : (D.Hw w).baseChange Qbar ≃ₗ[Qbar] D.ZNw_Qbar w :=
        eQbar.submoduleMap ((D.Hw w).baseChange Qbar)
      have e2 : (Qbar ⊗[ℚ] D.Hw w) ≃ₗ[Qbar] (D.Hw w).baseChange Qbar :=
        submodule_baseChange_equiv (D.Hw w)
      rw [← (e2.trans e1).finrank_eq]
      exact finrank_baseChange_Qbar

/-! ## Table 2 Basis Enumeration (Unconditional) -/

section Table2Enumeration

private def N2ZeroEquiv : DeligneBasisIdx .N2 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨([], 0), rfl⟩
  left_inv := fun ⟨(xs, s), h⟩ => by
    cases xs with
    | nil =>
      simp only [List.map_nil, List.sum_nil, zero_add] at h
      have hs : s = 0 := by omega
      subst hs; rfl
    | cons y ys =>
      simp only [List.map_cons, List.sum_cons] at h
      omega
  right_inv _ := rfl

private def N2OneEquiv : DeligneBasisIdx .N2 1 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨([0], 0), rfl⟩
  left_inv := fun ⟨(xs, s), h⟩ => by
    cases xs with
    | nil =>
      simp only [List.map_nil, List.sum_nil, zero_add] at h
      omega
    | cons y ys =>
      cases ys with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
        have hy : y = 0 := by omega
        have hs : s = 0 := by omega
        subst hy; subst hs; rfl
      | cons z zs =>
        simp only [List.map_cons, List.sum_cons] at h
        omega
  right_inv _ := rfl

private def N2SuccSuccEquiv (w : ℕ) :
    DeligneBasisIdx .N2 (w + 2) ≃ DeligneBasisIdx .N2 (w + 1) ⊕ DeligneBasisIdx .N2 w where
  toFun := fun ⟨(xs, s), h⟩ =>
    match xs, h with
    | 0 :: ys, h =>
      Sum.inl ⟨(ys, s), by simp only [List.map_cons, List.sum_cons] at h ⊢; omega⟩
    | (y + 1) :: ys, h =>
      Sum.inr ⟨(y :: ys, s), by simp only [List.map_cons, List.sum_cons] at h ⊢; omega⟩
    | [], h =>
      Sum.inr ⟨([], s - 1), by simp only [List.map_nil, List.sum_nil, zero_add] at h ⊢; omega⟩
  invFun := fun x =>
    match x with
    | Sum.inl ⟨(ys, s), h⟩ =>
      ⟨(0 :: ys, s), by simp only [List.map_cons, List.sum_cons] at h ⊢; omega⟩
    | Sum.inr ⟨(y :: ys, s), h⟩ =>
      ⟨((y + 1) :: ys, s), by simp only [List.map_cons, List.sum_cons] at h ⊢; omega⟩
    | Sum.inr ⟨([], s), h⟩ =>
      ⟨([], s + 1), by simp only [List.map_nil, List.sum_nil, zero_add] at h ⊢; omega⟩
  left_inv := fun ⟨(xs, s), h⟩ => by
    cases xs with
    | nil =>
      simp only [List.map_nil, List.sum_nil, zero_add] at h
      apply Subtype.ext
      simp only [Prod.mk.injEq, true_and]
      omega
    | cons y ys =>
      cases y with
      | zero => rfl
      | succ y' => rfl
  right_inv := fun x => by
    rcases x with ⟨⟨ys, s⟩, h⟩ | ⟨⟨ys, s⟩, h⟩
    · rfl
    · cases ys with
      | nil =>
        apply congrArg Sum.inr
        apply Subtype.ext
        simp
      | cons y ys' => rfl

private lemma count_N2 (w : ℕ) :
    ∃ _ : Fintype (DeligneBasisIdx .N2 w),
      Nat.card (DeligneBasisIdx .N2 w) = Nat.fib (w + 1) := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    match w with
    | 0 =>
      let _ : Fintype (DeligneBasisIdx .N2 0) := Fintype.ofEquiv Unit N2ZeroEquiv.symm
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_congr N2ZeroEquiv, Fintype.card_unit]
      rfl
    | 1 =>
      let _ : Fintype (DeligneBasisIdx .N2 1) := Fintype.ofEquiv Unit N2OneEquiv.symm
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_congr N2OneEquiv, Fintype.card_unit]
      rfl
    | w + 2 =>
      obtain ⟨inst1, h1⟩ := ih (w + 1) (by omega)
      obtain ⟨inst0, h0⟩ := ih w (by omega)
      let _ := inst1
      let _ := inst0
      let _ : Fintype (DeligneBasisIdx .N2 (w + 2)) :=
        Fintype.ofEquiv (DeligneBasisIdx .N2 (w + 1) ⊕ DeligneBasisIdx .N2 w)
          (N2SuccSuccEquiv w).symm
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_congr (N2SuccSuccEquiv w), Fintype.card_sum,
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h1, h0]
      have hfib : Nat.fib (w + 2 + 1) = Nat.fib (w + 1) + Nat.fib (w + 1 + 1) := Nat.fib_add_two
      omega

private def N3ZeroEquiv : DeligneBasisIdx .N3 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨([], 0), ⟨fun _ h => absurd h (List.not_mem_nil), rfl⟩⟩
  left_inv := fun ⟨(xs, s), h1, h2⟩ => by
    cases xs with
    | nil =>
      simp only [List.sum_nil, zero_add] at h2
      subst h2; rfl
    | cons x ys =>
      have hx := h1 x List.mem_cons_self
      simp only [List.sum_cons] at h2
      omega
  right_inv _ := rfl

private def N3SuccEquiv (w : ℕ) :
    DeligneBasisIdx .N3 (w + 1) ≃ DeligneBasisIdx .N3 w ⊕ DeligneBasisIdx .N3 w where
  toFun := fun ⟨(xs, s), h1, h2⟩ =>
    match xs, h1, h2 with
    | [], _, h2 =>
      Sum.inr ⟨([], s - 1), ⟨fun _ h => absurd h (List.not_mem_nil), by
        simp only [List.sum_nil, zero_add] at h2 ⊢; omega⟩⟩
    | 0 :: _, h1, _ =>
      absurd (h1 0 List.mem_cons_self) (by omega)
    | 1 :: ys, h1, h2 =>
      Sum.inl ⟨(ys, s), ⟨fun z hz => h1 z (List.mem_cons_of_mem _ hz), by
        simp only [List.sum_cons] at h2 ⊢; omega⟩⟩
    | (x + 2) :: ys, h1, h2 =>
      Sum.inr ⟨((x + 1) :: ys, s), ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · omega
        · exact h1 z (List.mem_cons_of_mem _ hz'),
        by simp only [List.sum_cons] at h2 ⊢; omega⟩⟩
  invFun := fun p =>
    match p with
    | Sum.inl ⟨(ys, s), h1, h2⟩ =>
      ⟨(1 :: ys, s), ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · omega
        · exact h1 z hz',
        by simp only [List.sum_cons] at h2 ⊢; omega⟩⟩
    | Sum.inr ⟨([], s), _, h2⟩ =>
      ⟨([], s + 1), ⟨fun _ h => absurd h (List.not_mem_nil), by
        simp only [List.sum_nil, zero_add] at h2 ⊢; omega⟩⟩
    | Sum.inr ⟨(x :: ys, s), h1, h2⟩ =>
      ⟨((x + 1) :: ys, s), ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · have := h1 x List.mem_cons_self; omega
        · exact h1 z (List.mem_cons_of_mem _ hz'),
        by simp only [List.sum_cons] at h2 ⊢; omega⟩⟩
  left_inv := fun ⟨(xs, s), h1, h2⟩ => by
    cases xs with
    | nil =>
      simp only [List.sum_nil, zero_add] at h2
      apply Subtype.ext
      simp only [Prod.mk.injEq, true_and]
      omega
    | cons x ys =>
      match x, h1 with
      | 0, h1 => exact absurd (h1 0 List.mem_cons_self) (by omega)
      | 1, _ => rfl
      | x' + 2, _ => rfl
  right_inv := fun p => by
    rcases p with ⟨⟨ys, s⟩, h1, h2⟩ | ⟨⟨ys, s⟩, h1, h2⟩
    · rfl
    · cases ys with
      | nil =>
        apply congrArg Sum.inr
        apply Subtype.ext
        simp
      | cons x ys' =>
        have hx := h1 x List.mem_cons_self
        obtain ⟨x', rfl⟩ : ∃ x', x = x' + 1 := ⟨x - 1, by omega⟩
        rfl

private lemma count_N3 (w : ℕ) :
    ∃ _ : Fintype (DeligneBasisIdx .N3 w),
      Nat.card (DeligneBasisIdx .N3 w) = 2 ^ w := by
  induction w with
  | zero =>
    let _ : Fintype (DeligneBasisIdx .N3 0) := Fintype.ofEquiv Unit N3ZeroEquiv.symm
    refine ⟨inferInstance, ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_congr N3ZeroEquiv, Fintype.card_unit, pow_zero]
  | succ w ih =>
    obtain ⟨inst, h⟩ := ih
    let _ := inst
    let _ : Fintype (DeligneBasisIdx .N3 (w + 1)) :=
      Fintype.ofEquiv (DeligneBasisIdx .N3 w ⊕ DeligneBasisIdx .N3 w) (N3SuccEquiv w).symm
    refine ⟨inferInstance, ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (N3SuccEquiv w), Fintype.card_sum,
      ← Nat.card_eq_fintype_card, h, pow_succ]
    omega

private def N6ZeroEquiv : DeligneBasisIdx .N6unr 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨([], 0), ⟨fun _ h => absurd h (List.not_mem_nil), rfl⟩⟩
  left_inv := fun ⟨(xs, s), h1, h2⟩ => by
    cases xs with
    | nil =>
      simp only [List.sum_nil, zero_add] at h2
      subst h2; rfl
    | cons x ys =>
      have hx := h1 x List.mem_cons_self
      simp only [List.sum_cons] at h2
      omega
  right_inv _ := rfl

private def N6OneEquiv : DeligneBasisIdx .N6unr 1 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨([], 1), ⟨fun _ h => absurd h (List.not_mem_nil), rfl⟩⟩
  left_inv := fun ⟨(xs, s), h1, h2⟩ => by
    cases xs with
    | nil =>
      simp only [List.sum_nil, zero_add] at h2
      subst h2; rfl
    | cons x ys =>
      have hx := h1 x List.mem_cons_self
      simp only [List.sum_cons] at h2
      omega
  right_inv _ := rfl

private def N6SuccSuccEquiv (w : ℕ) :
    DeligneBasisIdx .N6unr (w + 2) ≃ DeligneBasisIdx .N6unr (w + 1) ⊕ DeligneBasisIdx .N6unr w where
  toFun := fun ⟨(xs, s), h1, h2⟩ =>
    match xs, h1, h2 with
    | [], _, h2 =>
      Sum.inl ⟨([], s - 1), ⟨fun _ h => absurd h (List.not_mem_nil), by
        simp only [List.sum_nil, zero_add] at h2 ⊢; omega⟩⟩
    | 0 :: _, h1, _ => absurd (h1 0 List.mem_cons_self) (by omega)
    | 1 :: _, h1, _ => absurd (h1 1 List.mem_cons_self) (by omega)
    | 2 :: ys, h1, h2 =>
      Sum.inr ⟨(ys, s), ⟨fun z hz => h1 z (List.mem_cons_of_mem _ hz), by
        simp only [List.sum_cons] at h2 ⊢; omega⟩⟩
    | (x + 3) :: ys, h1, h2 =>
      Sum.inl ⟨((x + 2) :: ys, s), ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · omega
        · exact h1 z (List.mem_cons_of_mem _ hz'),
        by simp only [List.sum_cons] at h2 ⊢; omega⟩⟩
  invFun := fun p =>
    match p with
    | Sum.inr ⟨(ys, s), h1, h2⟩ =>
      ⟨(2 :: ys, s), ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · omega
        · exact h1 z hz',
        by simp only [List.sum_cons] at h2 ⊢; omega⟩⟩
    | Sum.inl ⟨([], s), _, h2⟩ =>
      ⟨([], s + 1), ⟨fun _ h => absurd h (List.not_mem_nil), by
        simp only [List.sum_nil, zero_add] at h2 ⊢; omega⟩⟩
    | Sum.inl ⟨(x :: ys, s), h1, h2⟩ =>
      ⟨((x + 1) :: ys, s), ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · have := h1 x List.mem_cons_self; omega
        · exact h1 z (List.mem_cons_of_mem _ hz'),
        by simp only [List.sum_cons] at h2 ⊢; omega⟩⟩
  left_inv := fun ⟨(xs, s), h1, h2⟩ => by
    cases xs with
    | nil =>
      simp only [List.sum_nil, zero_add] at h2
      apply Subtype.ext
      simp only [Prod.mk.injEq, true_and]
      omega
    | cons x ys =>
      match x, h1 with
      | 0, h1 => exact absurd (h1 0 List.mem_cons_self) (by omega)
      | 1, h1 => exact absurd (h1 1 List.mem_cons_self) (by omega)
      | 2, _ => rfl
      | x' + 3, _ => rfl
  right_inv := fun p => by
    rcases p with ⟨⟨ys, s⟩, h1, h2⟩ | ⟨⟨ys, s⟩, h1, h2⟩
    · cases ys with
      | nil =>
        apply congrArg Sum.inl
        apply Subtype.ext
        simp
      | cons x ys' =>
        have hx := h1 x List.mem_cons_self
        obtain ⟨x', rfl⟩ : ∃ x', x = x' + 2 := ⟨x - 2, by omega⟩
        rfl
    · rfl

private lemma count_N6unr (w : ℕ) :
    ∃ _ : Fintype (DeligneBasisIdx .N6unr w),
      Nat.card (DeligneBasisIdx .N6unr w) = Nat.fib (w + 1) := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    match w with
    | 0 =>
      let _ : Fintype (DeligneBasisIdx .N6unr 0) := Fintype.ofEquiv Unit N6ZeroEquiv.symm
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_congr N6ZeroEquiv, Fintype.card_unit]
      rfl
    | 1 =>
      let _ : Fintype (DeligneBasisIdx .N6unr 1) := Fintype.ofEquiv Unit N6OneEquiv.symm
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_congr N6OneEquiv, Fintype.card_unit]
      rfl
    | w + 2 =>
      obtain ⟨inst1, h1⟩ := ih (w + 1) (by omega)
      obtain ⟨inst0, h0⟩ := ih w (by omega)
      let _ := inst1
      let _ := inst0
      let _ : Fintype (DeligneBasisIdx .N6unr (w + 2)) :=
        Fintype.ofEquiv (DeligneBasisIdx .N6unr (w + 1) ⊕ DeligneBasisIdx .N6unr w)
          (N6SuccSuccEquiv w).symm
      refine ⟨inferInstance, ?_⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_congr (N6SuccSuccEquiv w), Fintype.card_sum,
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h1, h0]
      have hfib : Nat.fib (w + 2 + 1) = Nat.fib (w + 1) + Nat.fib (w + 1 + 1) := Nat.fib_add_two
      omega

private def N8ZeroEquiv : DeligneBasisIdx .N8 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨([], 0), ⟨fun _ h => absurd h (List.not_mem_nil), rfl⟩⟩
  left_inv := fun ⟨(xs, s), h1, h2⟩ => by
    cases xs with
    | nil =>
      simp only [List.map_nil, List.sum_nil, zero_add] at h2
      subst h2; rfl
    | cons x ys =>
      have hx := h1 x List.mem_cons_self
      simp only [List.map_cons, List.sum_cons] at h2
      omega
  right_inv _ := rfl

private def N8SuccEquiv (w : ℕ) :
    DeligneBasisIdx .N8 (w + 1) ≃
      DeligneBasisIdx .N8 w ⊕ DeligneBasisIdx .N8 w ⊕ DeligneBasisIdx .N8 w where
  toFun := fun ⟨(xs, s), h1, h2⟩ =>
    match xs, h1, h2 with
    | [], _, h2 =>
      Sum.inr (Sum.inr ⟨([], s - 1), ⟨fun _ h => absurd h (List.not_mem_nil), by
        simp only [List.map_nil, List.sum_nil, zero_add] at h2 ⊢; omega⟩⟩)
    | (0, ε) :: _, h1, _ =>
      absurd (h1 (0, ε) List.mem_cons_self) (by omega)
    | (1, false) :: ys, h1, h2 =>
      Sum.inl ⟨(ys, s), ⟨fun z hz => h1 z (List.mem_cons_of_mem _ hz), by
        simp only [List.map_cons, List.sum_cons] at h2 ⊢; omega⟩⟩
    | (1, true) :: ys, h1, h2 =>
      Sum.inr (Sum.inl ⟨(ys, s), ⟨fun z hz => h1 z (List.mem_cons_of_mem _ hz), by
        simp only [List.map_cons, List.sum_cons] at h2 ⊢; omega⟩⟩)
    | (x + 2, ε) :: ys, h1, h2 =>
      Sum.inr (Sum.inr ⟨((x + 1, ε) :: ys, s), ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · omega
        · exact h1 z (List.mem_cons_of_mem _ hz'),
        by simp only [List.map_cons, List.sum_cons] at h2 ⊢; omega⟩⟩)
  invFun := fun p =>
    match p with
    | Sum.inl ⟨(ys, s), h1, h2⟩ =>
      ⟨((1, false) :: ys, s), ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · omega
        · exact h1 z hz',
        by simp only [List.map_cons, List.sum_cons] at h2 ⊢; omega⟩⟩
    | Sum.inr (Sum.inl ⟨(ys, s), h1, h2⟩) =>
      ⟨((1, true) :: ys, s), ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · omega
        · exact h1 z hz',
        by simp only [List.map_cons, List.sum_cons] at h2 ⊢; omega⟩⟩
    | Sum.inr (Sum.inr ⟨([], s), _, h2⟩) =>
      ⟨([], s + 1), ⟨fun _ h => absurd h (List.not_mem_nil), by
        simp only [List.map_nil, List.sum_nil, zero_add] at h2 ⊢; omega⟩⟩
    | Sum.inr (Sum.inr ⟨((x, ε) :: ys, s), h1, h2⟩) =>
      ⟨((x + 1, ε) :: ys, s), ⟨fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz'
        · have := h1 (x, ε) List.mem_cons_self; omega
        · exact h1 z (List.mem_cons_of_mem _ hz'),
        by simp only [List.map_cons, List.sum_cons] at h2 ⊢; omega⟩⟩
  left_inv := fun ⟨(xs, s), h1, h2⟩ => by
    cases xs with
    | nil =>
      simp only [List.map_nil, List.sum_nil, zero_add] at h2
      apply Subtype.ext
      simp only [Prod.mk.injEq, true_and]
      omega
    | cons x ys =>
      rcases x with ⟨n, ε⟩
      match n, ε, h1 with
      | 0, ε, h1 => exact absurd (h1 (0, ε) List.mem_cons_self) (by omega)
      | 1, false, _ => rfl
      | 1, true, _ => rfl
      | n' + 2, ε, _ => rfl
  right_inv := fun p => by
    rcases p with ⟨⟨ys, s⟩, h1, h2⟩ | (⟨⟨ys, s⟩, h1, h2⟩ | ⟨⟨ys, s⟩, h1, h2⟩)
    · rfl
    · rfl
    · cases ys with
      | nil =>
        apply congrArg (fun q => Sum.inr (Sum.inr q))
        apply Subtype.ext
        simp
      | cons x ys' =>
        rcases x with ⟨n, ε⟩
        have hn := h1 (n, ε) List.mem_cons_self
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        rfl

private lemma count_N8 (w : ℕ) :
    ∃ _ : Fintype (DeligneBasisIdx .N8 w),
      Nat.card (DeligneBasisIdx .N8 w) = 3 ^ w := by
  induction w with
  | zero =>
    let _ : Fintype (DeligneBasisIdx .N8 0) := Fintype.ofEquiv Unit N8ZeroEquiv.symm
    refine ⟨inferInstance, ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_congr N8ZeroEquiv, Fintype.card_unit, pow_zero]
  | succ w ih =>
    obtain ⟨inst, h⟩ := ih
    let _ := inst
    let _ : Fintype (DeligneBasisIdx .N8 (w + 1)) :=
      Fintype.ofEquiv (DeligneBasisIdx .N8 w ⊕ DeligneBasisIdx .N8 w ⊕ DeligneBasisIdx .N8 w)
        (N8SuccEquiv w).symm
    refine ⟨inferInstance, ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (N8SuccEquiv w), Fintype.card_sum,
      Fintype.card_sum, ← Nat.card_eq_fintype_card, h, pow_succ]
    omega

end Table2Enumeration

theorem table_2_basis_counts_proved (lvl : DeligneLevel) (w : ℕ) :
    ∃ _ : Fintype (DeligneBasisIdx lvl w),
      Nat.card (DeligneBasisIdx lvl w) = deligneDim lvl w := by
  cases lvl with
  | N2 => exact count_N2 w
  | N3 => exact count_N3 w
  | N4 => exact count_N3 w
  | N6unr => exact count_N6unr w
  | N8 => exact count_N8 w

/-! ## Theorem 1.3(2): Deligne--Glanois Basis Transfer -/

theorem thm_1_3_part2_deligne_bases_proved
    (D : CMZVLevelData) (lvl : DeligneLevel) (w : ℕ)
    (b : Module.Basis (DeligneBasisIdx lvl w) ℚ (D.Hw w)) :
    (LinearIndependent ℚ (fun i => D.perH_Q.rangeRestrict (b i).1) ∧
      Submodule.span ℚ (Set.range (fun i => D.perH_Q.rangeRestrict (b i).1)) = D.ZNw_Q w) ∧
    (LinearIndependent Qbar (fun i => D.perH_Qbar.rangeRestrict ((1 : Qbar) ⊗ₜ[ℚ] (b i).1)) ∧
      Submodule.span Qbar (Set.range (fun i => D.perH_Qbar.rangeRestrict ((1 : Qbar) ⊗ₜ[ℚ] (b i).1))) =
        D.ZNw_Qbar w) ∧
    Module.finrank ℚ (D.ZNw_Q w) = deligneDim lvl w ∧
    Module.finrank Qbar (D.ZNw_Qbar w) = deligneDim lvl w := by
  have hiso := thm_1_3_part1_period_iso_proved D
  have hQ_inj : Function.Injective D.perH_Q.rangeRestrict.toLinearMap := hiso.1.1.1
  have hQbar_inj : Function.Injective D.perH_Qbar.rangeRestrict.toLinearMap := hiso.1.2.1
  -- Over ℚ
  have hQ_li : LinearIndependent ℚ (fun i => D.perH_Q.rangeRestrict (b i).1) := by
    have hcomp : (fun i => D.perH_Q.rangeRestrict (b i).1) =
        (D.perH_Q.rangeRestrict.toLinearMap.comp (D.Hw w).subtype) ∘ b := rfl
    rw [hcomp]
    exact b.linearIndependent.map' _ (by
      rw [LinearMap.ker_eq_bot]
      exact hQ_inj.comp Subtype.val_injective)
  have hQ_span : Submodule.span ℚ (Set.range (fun i => D.perH_Q.rangeRestrict (b i).1)) =
      D.ZNw_Q w := by
    have hrange : Set.range (fun i => D.perH_Q.rangeRestrict (b i).1) =
        D.perH_Q.rangeRestrict.toLinearMap '' ((D.Hw w).subtype '' Set.range b) := by
      ext y; simp [Set.mem_image, Set.mem_range]
    rw [hrange, ← Submodule.map_span, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
    rfl
  -- Over Qbar
  let bQbar : Module.Basis (DeligneBasisIdx lvl w) Qbar (Qbar ⊗[ℚ] D.Hw w) := b.baseChange Qbar
  let fQbar : (Qbar ⊗[ℚ] D.Hw w) →ₗ[Qbar] D.perH_Qbar.range :=
    D.perH_Qbar.rangeRestrict.toLinearMap.comp ((D.Hw w).subtype.baseChange Qbar)
  have hfQbar_inj : Function.Injective fQbar := by
    refine hQbar_inj.comp ?_
    change Function.Injective (LinearMap.lTensor Qbar (D.Hw w).subtype)
    exact lTensor_Qbar_injective (D.Hw w).subtype Subtype.val_injective
  have hfQbar_apply : ∀ i, fQbar (bQbar i) = D.perH_Qbar.rangeRestrict ((1 : Qbar) ⊗ₜ[ℚ] (b i).1) := by
    intro i
    simp only [fQbar, bQbar, LinearMap.comp_apply, Module.Basis.baseChange_apply,
      LinearMap.baseChange_tmul, Submodule.coe_subtype, AlgHom.toLinearMap_apply]
  have hQbar_li : LinearIndependent Qbar
      (fun i => D.perH_Qbar.rangeRestrict ((1 : Qbar) ⊗ₜ[ℚ] (b i).1)) := by
    have hcomp : (fun i => D.perH_Qbar.rangeRestrict ((1 : Qbar) ⊗ₜ[ℚ] (b i).1)) =
        fQbar ∘ bQbar := funext fun i => (hfQbar_apply i).symm
    rw [hcomp]
    exact bQbar.linearIndependent.map' fQbar (LinearMap.ker_eq_bot.mpr hfQbar_inj)
  have hQbar_span : Submodule.span Qbar
      (Set.range (fun i => D.perH_Qbar.rangeRestrict ((1 : Qbar) ⊗ₜ[ℚ] (b i).1))) = D.ZNw_Qbar w := by
    have hrange : Set.range (fun i => D.perH_Qbar.rangeRestrict ((1 : Qbar) ⊗ₜ[ℚ] (b i).1)) =
        fQbar '' Set.range bQbar := by
      ext y
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨bQbar i, ⟨i, rfl⟩, hfQbar_apply i⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (hfQbar_apply i).symm⟩
    rw [hrange, ← Submodule.map_span, bQbar.span_eq, Submodule.map_top]
    have hrange_eq : LinearMap.range ((D.Hw w).subtype.baseChange Qbar) = (D.Hw w).baseChange Qbar := by
      apply le_antisymm
      · rintro y ⟨t, rfl⟩
        induction t using TensorProduct.inductionOn with
        | tmul c x => simpa using Submodule.tmul_mem_baseChange_of_mem c x.2
        | add t₁ t₂ ht₁ ht₂ => rw [map_add]; exact Submodule.add_mem _ ht₁ ht₂
      · intro y hy
        rw [Submodule.baseChange_eq_span] at hy
        refine Submodule.span_induction ?_ (Submodule.zero_mem _)
          (fun a b _ _ ha hb => Submodule.add_mem _ ha hb)
          (fun c a _ ha => Submodule.smul_mem _ c ha) hy
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨(1 : Qbar) ⊗ₜ[ℚ] ⟨x, hx⟩, by simp⟩
    change LinearMap.range (D.perH_Qbar.rangeRestrict.toLinearMap.comp ((D.Hw w).subtype.baseChange Qbar)) =
      ((D.Hw w).baseChange Qbar).map D.perH_Qbar.rangeRestrict.toLinearMap
    rw [LinearMap.range_comp, hrange_eq]
  -- Exact dimensions
  obtain ⟨instFin, hcard⟩ := table_2_basis_counts_proved lvl w
  let _ := instFin
  have hfinHw : Module.finrank ℚ (D.Hw w) = deligneDim lvl w := by
    rw [Module.finrank_eq_card_basis b, ← Nat.card_eq_fintype_card, hcard]
  refine ⟨⟨hQ_li, hQ_span⟩, ⟨hQbar_li, hQbar_span⟩, ?_, ?_⟩
  · rw [(hiso.2.2 w).1, hfinHw]
  · rw [(hiso.2.2 w).2, hfinHw]

/-! ## Table 2 Hilbert Series & Unipotent-Tate Factorizations (Unconditional) -/

private lemma powerSeries_coeff_X_sq_mul (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * f) = PowerSeries.coeff n f := by
  rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]

private lemma hilbert_fib_eq (lvl : DeligneLevel)
    (hlvl : ∀ w, deligneDim lvl w = Nat.fib (w + 1)) :
    (1 - PowerSeries.X - PowerSeries.X ^ 2) * deligneHilbertSeries lvl = 1 := by
  ext n
  rw [sub_mul, sub_mul, one_mul, map_sub, map_sub]
  match n with
  | 0 =>
    simp [deligneHilbertSeries, hlvl, PowerSeries.coeff_zero_X_mul, sq, mul_assoc]
  | 1 =>
    simp only [deligneHilbertSeries, PowerSeries.coeff_mk, hlvl, PowerSeries.coeff_one,
      PowerSeries.coeff_succ_X_mul, one_ne_zero, ↓reduceIte]
    have hsq : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℚ) ^ 2 *
        PowerSeries.mk (fun w => (Nat.fib (w + 1) : ℚ))) = 0 := by
      rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
    rw [hsq]
    norm_num [Nat.fib]
  | n + 2 =>
    rw [PowerSeries.coeff_succ_X_mul, powerSeries_coeff_X_sq_mul]
    simp only [deligneHilbertSeries, PowerSeries.coeff_mk, hlvl, PowerSeries.coeff_one,
      Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    have hfib : Nat.fib (n + 2 + 1) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
      rw [show n + 2 + 1 = (n + 1) + 2 by omega, Nat.fib_add_two]
    push_cast [hfib]
    ring

private lemma hilbert_geom_eq (lvl : DeligneLevel) (r : ℕ)
    (hlvl : ∀ w, deligneDim lvl w = r ^ w) :
    (1 - (r : PowerSeries ℚ) * PowerSeries.X) * deligneHilbertSeries lvl = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc]
  have hsmul : ((r : PowerSeries ℚ) * (PowerSeries.X * deligneHilbertSeries lvl)) =
      (r : ℚ) • (PowerSeries.X * deligneHilbertSeries lvl) := by
    rw [Algebra.smul_def]
    simp
  rw [hsmul, map_smul, smul_eq_mul]
  match n with
  | 0 =>
    simp [deligneHilbertSeries, hlvl, PowerSeries.coeff_zero_X_mul]
  | n + 1 =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [deligneHilbertSeries, PowerSeries.coeff_mk, hlvl, PowerSeries.coeff_one,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [pow_succ']
    push_cast
    ring

theorem table_2_hilbert_series_proved :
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
      ((1 - PowerSeries.X) * deligneHilbertSeries .N8) = 1 - PowerSeries.X) := by
  have h2 : (1 - PowerSeries.X - PowerSeries.X ^ 2) * deligneHilbertSeries .N2 = 1 :=
    hilbert_fib_eq .N2 (fun _ => rfl)
  have h3 : (1 - 2 * PowerSeries.X) * deligneHilbertSeries .N3 = 1 := by
    simpa using hilbert_geom_eq .N3 2 (fun _ => rfl)
  have h4 : (1 - 2 * PowerSeries.X) * deligneHilbertSeries .N4 = 1 := by
    simpa using hilbert_geom_eq .N4 2 (fun _ => rfl)
  have h6 : (1 - PowerSeries.X - PowerSeries.X ^ 2) * deligneHilbertSeries .N6unr = 1 :=
    hilbert_fib_eq .N6unr (fun _ => rfl)
  have h8 : (1 - 3 * PowerSeries.X) * deligneHilbertSeries .N8 = 1 := by
    simpa using hilbert_geom_eq .N8 3 (fun _ => rfl)
  refine ⟨h2, h3, h4, h6, h8, ?_, ?_, ?_, ?_⟩
  · calc (1 - PowerSeries.X - PowerSeries.X ^ 2) * ((1 - PowerSeries.X ^ 2) * deligneHilbertSeries .N2)
        = (1 - PowerSeries.X ^ 2) * ((1 - PowerSeries.X - PowerSeries.X ^ 2) * deligneHilbertSeries .N2) := by ring
      _ = (1 - PowerSeries.X ^ 2) * 1 := by rw [h2]
      _ = 1 - PowerSeries.X ^ 2 := mul_one _
  · calc (1 - 2 * PowerSeries.X) * ((1 - PowerSeries.X) * deligneHilbertSeries .N3)
        = (1 - PowerSeries.X) * ((1 - 2 * PowerSeries.X) * deligneHilbertSeries .N3) := by ring
      _ = (1 - PowerSeries.X) * 1 := by rw [h3]
      _ = 1 - PowerSeries.X := mul_one _
  · calc (1 - PowerSeries.X - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * deligneHilbertSeries .N6unr)
        = (1 - PowerSeries.X) * ((1 - PowerSeries.X - PowerSeries.X ^ 2) * deligneHilbertSeries .N6unr) := by ring
      _ = (1 - PowerSeries.X) * 1 := by rw [h6]
      _ = 1 - PowerSeries.X := mul_one _
  · calc (1 - 3 * PowerSeries.X) * ((1 - PowerSeries.X) * deligneHilbertSeries .N8)
        = (1 - PowerSeries.X) * ((1 - 3 * PowerSeries.X) * deligneHilbertSeries .N8) := by ring
      _ = (1 - PowerSeries.X) * 1 := by rw [h8]
      _ = 1 - PowerSeries.X := mul_one _

/-! ## Theorem 1.3(3): Numerical Transfer of Motivic Galois Descents -/

theorem thm_1_3_part3_galois_descent_transfer_proved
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
        (⊤ : Submodule Qbar imQbar)) := by
  intro imQ imQbar
  -- Over ℚ
  let fQ : H' →ₐ[ℚ] ℂ := D.perH_Q.comp ι
  have hfQ_inj : Function.Injective fQ.rangeRestrict.toLinearMap := by
    intro x y h
    exact ((perH_Q_injective D).comp hι) (Subtype.ext_iff.mp h)
  have hQ_li : LinearIndependent ℚ (fun i => fQ.rangeRestrict (b i)) :=
    b.linearIndependent.map' fQ.rangeRestrict.toLinearMap (LinearMap.ker_eq_bot.mpr hfQ_inj)
  have hQ_span : Submodule.span ℚ (Set.range (fun i => fQ.rangeRestrict (b i))) =
      (⊤ : Submodule ℚ imQ) := by
    have hrange : Set.range (fun i => fQ.rangeRestrict (b i)) =
        fQ.rangeRestrict.toLinearMap '' Set.range b := by
      ext y; simp [Set.mem_image, Set.mem_range]
    rw [hrange, ← Submodule.map_span, b.span_eq, Submodule.map_top, LinearMap.range_eq_top]
    exact fQ.rangeRestrict_surjective
  -- Over Qbar
  let fQbar : (Qbar ⊗[ℚ] H') →ₐ[Qbar] ℂ :=
    D.perH_Qbar.comp (Algebra.TensorProduct.map (AlgHom.id Qbar Qbar) ι)
  have hmap_inj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id Qbar Qbar) ι) := by
    change Function.Injective (LinearMap.lTensor Qbar ι.toLinearMap)
    exact lTensor_Qbar_injective ι.toLinearMap hι
  have hfQbar_inj : Function.Injective fQbar.rangeRestrict.toLinearMap := by
    intro x y h
    exact ((perH_Qbar_injective D).comp hmap_inj) (Subtype.ext_iff.mp h)
  let bQbar : Module.Basis I Qbar (Qbar ⊗[ℚ] H') := b.baseChange Qbar
  have hbQbar_apply : ∀ i, fQbar.rangeRestrict.toLinearMap (bQbar i) =
      fQbar.rangeRestrict ((1 : Qbar) ⊗ₜ[ℚ] (b i)) := fun i => by
    simp [bQbar, Module.Basis.baseChange_apply]
  have hQbar_li : LinearIndependent Qbar
      (fun i => fQbar.rangeRestrict ((1 : Qbar) ⊗ₜ[ℚ] (b i))) := by
    have hcomp : (fun i => fQbar.rangeRestrict ((1 : Qbar) ⊗ₜ[ℚ] (b i))) =
        fQbar.rangeRestrict.toLinearMap ∘ bQbar := funext fun i => (hbQbar_apply i).symm
    rw [hcomp]
    exact bQbar.linearIndependent.map' fQbar.rangeRestrict.toLinearMap
      (LinearMap.ker_eq_bot.mpr hfQbar_inj)
  have hQbar_span : Submodule.span Qbar
      (Set.range (fun i => fQbar.rangeRestrict ((1 : Qbar) ⊗ₜ[ℚ] (b i)))) =
      (⊤ : Submodule Qbar imQbar) := by
    have hrange : Set.range (fun i => fQbar.rangeRestrict ((1 : Qbar) ⊗ₜ[ℚ] (b i))) =
        fQbar.rangeRestrict.toLinearMap '' Set.range bQbar := by
      ext y
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨bQbar i, ⟨i, rfl⟩, hbQbar_apply i⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (hbQbar_apply i).symm⟩
    rw [hrange, ← Submodule.map_span, bQbar.span_eq, Submodule.map_top, LinearMap.range_eq_top]
    exact fQbar.rangeRestrict_surjective
  exact ⟨⟨hQ_li, hQ_span⟩, ⟨hQbar_li, hQbar_span⟩⟩

/-! ## Section 5 Weight-1 Identities (Unconditional) -/

private lemma complex_one_sub_exp_I_mul (θ : ℝ) :
    1 - Complex.exp ((θ : ℂ) * Complex.I) =
      ((2 * Real.sin (θ / 2) : ℝ) : ℂ) *
        Complex.exp (((θ / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  have hhalf : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  have hneg : Complex.exp ((-((θ / 2 : ℝ) : ℂ)) * Complex.I) *
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hpi : Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -Complex.I := by
    rw [show ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by
      push_cast; ring]
    rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
  have hexp_split : Complex.exp (((θ / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      (-Complex.I) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [show ((θ / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I =
      ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I + ((θ / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_add, hpi]
  rw [hexp_split]
  have hsin : ((2 * Real.sin (θ / 2) : ℝ) : ℂ) * (-Complex.I) =
      Complex.exp ((-((θ / 2 : ℝ) : ℂ)) * Complex.I) -
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [show (-((θ / 2 : ℝ) : ℂ)) * Complex.I = (((-(θ / 2) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_sin]
    ring
  calc 1 - Complex.exp ((θ : ℂ) * Complex.I)
      = (Complex.exp ((-((θ / 2 : ℝ) : ℂ)) * Complex.I) -
          Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [sub_mul, hneg, hhalf]
    _ = ((2 * Real.sin (θ / 2) : ℝ) : ℂ) * (-Complex.I) *
          Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by rw [← hsin]
    _ = ((2 * Real.sin (θ / 2) : ℝ) : ℂ) *
          ((-Complex.I) * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)) := by ring

private lemma complex_one_sub_exp_neg_I_mul (θ : ℝ) :
    1 - (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      ((2 * Real.sin (θ / 2) : ℝ) : ℂ) *
        Complex.exp (((Real.pi / 2 - θ / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_neg]
  have h1 := complex_one_sub_exp_I_mul (-θ)
  rw [show ((-θ : ℝ) : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) by push_cast; ring] at h1
  rw [h1]
  have hsin : Real.sin (-θ / 2) = -Real.sin (θ / 2) := by
    rw [neg_div, Real.sin_neg]
  have hexp : Complex.exp (((-θ / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
      -Complex.exp (((Real.pi / 2 - θ / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [show ((-θ / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I =
      ((Real.pi / 2 - θ / 2 : ℝ) : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  rw [hsin, hexp]
  push_cast
  ring

private lemma complex_log_pos_mul_exp_I (r φ : ℝ) (hr : 0 < r)
    (hlo : -Real.pi < φ) (hhi : φ ≤ Real.pi) :
    Complex.log ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      Complex.log (r : ℂ) + (φ : ℂ) * Complex.I := by
  have hr_eq : (r : ℂ) = Complex.exp (Complex.log (r : ℂ)) :=
    (Complex.exp_log (by exact_mod_cast hr.ne')).symm
  have hlogr_im : (Complex.log (r : ℂ)).im = 0 := by
    rw [← Complex.ofReal_log hr.le, Complex.ofReal_im]
  conv_lhs => rw [hr_eq]
  rw [← Complex.exp_add, Complex.log_exp]
  · simp [hlogr_im, hlo]
  · simp [hlogr_im, hhi]

theorem sec5_weight1_cmzv_identities_proved :
    (∀ (N : ℕ), 3 ≤ N →
      -Complex.log (1 - zetaN N) + Complex.log (1 - (zetaN N)⁻¹) =
        (Real.pi : ℂ) * Complex.I * (1 - 2 / (N : ℂ)) ∧
      (1 - 2 / (N : ℂ)) ≠ 0) ∧
    (-Complex.log (1 - zetaN 6) = Complex.I * (Real.pi : ℂ) / 3) := by
  have hN_ge3 : ∀ (N : ℕ), 3 ≤ N →
      -Complex.log (1 - zetaN N) + Complex.log (1 - (zetaN N)⁻¹) =
        (Real.pi : ℂ) * Complex.I * (1 - 2 / (N : ℂ)) ∧
      (1 - 2 / (N : ℂ)) ≠ 0 := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hN_ge3R : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    set θ : ℝ := 2 * Real.pi / (N : ℝ)
    have hzeta : zetaN N = Complex.exp ((θ : ℂ) * Complex.I) := by
      simp only [zetaN, θ]
      congr 1; push_cast; ring
    have hhalf_pos : 0 < θ / 2 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      dsimp only [θ]; positivity
    have hhalf_le : θ / 2 ≤ Real.pi / 3 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have : θ / 2 = Real.pi / (N : ℝ) := by dsimp only [θ]; ring
      rw [this]
      exact div_le_div_of_nonneg_left hpi.le (by positivity) hN_ge3R
    have hsin_pos : 0 < 2 * Real.sin (θ / 2) := by
      have hsin : 0 < Real.sin (θ / 2) :=
        Real.sin_pos_of_pos_of_lt_pi hhalf_pos (lt_of_le_of_lt hhalf_le (by linarith [Real.pi_pos]))
      linarith
    have hlog1 : Complex.log (1 - zetaN N) =
        Complex.log ((2 * Real.sin (θ / 2) : ℝ) : ℂ) +
          ((θ / 2 - Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hzeta, complex_one_sub_exp_I_mul]
      exact complex_log_pos_mul_exp_I _ _ hsin_pos
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hlog2 : Complex.log (1 - (zetaN N)⁻¹) =
        Complex.log ((2 * Real.sin (θ / 2) : ℝ) : ℂ) +
          ((Real.pi / 2 - θ / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hzeta, complex_one_sub_exp_neg_I_mul]
      exact complex_log_pos_mul_exp_I _ _ hsin_pos
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    constructor
    · rw [hlog1, hlog2]
      simp only [θ]
      push_cast
      have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hNc]
      ring
    · have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      intro h0
      have h2 : (N : ℂ) = 2 := by
        have := congrArg (fun z => z * (N : ℂ)) h0
        simp only [zero_mul, sub_mul, one_mul, div_mul_cancel₀ _ hNc] at this
        linear_combination this
      have : N = 2 := by exact_mod_cast h2
      omega
  refine ⟨hN_ge3, ?_⟩
  -- N = 6: 1 - zetaN 6 = exp(-I * π / 3)
  have hzeta6 : zetaN 6 = Complex.exp (((2 * Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
    simp only [zetaN]
    congr 1; push_cast; ring
  have hsin6 : 2 * Real.sin ((2 * Real.pi / 6) / 2) = 1 := by
    have : (2 * Real.pi / 6) / 2 = Real.pi / 6 := by ring
    rw [this, Real.sin_pi_div_six]
    norm_num
  have h1m6 : 1 - zetaN 6 = Complex.exp ((-((Real.pi / 3 : ℝ) : ℂ)) * Complex.I) := by
    rw [hzeta6, complex_one_sub_exp_I_mul, hsin6]
    simp only [Complex.ofReal_one, one_mul]
    congr 1
    push_cast
    ring
  rw [h1m6, Complex.log_exp]
  · push_cast; ring
  · simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    linarith [Real.pi_pos]
  · simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    linarith [Real.pi_pos]

/-! ## Section 5 Weight-3 Lift Caveat -/

theorem sec5_weight3_lift_caveat_proved
    (hDir : AlgebraicIndependent Qbar SDirIndex.val) :
    ∀ q : ℚ, riemannZeta 3 + T_const ^ 2 * Complex.log 2 ≠ (q : ℂ) * riemannZeta 3 := by
  intro q heq
  let hnc3 : NonCriticalPair 3 (1 : DirichletCharacter ℂ 1) := by
    refine ⟨by omega, DirichletCharacter.isPrimitive_one_level_one, by omega, ?_⟩
    have hu : IsUnit (-1 : ZMod 1) := isUnit_of_subsingleton _
    rw [MulChar.one_apply hu]
    norm_num
  let idx3 : NonCriticalIndex := ⟨3, 1, inferInstance, 1, hnc3⟩
  let iPi : SDirIndex := SDirIndex.pi
  let iLog2 : SDirIndex := SDirIndex.logPrime ⟨2, Nat.prime_two⟩
  let iZ3 : SDirIndex := SDirIndex.lValue idx3
  have hval3 : SDirIndex.val iZ3 = riemannZeta 3 := by
    change (1 : DirichletCharacter ℂ 1).LFunction ((3 : ℕ) : ℂ) = riemannZeta 3
    rw [DirichletCharacter.LFunction_modOne_eq]
    norm_num
  have hvalPi : SDirIndex.val iPi = (Real.pi : ℂ) := rfl
  have hvalLog2 : SDirIndex.val iLog2 = Complex.log 2 := by
    simp [iLog2, SDirIndex.val]
  have hTsq : T_const ^ 2 = -4 * (Real.pi : ℂ) ^ 2 := by
    simp only [T_const]
    ring_nf
    rw [Complex.I_sq]
    ring
  let P : MvPolynomial SDirIndex Qbar :=
    MvPolynomial.C (1 - (q : Qbar)) * MvPolynomial.X iZ3 -
      MvPolynomial.C (4 : Qbar) * (MvPolynomial.X iPi) ^ 2 * MvPolynomial.X iLog2
  have hPeval : MvPolynomial.aeval SDirIndex.val P = 0 := by
    simp only [P, map_sub, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      hval3, hvalPi, hvalLog2, map_one, map_ratCast, map_ofNat]
    rw [hTsq] at heq
    linear_combination heq
  have hPzero : P = 0 := algebraicIndependent_iff.mp hDir P hPeval
  let evalPt : SDirIndex → Qbar := fun s =>
    match s with
    | .pi => 1
    | .logPrime _ => 1
    | .lValue _ => 0
  have hev : MvPolynomial.eval evalPt P = -(4 : Qbar) := by
    simp [P, evalPt, iZ3, iPi, iLog2]
  have hev0 : MvPolynomial.eval evalPt P = 0 := by
    rw [hPzero, map_zero]
  rw [hev] at hev0
  exact (neg_ne_zero.mpr (by norm_num : (4 : Qbar) ≠ 0)) hev0

end CatalanTranscendence.Proofs
