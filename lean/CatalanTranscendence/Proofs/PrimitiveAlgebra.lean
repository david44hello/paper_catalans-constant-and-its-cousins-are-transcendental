/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module
public import CatalanTranscendence.Defs.Core
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-! # Section 2: Primitive-Extension Algebraic Independence Criterion (Lemma 2.1)

Pure-Mathlib proof of Lemma 2.1 (`lem:prim-criterion`): transfers `ℚ`-linearly independent
extension-period algebraic independence over `ℚ̄(π)` (`CompanionGoe26aInput`, UNREFEREED
`[Goe26a, Thm. 1.1(2) & Cor. 1.3]`) to arbitrary finite `ℚ̄`-linearly independent families across
positive weights, with arbitrary invertible `ℚ̄`-linear transformations, rescalings in `ℚ̄ˣ`,
shifts in `T^k ℚ̄ ⊂ ℚ̄(π)`, and adjoining `π` over `ℚ̄`.
-/

@[expose] public section
noncomputable section

namespace CatalanTranscendence.Proofs

open scoped TensorProduct
open Complex Finset CatalanTranscendence

/-! ## Membership of `i`, `π`, and `T^k` in `Qbar` and `QbarPi` -/

/-- `Complex.I ∈ Qbar` since `i² + 1 = 0`. -/
theorem I_mem_Qbar : Complex.I ∈ Qbar := by
  refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
  · exact (Polynomial.monic_X_pow 2).add_of_left (by simp)
  · simp [Complex.I_sq]

/-- `(Real.pi : ℂ) ∈ QbarPi`. -/
theorem pi_mem_QbarPi : (Real.pi : ℂ) ∈ QbarPi :=
  IntermediateField.subset_adjoin Qbar {(Real.pi : ℂ)} (Set.mem_singleton _)

/-- Every element of `Qbar` lies in `QbarPi`. -/
theorem mem_QbarPi_of_mem_Qbar {z : ℂ} (hz : z ∈ Qbar) : z ∈ QbarPi :=
  QbarPi.algebraMap_mem ⟨z, hz⟩

/-- `T_const = 2πi ∈ QbarPi`. -/
theorem T_const_mem_QbarPi : T_const ∈ QbarPi := by
  unfold T_const
  have h2 : (2 : ℂ) ∈ QbarPi := mem_QbarPi_of_mem_Qbar (Qbar.algebraMap_mem (2 : ℚ))
  have hI : Complex.I ∈ QbarPi := mem_QbarPi_of_mem_Qbar I_mem_Qbar
  exact QbarPi.mul_mem (QbarPi.mul_mem h2 pi_mem_QbarPi) hI

/-- `T_const ^ k ∈ QbarPi` for every `k : ℕ`. -/
theorem T_const_pow_mem_QbarPi (k : ℕ) : T_const ^ k ∈ QbarPi :=
  QbarPi.pow_mem T_const_mem_QbarPi k

/-! ## General Algebraic Independence Transfer Lemmas -/

/-- If `x : J → A` is algebraically independent over a field `K` and `y : I → A` is another
finite family of the same cardinality generating the same `K`-subalgebra
`Algebra.adjoin K (range y) = Algebra.adjoin K (range x)`, then `y` is algebraically
independent over `K`. -/
theorem algebraicIndependent_of_adjoin_eq_of_card_eq
    {K A I J : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [Fintype I] [Fintype J]
    {x : J → A} {y : I → A}
    (hx : AlgebraicIndependent K x)
    (hcard : Fintype.card I = Fintype.card J)
    (hadj : Algebra.adjoin K (Set.range y) = Algebra.adjoin K (Set.range x)) :
    AlgebraicIndependent K y := by
  let S : Subalgebra K A := Algebra.adjoin K (Set.range x)
  have hx_mem : ∀ j, x j ∈ S := fun j => Algebra.subset_adjoin (Set.mem_range_self j)
  have hy_mem : ∀ i, y i ∈ S := fun i => by
    change y i ∈ Algebra.adjoin K (Set.range x)
    rw [← hadj]
    exact Algebra.subset_adjoin (Set.mem_range_self i)
  let xS : J → S := fun j => ⟨x j, hx_mem j⟩
  let yS : I → S := fun i => ⟨y i, hy_mem i⟩
  have hxS_ind : AlgebraicIndependent K xS := by
    have hcomp : S.val ∘ xS = x := rfl
    exact AlgebraicIndependent.of_comp S.val (by rwa [hcomp])
  have hxS_top : Algebra.adjoin K (Set.range xS) = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [Algebra.map_top, Subalgebra.range_val, AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  have hyS_top : Algebra.adjoin K (Set.range yS) = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [Algebra.map_top, Subalgebra.range_val, AlgHom.map_adjoin, ← Set.range_comp]
    exact hadj
  have hxS_alg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range xS)) S := by
    refine ⟨fun s => ?_⟩
    have hs : s ∈ Algebra.adjoin K (Set.range xS) := by rw [hxS_top]; trivial
    exact isAlgebraic_algebraMap (⟨s, hs⟩ : Algebra.adjoin K (Set.range xS))
  have hyS_alg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range yS)) S := by
    refine ⟨fun s => ?_⟩
    have hs : s ∈ Algebra.adjoin K (Set.range yS) := by rw [hyS_top]; trivial
    exact isAlgebraic_algebraMap (⟨s, hs⟩ : Algebra.adjoin K (Set.range yS))
  have hxS_tb : IsTranscendenceBasis K xS :=
    (hxS_ind.isTranscendenceBasis_iff_isAlgebraic).mpr hxS_alg
  have htrdeg : Algebra.trdeg K S = (Fintype.card J : Cardinal) := by
    rw [← hxS_tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
  have hyS_tb : IsTranscendenceBasis K yS := by
    refine Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite K yS ?_
    rw [htrdeg, Cardinal.mk_fintype, hcard]
  exact hyS_tb.1.map' (f := S.val) Subtype.val_injective

/-- Affine rescalings (`λ_i ≠ 0`) and shifts (`s_i ∈ K`) preserve algebraic independence over `K`
for any finite family. -/
theorem algebraicIndependent_affine_finite
    {K A I : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [Fintype I]
    {x : I → A} (hx : AlgebraicIndependent K x)
    (lam shift : I → K) (hlam : ∀ i, lam i ≠ 0) :
    AlgebraicIndependent K (fun i => algebraMap K A (lam i) * x i + algebraMap K A (shift i)) := by
  let y : I → A := fun i => algebraMap K A (lam i) * x i + algebraMap K A (shift i)
  refine algebraicIndependent_of_adjoin_eq_of_card_eq hx rfl ?_
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
      (Subalgebra.algebraMap_mem _ _)
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hxi : x i = algebraMap K A (lam i)⁻¹ * (y i - algebraMap K A (shift i)) := by
      dsimp only [y]
      rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hlam i), map_one, one_mul]
    rw [hxi]
    exact mul_mem (Subalgebra.algebraMap_mem _ _)
      (sub_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (Subalgebra.algebraMap_mem _ _))

/-- Tower law: if `t` is transcendental over a field `K` (`L = K(t)`) and `f : I → A` is
algebraically independent over `L`, then `Option.elim · t f` is algebraically independent
over `K`. -/
theorem algebraicIndependent_adjoin_transcendental
    {K A I : Type} [Field K] [Field A] [Algebra K A]
    {t : A} (ht : Transcendental K t)
    {f : I → A}
    (hf : AlgebraicIndependent (IntermediateField.adjoin K {t}) f) :
    AlgebraicIndependent K (fun o : Option I => Option.elim o t f) := by
  let L := IntermediateField.adjoin K {t}
  have htL : t ∈ L := IntermediateField.subset_adjoin K {t} (Set.mem_singleton t)
  rw [algebraicIndependent_iff]
  intro p hp
  let e : MvPolynomial (Option I) K ≃ₐ[K] MvPolynomial I (Polynomial K) :=
    MvPolynomial.optionEquivRight K I
  let evT : Polynomial K →ₐ[K] L := Polynomial.aeval ⟨t, htL⟩
  let q : MvPolynomial I L := MvPolynomial.map evT.toRingHom (e p)
  have hq : MvPolynomial.aeval f q = 0 := by
    have hcomm : MvPolynomial.aeval f q =
        MvPolynomial.aeval (fun o : Option I => Option.elim o t f) p := by
      let Φ₁ : MvPolynomial (Option I) K →ₐ[K] A :=
        ((MvPolynomial.aeval f).restrictScalars K).comp
          ((MvPolynomial.mapAlgHom evT).comp e.toAlgHom)
      let Φ₂ : MvPolynomial (Option I) K →ₐ[K] A :=
        MvPolynomial.aeval (fun o : Option I => Option.elim o t f)
      change Φ₁ p = Φ₂ p
      congr 1
      apply MvPolynomial.algHom_ext
      intro o
      cases o with
      | none =>
        simp [Φ₁, Φ₂, e, evT, MvPolynomial.optionEquivRight]
      | some i =>
        simp [Φ₁, Φ₂, e, evT, MvPolynomial.optionEquivRight]
    rw [hcomm, hp]
  have hq0 : q = 0 := (algebraicIndependent_iff.mp hf) q hq
  have hev_inj : Function.Injective evT.toRingHom := by
    have hcomp : Function.Injective (L.val.comp evT) := by
      have heq : (L.val.comp evT) = Polynomial.aeval t := by
        apply Polynomial.algHom_ext
        simp [evT]
      rw [heq]
      exact (transcendental_iff_injective).mp ht
    exact Function.Injective.of_comp (f := L.val) hcomp
  have hep0 : e p = 0 := by
    apply MvPolynomial.map_injective evT.toRingHom hev_inj
    simpa [q, map_zero] using hq0
  exact e.injective (by simpa [map_zero] using hep0)

/-! ## Finite Rational Support and Basis Extension in `Qbar ⊗[ℚ] V` -/

/-- Any single element of `Qbar ⊗[ℚ] V` lies in the `Qbar`-span of `{1 ⊗ₜ w | w ∈ T}` for some
finite set `T : Finset V`. -/
private lemma exists_finset_support_tensor {V : Type} [AddCommGroup V] [Module ℚ V]
    (x : Qbar ⊗[ℚ] V) :
    ∃ T : Finset V,
      x ∈ Submodule.span Qbar ((fun w : V => (1 : Qbar) ⊗ₜ[ℚ] w) '' (T : Set V)) := by
  induction x using TensorProduct.inductionOn with
  | tmul c w =>
    refine ⟨{w}, ?_⟩
    have hcw : c ⊗ₜ[ℚ] w = c • ((1 : Qbar) ⊗ₜ[ℚ] w) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hcw]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨w, by simp, rfl⟩)
  | add x y hx hy =>
    rcases hx with ⟨Tx, hTx⟩
    rcases hy with ⟨Ty, hTy⟩
    classical
    refine ⟨Tx ∪ Ty, Submodule.add_mem _ ?_ ?_⟩
    · exact Submodule.span_mono (Set.image_mono (by simp)) hTx
    · exact Submodule.span_mono (Set.image_mono (by simp)) hTy

/-- For any finite family `v : ι → Qbar ⊗[ℚ] V` (`[Fintype ι]`), there exists `m : ℕ` and a
`ℚ`-linearly independent tuple `e : Fin m → V` such that every `v i` is a `Qbar`-linear
combination of `(1 : Qbar) ⊗ₜ[ℚ] (e j)`. -/
private lemma exists_rat_basis_for_tensor_family
    {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι]
    (v : ι → Qbar ⊗[ℚ] V) :
    ∃ (m : ℕ) (e : Fin m → V) (A : ι → Fin m → Qbar),
      LinearIndependent ℚ e ∧
      ∀ i : ι, v i = ∑ j : Fin m, A i j • ((1 : Qbar) ⊗ₜ[ℚ] e j) := by
  classical
  have hsupp : ∀ i : ι, ∃ T : Finset V,
      v i ∈ Submodule.span Qbar ((fun w : V => (1 : Qbar) ⊗ₜ[ℚ] w) '' (T : Set V)) :=
    fun i => exists_finset_support_tensor (v i)
  choose Tf hTf using hsupp
  let T : Finset V := Finset.univ.biUnion Tf
  let W : Submodule ℚ V := Submodule.span ℚ (T : Set V)
  have : Module.Finite ℚ W := Module.Finite.span_of_finite ℚ T.finite_toSet
  let bW := Module.finBasis ℚ W
  let m := Module.finrank ℚ W
  let e : Fin m → V := fun j => (bW j : V)
  have he_li : LinearIndependent ℚ e :=
    bW.linearIndependent.map' W.subtype W.ker_subtype
  have hmem : ∀ i : ι, v i ∈ Submodule.span Qbar (Set.range (fun j : Fin m => (1 : Qbar) ⊗ₜ[ℚ] e j)) := by
    intro i
    have h1 : v i ∈ Submodule.span Qbar ((fun w : V => (1 : Qbar) ⊗ₜ[ℚ] w) '' (T : Set V)) :=
      Submodule.span_mono (Set.image_mono (Finset.subset_biUnion_of_mem Tf (Finset.mem_univ i))) (hTf i)
    refine Submodule.span_le.mpr ?_ h1
    rintro _ ⟨w, hwT, rfl⟩
    have hwW : w ∈ W := Submodule.subset_span hwT
    have hrepr : w = ∑ j : Fin m, bW.repr ⟨w, hwW⟩ j • e j := by
      have h := congrArg Subtype.val (bW.sum_repr ⟨w, hwW⟩).symm
      rw [AddSubmonoidClass.coe_finsetSum] at h
      exact h
    change (1 : Qbar) ⊗ₜ[ℚ] w ∈ Submodule.span Qbar (Set.range (fun j : Fin m => (1 : Qbar) ⊗ₜ[ℚ] e j))
    rw [hrepr, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ (fun j _ => ?_)
    have hsmul : (1 : Qbar) ⊗ₜ[ℚ] (bW.repr ⟨w, hwW⟩ j • e j) =
        (algebraMap ℚ Qbar (bW.repr ⟨w, hwW⟩ j)) • ((1 : Qbar) ⊗ₜ[ℚ] e j) := by
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, smul_eq_mul, mul_one]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hcoeff : ∀ i : ι, ∃ a : Fin m → Qbar, v i = ∑ j : Fin m, a j • ((1 : Qbar) ⊗ₜ[ℚ] e j) := by
    intro i
    have hi := hmem i
    rw [Submodule.mem_span_range_iff_exists_fun] at hi
    rcases hi with ⟨a, ha⟩
    exact ⟨a, ha.symm⟩
  choose A hA using hcoeff
  exact ⟨m, e, A, he_li, hA⟩

/-- Extending a `K`-linearly independent family of rows `A : ι → (Fin m → K)` to a basis of
`Fin m → K` gives a finite complement index `r` and rows `B : ι ⊕ Fin r → (Fin m → K)` whose
`K`-span is all of `Fin m → K` and whose cardinality `|ι| + r = m`. -/
private lemma extend_rows_to_full_span
    {K ι : Type} [Field K] [Fintype ι] {m : ℕ}
    (A : ι → (Fin m → K)) (hA : LinearIndependent K A) :
    ∃ (r : ℕ) (B : ι ⊕ Fin r → (Fin m → K)),
      (∀ i, B (Sum.inl i) = A i) ∧
      Fintype.card (ι ⊕ Fin r) = m ∧
      Submodule.span K (Set.range B) = ⊤ := by
  classical
  let U : Submodule K (Fin m → K) := Submodule.span K (Set.range A)
  obtain ⟨C, hUC⟩ := Submodule.exists_isCompl U
  let r := Module.finrank K C
  let bC := Module.finBasis K C
  let B : ι ⊕ Fin r → (Fin m → K) := Sum.elim A (fun j => (bC j : Fin m → K))
  have hrange : Set.range B = Set.range A ∪ Set.range (fun j : Fin r => (bC j : Fin m → K)) := by
    ext z
    simp only [Set.mem_range, Set.mem_union, Sum.exists, B, Sum.elim_inl, Sum.elim_inr]
  have hspan : Submodule.span K (Set.range B) = ⊤ := by
    rw [hrange, Submodule.span_union]
    have hCspan : Submodule.span K (Set.range (fun j : Fin r => (bC j : Fin m → K))) = C := by
      have : (fun j : Fin r => (bC j : Fin m → K)) = C.subtype ∘ bC := rfl
      rw [this, Set.range_comp, ← Submodule.map_span, bC.span_eq, Submodule.map_top,
        Submodule.range_subtype]
    rw [hCspan]
    exact hUC.sup_eq_top
  have hcardU : Module.finrank K U = Fintype.card ι := finrank_span_eq_card hA
  have hcard : Fintype.card (ι ⊕ Fin r) = m := by
    rw [Fintype.card_sum, Fintype.card_fin, ← hcardU]
    have hsum := Submodule.finrank_add_eq_of_isCompl hUC
    simpa [r, Module.finrank_fin_fun] using hsum
  exact ⟨r, B, fun _ => rfl, hcard, hspan⟩

/-! ## Proof of Lemma 2.1 (`lem:prim-criterion`) -/

/-- Complete proof of **Lemma 2.1 (`lem:prim-criterion`)** in pure Mathlib from
`CompanionGoe26aInput`. -/
theorem lemma_2_1_prim_criterion_proved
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
          (fun p => (lam p.1 p.2 : ℂ) * α p.1 p.2 + (c p.1 p.2 : ℂ) * T_const ^ p.1.1)) := by
  classical
  let : ∀ k : S, Fintype (ι k) := fun k => Fintype.ofFinite (ι k)
  -- Step 1: For each k ∈ S, find a finite ℚ-basis e_k of the rational support of v_k
  have hrat : ∀ k : S, ∃ (m : ℕ) (e : Fin m → E.V F k.1) (A : ι k → Fin m → Qbar),
      LinearIndependent ℚ e ∧
      ∀ i : ι k, v k i = ∑ j : Fin m, A i j • ((1 : Qbar) ⊗ₜ[ℚ] e j) :=
    fun k => exists_rat_basis_for_tensor_family (v k)
  choose m e A he_li hv_eq using hrat
  -- Step 2: By [Goe26a, Cor. 1.3], {zPer F k (e k j)} are algebraically independent over QbarPi
  have hBaseInd :
      AlgebraicIndependent QbarPi (fun p : (k : S) × Fin (m k) => E.zPer F p.1.1 (e p.1 p.2)) :=
    hGoe.ext1_periods_algIndep F S hS m e he_li
  -- Step 3: For each k ∈ S, rows A k are Qbar-linearly independent (since v k is!)
  have hA_li : ∀ k : S, LinearIndependent Qbar (A k) := by
    intro k
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hv0 : ∑ i : ι k, g i • v k i = 0 := by
      simp_rw [hv_eq k, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [← Finset.sum_smul]
      have hgj : (∑ i : ι k, g i * A k i j) = 0 := by
        have := congrFun hg j
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      rw [hgj, zero_smul]
    exact Fintype.linearIndependent_iff.mp (hv k) g hv0
  -- Step 4: Extend each A k to a full-rank square row family B k : ι k ⊕ Fin (r k) → (Fin (m k) → Qbar)
  have hext : ∀ k : S, ∃ (r : ℕ) (B : ι k ⊕ Fin r → (Fin (m k) → Qbar)),
      (∀ i, B (Sum.inl i) = A k i) ∧
      Fintype.card (ι k ⊕ Fin r) = m k ∧
      Submodule.span Qbar (Set.range B) = ⊤ :=
    fun k => extend_rows_to_full_span (A k) (hA_li k)
  choose r B hB_inl hB_card hB_span using hext
  -- Step 5: Define the transformed family Y : (k : S) × (ι k ⊕ Fin (r k)) → ℂ
  let x : (k : S) × Fin (m k) → ℂ := fun p => E.zPer F p.1.1 (e p.1 p.2)
  let Y : (k : S) × (ι k ⊕ Fin (r k)) → ℂ :=
    fun p => ∑ j : Fin (m p.1), (B p.1 p.2 j : ℂ) * x ⟨p.1, j⟩
  -- Each x ⟨k, j⟩ is a Qbar-linear combination of Y ⟨k, u⟩ (since span B k = ⊤)
  have hx_in_adjoin_Y : ∀ p : (k : S) × Fin (m k), x p ∈ Algebra.adjoin QbarPi (Set.range Y) := by
    rintro ⟨k, j⟩
    have hsingle : Pi.single j (1 : Qbar) ∈ Submodule.span Qbar (Set.range (B k)) := by
      rw [hB_span k]; exact Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hsingle
    rcases hsingle with ⟨coeff, hcoeff⟩
    have hxeq : x ⟨k, j⟩ = ∑ u : ι k ⊕ Fin (r k), (coeff u : ℂ) * Y ⟨k, u⟩ := by
      calc x ⟨k, j⟩
          = ∑ j' : Fin (m k), (((Pi.single j (1 : Qbar) : Fin (m k) → Qbar) j' : Qbar) : ℂ) * x ⟨k, j'⟩ := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro j' _ hj'; rw [Pi.single_eq_of_ne hj']; simp
            · intro h; exact absurd (Finset.mem_univ j) h
        _ = ∑ j' : Fin (m k), (∑ u : ι k ⊕ Fin (r k), (coeff u : ℂ) * (B k u j' : ℂ)) * x ⟨k, j'⟩ := by
            refine Finset.sum_congr rfl (fun j' _ => ?_)
            congr 1
            have hj' := congrFun hcoeff j'
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj'
            rw [← hj']
            push_cast
            rfl
        _ = ∑ j' : Fin (m k), ∑ u : ι k ⊕ Fin (r k), (coeff u : ℂ) * ((B k u j' : ℂ) * x ⟨k, j'⟩) := by
            refine Finset.sum_congr rfl (fun j' _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun u _ => by ring)
        _ = ∑ u : ι k ⊕ Fin (r k), ∑ j' : Fin (m k), (coeff u : ℂ) * ((B k u j' : ℂ) * x ⟨k, j'⟩) :=
            Finset.sum_comm
        _ = ∑ u : ι k ⊕ Fin (r k), (coeff u : ℂ) * Y ⟨k, u⟩ := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [← Finset.mul_sum]
    rw [hxeq]
    refine Subalgebra.sum_mem _ (fun u _ => ?_)
    exact mul_mem (Subalgebra.algebraMap_mem _ (⟨(coeff u : ℂ), mem_QbarPi_of_mem_Qbar (coeff u).2⟩ : QbarPi))
      (Algebra.subset_adjoin ⟨⟨k, u⟩, rfl⟩)
  have hY_in_adjoin_x : ∀ p : (k : S) × (ι k ⊕ Fin (r k)), Y p ∈ Algebra.adjoin QbarPi (Set.range x) := by
    rintro ⟨k, u⟩
    refine Subalgebra.sum_mem _ (fun j _ => ?_)
    exact mul_mem (Subalgebra.algebraMap_mem _ (⟨(B k u j : ℂ), mem_QbarPi_of_mem_Qbar (B k u j).2⟩ : QbarPi))
      (Algebra.subset_adjoin ⟨⟨k, j⟩, rfl⟩)
  have hadj_eq : Algebra.adjoin QbarPi (Set.range Y) = Algebra.adjoin QbarPi (Set.range x) := by
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]; rintro _ ⟨p, rfl⟩; exact hY_in_adjoin_x p
    · rw [Algebra.adjoin_le_iff]; rintro _ ⟨p, rfl⟩; exact hx_in_adjoin_Y p
  have hcard_eq : Fintype.card ((k : S) × (ι k ⊕ Fin (r k))) = Fintype.card ((k : S) × Fin (m k)) := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    exact Finset.sum_congr rfl (fun k _ => hB_card k)
  -- Step 6: Y is algebraically independent over QbarPi
  have hY_ind : AlgebraicIndependent QbarPi Y :=
    algebraicIndependent_of_adjoin_eq_of_card_eq hBaseInd hcard_eq hadj_eq
  -- Step 7: Restrict Y to the Sum.inl entries, which equal E.zPerQbar F k (v k i)
  let emb : ((k : S) × ι k) → ((k : S) × (ι k ⊕ Fin (r k))) := fun p => ⟨p.1, Sum.inl p.2⟩
  have hemb_inj : Function.Injective emb := by
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ h
    cases h
    rfl
  have hZper_ind : AlgebraicIndependent QbarPi (fun p : (k : S) × ι k => E.zPerQbar F p.1.1 (v p.1 p.2)) := by
    have heq : (fun p : (k : S) × ι k => E.zPerQbar F p.1.1 (v p.1 p.2)) = Y ∘ emb := by
      ext ⟨k, i⟩
      simp only [Function.comp_apply, emb, Y, hB_inl, x, hv_eq k, map_sum, map_smul]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      change (A k i j : ℂ) * E.zPerQbar F k.1 ((1 : Qbar) ⊗ₜ[ℚ] e k j) = (A k i j : ℂ) * E.zPer F k.1 (e k j)
      congr 1
      simp [MotivicExtSystem.zPerQbar]
    rw [heq]
    exact hY_ind.comp emb hemb_inj
  -- Step 8: Apply affine rescaling λ_v ∈ Qbarˣ ⊂ QbarPiˣ and shifts in T^k Qbar ⊂ QbarPi
  choose d hd using hα
  let lamPi : ((k : S) × ι k) → QbarPi :=
    fun p => ⟨(lam p.1 p.2 : ℂ), mem_QbarPi_of_mem_Qbar (lam p.1 p.2).2⟩
  have hlamPi : ∀ p, lamPi p ≠ 0 := by
    intro p h0
    apply hlam p.1 p.2
    apply Subtype.ext
    simpa [lamPi] using congrArg Subtype.val h0
  let shiftPi : ((k : S) × ι k) → QbarPi := fun p =>
    ⟨((lam p.1 p.2 : ℂ) * (d p.1 p.2 : ℂ) + (c p.1 p.2 : ℂ)) * T_const ^ p.1.1,
      QbarPi.mul_mem
        (QbarPi.add_mem
          (QbarPi.mul_mem (mem_QbarPi_of_mem_Qbar (lam p.1 p.2).2)
            (mem_QbarPi_of_mem_Qbar (d p.1 p.2).2))
          (mem_QbarPi_of_mem_Qbar (c p.1 p.2).2))
        (T_const_pow_mem_QbarPi p.1.1)⟩
  have hAff_ind : AlgebraicIndependent QbarPi
      (fun p : (k : S) × ι k =>
        (lam p.1 p.2 : ℂ) * α p.1 p.2 + (c p.1 p.2 : ℂ) * T_const ^ p.1.1) := by
    have h0 := algebraicIndependent_affine_finite hZper_ind lamPi shiftPi hlamPi
    have hfun : (fun p : (k : S) × ι k =>
        algebraMap QbarPi ℂ (lamPi p) * E.zPerQbar F p.1.1 (v p.1 p.2) +
          algebraMap QbarPi ℂ (shiftPi p)) =
      (fun p : (k : S) × ι k =>
        (lam p.1 p.2 : ℂ) * α p.1 p.2 + (c p.1 p.2 : ℂ) * T_const ^ p.1.1) := by
      ext ⟨k, i⟩
      have hαeq : α k i = E.zPerQbar F k.1 (v k i) + (d k i : ℂ) * T_const ^ k.1 :=
        sub_eq_iff_eq_add'.mp (hd k i)
      rw [hαeq]
      change (lam k i : ℂ) * E.zPerQbar F k.1 (v k i) +
          ((lam k i : ℂ) * (d k i : ℂ) + (c k i : ℂ)) * T_const ^ k.1 =
        (lam k i : ℂ) * (E.zPerQbar F k.1 (v k i) + (d k i : ℂ) * T_const ^ k.1) +
          (c k i : ℂ) * T_const ^ k.1
      ring
    rwa [hfun] at h0
  -- Step 9: Tower law adjoining π over Qbar
  exact algebraicIndependent_adjoin_transcendental hGoe.pi_transcendental hAff_ind

end CatalanTranscendence.Proofs
