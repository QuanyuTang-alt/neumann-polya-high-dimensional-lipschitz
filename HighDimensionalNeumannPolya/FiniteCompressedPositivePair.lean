module

public import HighDimensionalNeumannPolya.FiniteCompressedSignedPair

/-!
Actual real pair traces are traces of an adjoint square after cyclic
permutation. The exact four-sign expansion keeps the prescribed signs
separate for subsequent averaging in their different directions.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {K₁ K₂ : Type*}
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
  [FiniteDimensional ℂ K₁]

theorem operatorTrace_nonneg_of_nonneg {A : K₁ →L[ℂ] K₁} (hA : 0 ≤ A) :
    0 ≤ (operatorTrace A).re := by
  rw [operatorTrace_eq_finite_diagonal (stdOrthonormalBasis ℂ K₁), Complex.re_sum]
  exact Finset.sum_nonneg fun i _ =>
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hA).re_inner_nonneg_right _

def positiveCompressedPairTrace (L₁ : K₁ →L[ℂ] K₁) (L₂ : K₂ →L[ℂ] K₂)
    (U : K₂ →L[ℂ] K₁) (a : ℝ) : ℂ :=
  operatorTrace ((compressedPositiveResolvent L₁ a).comp
    (U.comp ((compressedPositiveResolvent L₂ a).comp U.adjoint)))

theorem positiveCompressedPairTrace_eq_adjoint_square
    {L₁ : K₁ →L[ℂ] K₁} {L₂ : K₂ →L[ℂ] K₂}
    (hL₁ : IsSelfAdjoint L₁) (hL₂ : IsSelfAdjoint L₂)
    (U : K₂ →L[ℂ] K₁) {a : ℝ} (ha : 0 ≤ a) :
    positiveCompressedPairTrace L₁ L₂ U a =
      operatorTrace (((signedDampedResolvent L₂ a 1).comp
        (U.adjoint.comp (signedDampedResolvent L₁ a 1).adjoint)).adjoint.comp
          ((signedDampedResolvent L₂ a 1).comp
            (U.adjoint.comp (signedDampedResolvent L₁ a 1).adjoint))) := by
  let X := signedDampedResolvent L₁ a 1
  let Y := signedDampedResolvent L₂ a 1
  let F := X.comp (U.comp (Y.adjoint.comp (Y.comp U.adjoint)))
  have hc := operatorTrace_cyclic (isTraceClass_of_finiteDimensional_domain F) X.adjoint
  simpa only [positiveCompressedPairTrace, compressedPositiveResolvent_eq_adjoint_square
    hL₁ ha, compressedPositiveResolvent_eq_adjoint_square hL₂ ha,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc, F, X, Y] using hc

theorem positiveCompressedPairTrace_nonneg
    {L₁ : K₁ →L[ℂ] K₁} {L₂ : K₂ →L[ℂ] K₂}
    (hL₁ : IsSelfAdjoint L₁) (hL₂ : IsSelfAdjoint L₂)
    (U : K₂ →L[ℂ] K₁) {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ (positiveCompressedPairTrace L₁ L₂ U a).re := by
  rw [positiveCompressedPairTrace_eq_adjoint_square hL₁ hL₂ U ha]
  exact operatorTrace_nonneg_of_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self _))

theorem positiveCompressedPairTrace_im_eq_zero
    {L₁ : K₁ →L[ℂ] K₁} {L₂ : K₂ →L[ℂ] K₂}
    (hL₁ : IsSelfAdjoint L₁) (hL₂ : IsSelfAdjoint L₂)
    (U : K₂ →L[ℂ] K₁) {a : ℝ} (ha : 0 ≤ a) :
    (positiveCompressedPairTrace L₁ L₂ U a).im = 0 := by
  rw [positiveCompressedPairTrace_eq_adjoint_square hL₁ hL₂ U ha,
    operatorTrace_eq_finite_diagonal (stdOrthonormalBasis ℂ K₁), Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  exact inner_self_im (𝕜 := ℂ) _

theorem positiveCompressedPairTrace_four_signs
    {L₁ : K₁ →L[ℂ] K₁} {L₂ : K₂ →L[ℂ] K₂}
    (hL₁ : IsSelfAdjoint L₁) (hL₂ : IsSelfAdjoint L₂)
    (U : K₂ →L[ℂ] K₁) {a : ℝ} (ha : 0 ≤ a) :
    positiveCompressedPairTrace L₁ L₂ U a =
      (2 * Complex.I)⁻¹ ^ 2 *
        (operatorTrace ((signedDampedResolvent L₁ a (-1)).comp
          (U.comp ((signedDampedResolvent L₂ a (-1)).comp U.adjoint))) -
        operatorTrace ((signedDampedResolvent L₁ a (-1)).comp
          (U.comp ((signedDampedResolvent L₂ a 1).comp U.adjoint))) -
        operatorTrace ((signedDampedResolvent L₁ a 1).comp
          (U.comp ((signedDampedResolvent L₂ a (-1)).comp U.adjoint))) +
        operatorTrace ((signedDampedResolvent L₁ a 1).comp
          (U.comp ((signedDampedResolvent L₂ a 1).comp U.adjoint)))) := by
  let B := fun σ τ : ℝ => (signedDampedResolvent L₁ a σ).comp
    (U.comp ((signedDampedResolvent L₂ a τ).comp U.adjoint))
  have hop : (compressedPositiveResolvent L₁ a).comp
      (U.comp ((compressedPositiveResolvent L₂ a).comp U.adjoint)) =
      ((2 * Complex.I)⁻¹ ^ 2) • (B (-1) (-1) - B (-1) 1 - B 1 (-1) + B 1 1) := by
    rw [compressedPositiveResolvent_two_sign_formula hL₁ ha,
      compressedPositiveResolvent_two_sign_formula hL₂ ha]
    ext v
    simp only [B, ContinuousLinearMap.comp_apply, smul_apply, sub_apply, add_apply,
      map_smul, map_sub, pow_two]
    module
  unfold positiveCompressedPairTrace
  rw [hop]
  change finiteOperatorTrace (((2 * Complex.I)⁻¹ ^ 2) •
    (B (-1) (-1) - B (-1) 1 - B 1 (-1) + B 1 1)) = _
  rw [map_smul, map_add, map_sub, map_sub]
  rfl

end HighDimensionalNeumannPolya
