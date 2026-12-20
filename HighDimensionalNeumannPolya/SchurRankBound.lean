module

public import HighDimensionalNeumannPolya.ProductTruncation
public import HighDimensionalNeumannPolya.FiniteSchurCappedCount

/-! A Schur estimate involving the untruncated link. The spectral
cut at the two ends acts by contractions after the link is formed. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya

variable {H K : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

theorem capNorm_project_link (L : K →L[ℂ] K) (hL : IsSelfAdjoint L)
    (J : K →L[ℂ] K) (T : ℝ) :
    capNorm (finiteSpectralTruncation L hL T * J * finiteSpectralTruncation L hL T) ≤
      capNorm (L * J * L) := by
  let Q := 1 - finiteSpectralTailProjection L hL T
  have hq : ‖Q‖ ≤ 1 := truncated_low_projection_norm _ _ _
  have he : finiteSpectralTruncation L hL T * J * finiteSpectralTruncation L hL T =
      Q.comp ((L * J * L).comp Q) := by
    conv_lhs => lhs; lhs; rw [← truncated_left_projection]
    simp only [finiteSpectralTruncation, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc, Q]
  rw [he]
  simpa only [one_mul] using (capNorm_comp_left ((L * J * L).comp Q) Q le_rfl hq).trans
    (mul_le_mul_of_nonneg_left (capNorm_comp_right (L * J * L) Q le_rfl hq) zero_le_one)

theorem capNorm_schur_count (inclusive : Bool) {A : H →L[ℂ] H} (C : K →L[ℂ] H)
    {J : K →L[ℂ] K} (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J) (hAu : IsUnit A)
    (S : Submodule ℂ K) (hJ2 : J * J = S.starProjection) {T : ℝ} (hT : 1 ≤ T) :
    let L := compressedResolvent A C
    |(finiteMatrixNegativeCountWithInclusion inclusive
        (A - C.comp (J.comp C.adjoint)) : ℝ) - finiteMatrixNegativeCount A| ≤
      (finiteAbsoluteSpectralCount L (compressedResolvent_selfAdjoint hA C) T : ℝ) +
      T^2 * capNorm (L * J * L) := by
  apply (finiteMatrixCountWithInclusion_projected_schur_traceNorm
    inclusive A C J hA hJ hAu S hJ2 T).trans
  apply add_le_add le_rfl
  refine (traceNorm_le_capNorm _ (one_le_pow₀ hT) ?_).trans
    (mul_le_mul_of_nonneg_left (capNorm_project_link _ _ J T) (sq_nonneg _))
  exact finiteSpectralTruncation_interaction_norm_le _ _ J
    (selfAdjoint_square_projection_norm_le J hJ S hJ2) (zero_le_one.trans hT)

end HighDimensionalNeumannPolya
