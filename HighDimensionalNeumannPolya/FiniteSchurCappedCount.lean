module

public import HighDimensionalNeumannPolya.FiniteProjectedSchurBounds
public import HighDimensionalNeumannPolya.FiniteSpectralNuclearBound

/-!
The manuscript's complete finite-dimensional Schur estimate, for both
strict and inclusive perturbed counts, and for a self-adjoint J whose
square is an orthogonal projection. The tail is charged once.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

theorem finiteMatrixCountWithInclusion_projected_schur_traceNorm
    (inclusive : Bool) (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J) (hAu : IsUnit A)
    (S : Submodule ℂ K) (hJ2 : J * J = S.starProjection) (T : ℝ) :
    |(finiteMatrixNegativeCountWithInclusion inclusive
        (A - C.comp (J.comp C.adjoint)) : ℝ) - finiteMatrixNegativeCount A| ≤
      (finiteAbsoluteSpectralCount (compressedResolvent A C)
        (compressedResolvent_selfAdjoint hA C) T : ℝ) +
      traceNorm (finiteSpectralTruncation (compressedResolvent A C)
        (compressedResolvent_selfAdjoint hA C) T * J *
        finiteSpectralTruncation (compressedResolvent A C)
          (compressedResolvent_selfAdjoint hA C) T) := by
  apply (finiteMatrixCountWithInclusion_projected_schur_truncation
    inclusive A C J hA hJ hAu S hJ2 T).trans
  apply add_le_add le_rfl
  exact (finiteInvolution_inertia_difference_le_traceNorm_square inclusive
    (projectedInvolution J S)
    (S.subtypeL.adjoint.comp ((finiteSpectralTruncation (compressedResolvent A C)
      (compressedResolvent_selfAdjoint hA C) T).comp S.subtypeL))
    (projectedInvolution_isSelfAdjoint J hJ S)
    (adjointCompression_isSelfAdjoint _
      (finiteSpectralTruncation_isSelfAdjoint (compressedResolvent A C)
        (compressedResolvent_selfAdjoint hA C) T) S.subtypeL)
    (projectedInvolution_square J hJ S hJ2)).trans
      (projectedInvolution_compression_square_traceNorm_le
        (finiteSpectralTruncation (compressedResolvent A C)
          (compressedResolvent_selfAdjoint hA C) T) J hJ S hJ2)

theorem finiteMatrixCountWithInclusion_projected_schur_capped
    (inclusive : Bool) (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J) (hAu : IsUnit A)
    (S : Submodule ℂ K) (hJ2 : J * J = S.starProjection) {T : ℝ} (hT : 1 ≤ T) :
    |(finiteMatrixNegativeCountWithInclusion inclusive
        (A - C.comp (J.comp C.adjoint)) : ℝ) - finiteMatrixNegativeCount A| ≤
      (finiteAbsoluteSpectralCount (compressedResolvent A C)
        (compressedResolvent_selfAdjoint hA C) T : ℝ) +
      T ^ 2 * finiteCappedSingularTrace
        (finiteSpectralTruncation (compressedResolvent A C)
          (compressedResolvent_selfAdjoint hA C) T * J *
          finiteSpectralTruncation (compressedResolvent A C)
            (compressedResolvent_selfAdjoint hA C) T) :=
  (finiteMatrixCountWithInclusion_projected_schur_traceNorm
    inclusive A C J hA hJ hAu S hJ2 T).trans
      (add_le_add le_rfl (finiteSpectralTruncation_traceNorm_le_capped
        (compressedResolvent A C) (compressedResolvent_selfAdjoint hA C) J
        (selfAdjoint_square_projection_norm_le J hJ S hJ2) hT))

end HighDimensionalNeumannPolya
