module

public import HighDimensionalNeumannPolya.FiniteInclusiveSpectralCount
public import HighDimensionalNeumannPolya.FiniteCappedSingularTrace

/-!
The single spectral-tail cost also holds for inclusive projected Schur
counts. The square appearing in spectral flow is an actual compression
of `L J L`, preceded by an involution of norm at most one.
Its nuclear norm is therefore bounded by the full interaction norm.
The count-to-nuclear-norm spectral-flow step remains separate.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {H K V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] [FiniteDimensional ℂ V]

theorem finiteMatrixCountWithInclusion_compression_truncation
    (inclusive : Bool) (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (R : V →L[ℂ] K)
    (J : V →L[ℂ] V) (hJ : IsSelfAdjoint J) (T : ℝ) :
    |(finiteMatrixNegativeCountWithInclusion inclusive
        (J - R.adjoint.comp (L.comp R)) : ℝ) -
      finiteMatrixNegativeCountWithInclusion inclusive
        (J - R.adjoint.comp ((finiteSpectralTruncation L hL T).comp R))| ≤
      (finiteAbsoluteSpectralCount L hL T : ℝ) := by
  have hb := finiteMatrixCountWithInclusion_abs_difference_le_rank inclusive
    (J - R.adjoint.comp (L.comp R))
    (J - R.adjoint.comp ((finiteSpectralTruncation L hL T).comp R))
    (hJ.sub (adjointCompression_isSelfAdjoint L hL R))
    (hJ.sub (adjointCompression_isSelfAdjoint _
      (finiteSpectralTruncation_isSelfAdjoint L hL T) R))
  have he : (J - R.adjoint.comp ((finiteSpectralTruncation L hL T).comp R)) -
      (J - R.adjoint.comp (L.comp R)) =
      R.adjoint.comp (L.comp R) -
        R.adjoint.comp ((finiteSpectralTruncation L hL T).comp R) := by abel
  rw [he, abs_sub_comm] at hb
  have hr : (Module.finrank ℂ
      (R.adjoint.comp (L.comp R) -
        R.adjoint.comp ((finiteSpectralTruncation L hL T).comp R)).range : ℝ) ≤
      (finiteAbsoluteSpectralCount L hL T : ℝ) := by
    exact_mod_cast finiteSpectralTruncation_compression_error_rank_le L hL R T
  exact hb.trans hr

theorem finiteMatrixCountWithInclusion_projected_schur_truncation
    (inclusive : Bool) (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J) (hAu : IsUnit A)
    (S : Submodule ℂ K) (hJ2 : J * J = S.starProjection) (T : ℝ) :
    |(finiteMatrixNegativeCountWithInclusion inclusive
        (A - C.comp (J.comp C.adjoint)) : ℝ) - finiteMatrixNegativeCount A| ≤
      (finiteAbsoluteSpectralCount (compressedResolvent A C)
        (compressedResolvent_selfAdjoint hA C) T : ℝ) +
      |(finiteMatrixNegativeCountWithInclusion inclusive (projectedInvolution J S -
          S.subtypeL.adjoint.comp
            ((finiteSpectralTruncation (compressedResolvent A C)
              (compressedResolvent_selfAdjoint hA C) T).comp S.subtypeL)) : ℝ) -
        finiteMatrixNegativeCount (projectedInvolution J S)| := by
  rw [finiteMatrixNegativeCountWithInclusion_projected_schur_difference
    inclusive A C J hA hJ hAu S hJ2]
  exact (abs_sub_le
    (finiteMatrixNegativeCountWithInclusion inclusive (projectedInvolution J S -
      S.subtypeL.adjoint.comp ((compressedResolvent A C).comp S.subtypeL)) : ℝ)
    (finiteMatrixNegativeCountWithInclusion inclusive (projectedInvolution J S -
      S.subtypeL.adjoint.comp
        ((finiteSpectralTruncation (compressedResolvent A C)
          (compressedResolvent_selfAdjoint hA C) T).comp S.subtypeL)) : ℝ)
    (finiteMatrixNegativeCount (projectedInvolution J S))).trans
      (add_le_add (finiteMatrixCountWithInclusion_compression_truncation inclusive
        (compressedResolvent A C) (compressedResolvent_selfAdjoint hA C) S.subtypeL
        (projectedInvolution J S) (projectedInvolution_isSelfAdjoint J hJ S) T) le_rfl)

theorem selfAdjoint_square_projection_norm_le
    (J : K →L[ℂ] K) (hJ : IsSelfAdjoint J) (S : Submodule ℂ K)
    (hJ2 : J * J = S.starProjection) : ‖J‖ ≤ 1 := by
  have he := hJ.norm_mul_self
  rw [hJ2] at he
  have hb := S.starProjection_norm_le
  nlinarith [norm_nonneg J]

omit [FiniteDimensional ℂ K] in
theorem selfAdjoint_involution_norm_le
    (J : K →L[ℂ] K) (hJ : IsSelfAdjoint J) (hJ2 : J * J = 1) : ‖J‖ ≤ 1 := by
  have he := hJ.norm_mul_self
  rw [hJ2] at he
  have hb : ‖(1 : K →L[ℂ] K)‖ ≤ 1 := by
    apply (1 : K →L[ℂ] K).opNorm_le_bound zero_le_one
    intro v
    simp only [one_apply_eq_self, one_mul, le_refl]
  nlinarith [norm_nonneg J]

omit [FiniteDimensional ℂ V] in
theorem finiteAdjointCompression_traceNorm_le
    (A : K →L[ℂ] K) (R : V →L[ℂ] K) (hR : ‖R‖ ≤ 1) :
    traceNorm (R.adjoint.comp (A.comp R)) ≤ traceNorm A := by
  have hRa : ‖R.adjoint‖ ≤ 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using hR
  have hn : 0 ≤ traceNorm A := ENNReal.toReal_nonneg
  calc
    _ ≤ ‖R.adjoint‖ * traceNorm (A.comp R) :=
      traceNorm_comp_left_le ((isTraceClass_of_finiteDimensional_domain A).comp_right R) R.adjoint
    _ ≤ ‖R.adjoint‖ * (‖R‖ * traceNorm A) :=
      mul_le_mul_of_nonneg_left
        (traceNorm_comp_right_le (isTraceClass_of_finiteDimensional_domain A) R) (norm_nonneg _)
    _ ≤ 1 * (1 * traceNorm A) := by gcongr
    _ = traceNorm A := by ring

theorem projectedInvolution_compression_square
    (L J : K →L[ℂ] K) (hJ : IsSelfAdjoint J)
    (S : Submodule ℂ K) (hJ2 : J * J = S.starProjection) :
    (projectedInvolution J S * S.subtypeL.adjoint.comp (L.comp S.subtypeL)) ^ 2 =
      (projectedInvolution J S).comp
        (S.subtypeL.adjoint.comp ((L.comp (J.comp L)).comp S.subtypeL)) := by
  have he := projectedInvolution_lift J hJ S hJ2
  calc
    _ = (projectedInvolution J S).comp
        (S.subtypeL.adjoint.comp
          ((L.comp ((S.subtypeL.comp
            ((projectedInvolution J S).comp S.subtypeL.adjoint)).comp L)).comp
              S.subtypeL)) := by
      simp only [pow_two, ContinuousLinearMap.comp_assoc]
      rfl
    _ = _ := by rw [he]

theorem projectedInvolution_compression_square_traceNorm_le
    (L J : K →L[ℂ] K) (hJ : IsSelfAdjoint J)
    (S : Submodule ℂ K) (hJ2 : J * J = S.starProjection) :
    traceNorm
      ((projectedInvolution J S * S.subtypeL.adjoint.comp (L.comp S.subtypeL)) ^ 2) ≤
      traceNorm (L * J * L) := by
  rw [projectedInvolution_compression_square L J hJ S hJ2]
  have hR : ‖S.subtypeL‖ ≤ 1 := by
    apply S.subtypeL.opNorm_le_bound zero_le_one
    intro v
    simp only [one_mul]
    rfl
  have hN := selfAdjoint_involution_norm_le (projectedInvolution J S)
    (projectedInvolution_isSelfAdjoint J hJ S) (projectedInvolution_square J hJ S hJ2)
  have hb := finiteAdjointCompression_traceNorm_le (L.comp (J.comp L)) S.subtypeL hR
  have hn : 0 ≤ traceNorm (L.comp (J.comp L)) := ENNReal.toReal_nonneg
  have hc : 0 ≤ traceNorm
      (S.subtypeL.adjoint.comp ((L.comp (J.comp L)).comp S.subtypeL)) :=
    ENNReal.toReal_nonneg
  calc
    _ ≤ ‖projectedInvolution J S‖ *
        traceNorm (S.subtypeL.adjoint.comp ((L.comp (J.comp L)).comp S.subtypeL)) :=
      traceNorm_comp_left_le (isTraceClass_of_finiteDimensional_domain _) _
    _ ≤ 1 * traceNorm (L.comp (J.comp L)) := by gcongr
    _ = _ := by rw [one_mul]; rfl

theorem finiteSpectralTruncation_projected_square_traceNorm_le_capped
    (L J : K →L[ℂ] K) (hL : IsSelfAdjoint L) (hJ : IsSelfAdjoint J)
    (S : Submodule ℂ K) (hJ2 : J * J = S.starProjection) {T : ℝ} (hT : 1 ≤ T) :
    traceNorm ((projectedInvolution J S * S.subtypeL.adjoint.comp
      ((finiteSpectralTruncation L hL T).comp S.subtypeL)) ^ 2) ≤
      T ^ 2 * finiteCappedSingularTrace
        (finiteSpectralTruncation L hL T * J * finiteSpectralTruncation L hL T) := by
  exact (projectedInvolution_compression_square_traceNorm_le
    (finiteSpectralTruncation L hL T) J hJ S hJ2).trans
      (finiteSpectralTruncation_traceNorm_le_capped L hL J
        (selfAdjoint_square_projection_norm_le J hJ S hJ2) hT)

end HighDimensionalNeumannPolya
