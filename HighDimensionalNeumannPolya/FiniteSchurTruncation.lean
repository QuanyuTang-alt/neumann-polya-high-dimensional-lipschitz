module

public import HighDimensionalNeumannPolya.FiniteSchurInertia

/-!
For an actual self-adjoint involution the Schur difference is the
manuscript's difference for `A - C J C*`. Spectral truncation costs
one absolute tail count. The remaining truncated count is explicit;
its spectral-flow trace-norm bound is a separate obligation.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

theorem finiteMatrixNegativeCount_involution_schur_difference
    (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J) (hAu : IsUnit A)
    (hJ2 : J * J = 1) :
    (finiteMatrixNegativeCount (A - C.comp (J.comp C.adjoint)) : ℝ) -
        finiteMatrixNegativeCount A =
      (finiteMatrixNegativeCount (J - compressedResolvent A C) : ℝ) -
        finiteMatrixNegativeCount J := by
  have hJu : IsUnit J := ⟨⟨J, J, hJ2, hJ2⟩, rfl⟩
  have hi : Ring.inverse J = J := by
    calc
      _ = Ring.inverse J * (J * J) := by rw [hJ2, mul_one]
      _ = (Ring.inverse J * J) * J := (mul_assoc _ _ _).symm
      _ = J := by rw [Ring.inverse_mul_cancel J hJu, one_mul]
  have he := finiteMatrixNegativeCount_schur_difference A C J hA hJ hAu hJu
  simpa only [compressedResolvent, ContinuousLinearMap.adjoint_adjoint, hi] using he

theorem finiteMatrixNegativeCount_spectralTruncation_difference
    (L : K →L[ℂ] K) (hL : IsSelfAdjoint L)
    (J : K →L[ℂ] K) (hJ : IsSelfAdjoint J) (T : ℝ) :
    |(finiteMatrixNegativeCount (J - L) : ℝ) -
        finiteMatrixNegativeCount (J - finiteSpectralTruncation L hL T)| ≤
      (finiteAbsoluteSpectralCount L hL T : ℝ) := by
  have hb := finiteMatrixNegativeCount_abs_difference_le_rank (J - L)
    (J - finiteSpectralTruncation L hL T) (hJ.sub hL)
    (hJ.sub (finiteSpectralTruncation_isSelfAdjoint L hL T))
  have he : (J - finiteSpectralTruncation L hL T) - (J - L) =
      L - finiteSpectralTruncation L hL T := by abel
  rw [he, abs_sub_comm] at hb
  have hr : (Module.finrank ℂ (L - finiteSpectralTruncation L hL T).range : ℝ) ≤
      (finiteAbsoluteSpectralCount L hL T : ℝ) := by
    exact_mod_cast finiteSpectralTruncation_error_rank_le L hL T
  exact hb.trans hr

theorem finiteMatrixNegativeCount_involution_schur_truncation
    (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J) (hAu : IsUnit A)
    (hJ2 : J * J = 1) (T : ℝ) :
    |(finiteMatrixNegativeCount (A - C.comp (J.comp C.adjoint)) : ℝ) -
        finiteMatrixNegativeCount A| ≤
      (finiteAbsoluteSpectralCount (compressedResolvent A C)
        (compressedResolvent_selfAdjoint hA C) T : ℝ) +
      |(finiteMatrixNegativeCount
          (J - finiteSpectralTruncation (compressedResolvent A C)
            (compressedResolvent_selfAdjoint hA C) T) : ℝ) -
        finiteMatrixNegativeCount J| := by
  rw [finiteMatrixNegativeCount_involution_schur_difference A C J hA hJ hAu hJ2]
  exact (abs_sub_le
    (finiteMatrixNegativeCount (J - compressedResolvent A C) : ℝ)
    (finiteMatrixNegativeCount (J - finiteSpectralTruncation (compressedResolvent A C)
      (compressedResolvent_selfAdjoint hA C) T)) (finiteMatrixNegativeCount J)).trans
    (add_le_add (finiteMatrixNegativeCount_spectralTruncation_difference
      (compressedResolvent A C) (compressedResolvent_selfAdjoint hA C) J hJ T) le_rfl)

end HighDimensionalNeumannPolya
