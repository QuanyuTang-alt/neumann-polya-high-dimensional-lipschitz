module

public import HighDimensionalNeumannPolya.FiniteCountRankPerturbation
public import HighDimensionalNeumannPolya.FiniteSpectralTruncation

/-!
Replacing the actual compression `R* L R` by `R* L⁰ R` costs at
most the strict absolute tail count of `L`. This is precisely the
rank term needed after the Schur reduction, with no factor two.
-/

@[expose] public noncomputable section

namespace HighDimensionalNeumannPolya

variable {K V : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem adjointCompression_isSelfAdjoint
    (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (R : V →L[ℂ] K) :
    IsSelfAdjoint (R.adjoint.comp (L.comp R)) := by
  change (R.adjoint.comp (L.comp R)).adjoint = R.adjoint.comp (L.comp R)
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    hL.adjoint_eq, ContinuousLinearMap.comp_assoc]

variable [FiniteDimensional ℂ K] [FiniteDimensional ℂ V]

theorem adjointCompression_rank_le
    (L : K →L[ℂ] K) (R : V →L[ℂ] K) :
    Module.finrank ℂ (R.adjoint.comp (L.comp R)).range ≤
      Module.finrank ℂ L.range := by
  change Module.finrank ℂ
    (LinearMap.range (R.adjoint.toLinearMap.comp (L.toLinearMap.comp R.toLinearMap))) ≤ _
  rw [LinearMap.range_comp]
  apply (Submodule.finrank_map_le _ _).trans
  apply Submodule.finrank_mono
  rintro _ ⟨v, rfl⟩
  exact ⟨R v, rfl⟩

theorem finiteSpectralTruncation_compression_error_rank_le
    (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (R : V →L[ℂ] K) (T : ℝ) :
    Module.finrank ℂ
      (R.adjoint.comp (L.comp R) -
        R.adjoint.comp ((finiteSpectralTruncation L hL T).comp R)).range ≤
      finiteAbsoluteSpectralCount L hL T := by
  have he : R.adjoint.comp (L.comp R) -
        R.adjoint.comp ((finiteSpectralTruncation L hL T).comp R) =
      R.adjoint.comp ((L - finiteSpectralTruncation L hL T).comp R) := by
    ext v
    simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub]
  rw [he]
  exact (adjointCompression_rank_le _ R).trans (finiteSpectralTruncation_error_rank_le L hL T)

theorem finiteMatrixNegativeCount_compression_truncation
    (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (R : V →L[ℂ] K)
    (J : V →L[ℂ] V) (hJ : IsSelfAdjoint J) (T : ℝ) :
    |(finiteMatrixNegativeCount (J - R.adjoint.comp (L.comp R)) : ℝ) -
      finiteMatrixNegativeCount
        (J - R.adjoint.comp ((finiteSpectralTruncation L hL T).comp R))| ≤
      (finiteAbsoluteSpectralCount L hL T : ℝ) := by
  have hb := finiteMatrixNegativeCount_abs_difference_le_rank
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

end HighDimensionalNeumannPolya
