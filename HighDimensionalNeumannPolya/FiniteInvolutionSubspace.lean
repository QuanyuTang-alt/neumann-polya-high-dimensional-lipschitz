module

public import HighDimensionalNeumannPolya.FiniteSchurTruncation

/-!
An actual self-adjoint operator whose square is an orthogonal projection
vanishes on the complementary columns. Its compression to the projected
subspace is an involution and gives exactly the same interaction.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [FiniteDimensional ℂ K]

theorem selfAdjoint_square_projection_zero
    (J : K →L[ℂ] K) (hJ : IsSelfAdjoint J) (S : Submodule ℂ K)
    (hJ2 : J * J = S.starProjection) {v : K}
    (hv : S.starProjection v = 0) : J v = 0 := by
  have hn := J.apply_norm_sq_eq_inner_adjoint_right v
  rw [hJ.adjoint_eq] at hn
  change ‖J v‖ ^ 2 = (⟪v, (J * J) v⟫_ℂ).re at hn
  rw [hJ2, hv, inner_zero_right, Complex.zero_re] at hn
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (J v)])

theorem selfAdjoint_square_projection_right
    (J : K →L[ℂ] K) (hJ : IsSelfAdjoint J) (S : Submodule ℂ K)
    (hJ2 : J * J = S.starProjection) :
    J * S.starProjection = J := by
  ext v
  have hz : S.starProjection (v - S.starProjection v) = 0 := by
    rw [map_sub, S.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem v), sub_self]
  have he := selfAdjoint_square_projection_zero J hJ S hJ2 hz
  change J (S.starProjection v) = J v
  exact (sub_eq_zero.mp (by simpa only [map_sub] using he)).symm

theorem selfAdjoint_square_projection_left
    (J : K →L[ℂ] K) (hJ : IsSelfAdjoint J) (S : Submodule ℂ K)
    (hJ2 : J * J = S.starProjection) :
    S.starProjection * J = J := by
  rw [← hJ2]
  change (J * J) * J = J
  rw [mul_assoc, hJ2]
  exact selfAdjoint_square_projection_right J hJ S hJ2

def projectedInvolution (J : K →L[ℂ] K) (S : Submodule ℂ K) :
    S →L[ℂ] S := S.subtypeL.adjoint.comp (J.comp S.subtypeL)

theorem projectedInvolution_isSelfAdjoint
    (J : K →L[ℂ] K) (hJ : IsSelfAdjoint J) (S : Submodule ℂ K) :
    IsSelfAdjoint (projectedInvolution J S) :=
  adjointCompression_isSelfAdjoint J hJ S.subtypeL

theorem projectedInvolution_lift
    (J : K →L[ℂ] K) (hJ : IsSelfAdjoint J) (S : Submodule ℂ K)
    (hJ2 : J * J = S.starProjection) :
    S.subtypeL.comp ((projectedInvolution J S).comp S.subtypeL.adjoint) = J := by
  have hP : S.subtypeL.comp S.subtypeL.adjoint = S.starProjection := by
    rw [S.adjoint_subtypeL]
    rfl
  calc
    _ = (S.subtypeL.comp S.subtypeL.adjoint).comp
        (J.comp (S.subtypeL.comp S.subtypeL.adjoint)) := by
      simp only [projectedInvolution, ContinuousLinearMap.comp_assoc]
    _ = J := by
      rw [hP]
      change S.starProjection * (J * S.starProjection) = J
      rw [selfAdjoint_square_projection_right J hJ S hJ2,
        selfAdjoint_square_projection_left J hJ S hJ2]

theorem projectedInvolution_square
    (J : K →L[ℂ] K) (hJ : IsSelfAdjoint J) (S : Submodule ℂ K)
    (hJ2 : J * J = S.starProjection) :
    projectedInvolution J S * projectedInvolution J S = 1 := by
  have hP : S.subtypeL.comp S.subtypeL.adjoint = S.starProjection := by
    rw [S.adjoint_subtypeL]
    rfl
  have hR : S.subtypeL.adjoint.comp S.subtypeL = 1 := by
    rw [S.adjoint_subtypeL]
    ext v
    change (S.orthogonalProjectionOnto (v : K) : K) = (v : K)
    rw [S.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hJp : J.comp S.starProjection = J :=
    selfAdjoint_square_projection_right J hJ S hJ2
  have hJJ : J.comp J = S.starProjection := hJ2
  calc
    _ = S.subtypeL.adjoint.comp
        ((J.comp (S.subtypeL.comp S.subtypeL.adjoint)).comp (J.comp S.subtypeL)) := by
      simp only [projectedInvolution, ContinuousLinearMap.comp_assoc]
      rfl
    _ = S.subtypeL.adjoint.comp (S.starProjection.comp S.subtypeL) := by
      rw [hP, hJp, ← ContinuousLinearMap.comp_assoc J J, hJJ]
    _ = (S.subtypeL.adjoint.comp S.subtypeL).comp
        (S.subtypeL.adjoint.comp S.subtypeL) := by
      rw [← hP]
      simp only [ContinuousLinearMap.comp_assoc]
    _ = 1 := by rw [hR]; ext v; rfl

theorem projectedInvolution_interaction
    (C : K →L[ℂ] H) (J : K →L[ℂ] K) (hJ : IsSelfAdjoint J)
    (S : Submodule ℂ K) (hJ2 : J * J = S.starProjection) :
    (C.comp S.subtypeL).comp
      ((projectedInvolution J S).comp (C.comp S.subtypeL).adjoint) =
      C.comp (J.comp C.adjoint) := by
  rw [ContinuousLinearMap.adjoint_comp]
  have he := projectedInvolution_lift J hJ S hJ2
  calc
    _ = C.comp ((S.subtypeL.comp
        ((projectedInvolution J S).comp S.subtypeL.adjoint)).comp C.adjoint) := by
      simp only [ContinuousLinearMap.comp_assoc]
    _ = _ := by rw [he]

variable [FiniteDimensional ℂ H]

theorem finiteMatrixNegativeCount_projected_schur_difference
    (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J) (hAu : IsUnit A)
    (S : Submodule ℂ K) (hJ2 : J * J = S.starProjection) :
    (finiteMatrixNegativeCount (A - C.comp (J.comp C.adjoint)) : ℝ) -
        finiteMatrixNegativeCount A =
      (finiteMatrixNegativeCount (projectedInvolution J S -
        S.subtypeL.adjoint.comp ((compressedResolvent A C).comp S.subtypeL)) : ℝ) -
        finiteMatrixNegativeCount (projectedInvolution J S) := by
  have he := finiteMatrixNegativeCount_involution_schur_difference A (C.comp S.subtypeL)
    (projectedInvolution J S) hA (projectedInvolution_isSelfAdjoint J hJ S) hAu
    (projectedInvolution_square J hJ S hJ2)
  have hL : compressedResolvent A (C.comp S.subtypeL) =
      S.subtypeL.adjoint.comp ((compressedResolvent A C).comp S.subtypeL) := by
    simp only [compressedResolvent, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_assoc]
  rw [projectedInvolution_interaction C J hJ S hJ2, hL] at he
  exact he

theorem finiteMatrixNegativeCount_projected_schur_truncation
    (A : H →L[ℂ] H) (C : K →L[ℂ] H) (J : K →L[ℂ] K)
    (hA : IsSelfAdjoint A) (hJ : IsSelfAdjoint J) (hAu : IsUnit A)
    (S : Submodule ℂ K) (hJ2 : J * J = S.starProjection) (T : ℝ) :
    |(finiteMatrixNegativeCount (A - C.comp (J.comp C.adjoint)) : ℝ) -
        finiteMatrixNegativeCount A| ≤
      (finiteAbsoluteSpectralCount (compressedResolvent A C)
        (compressedResolvent_selfAdjoint hA C) T : ℝ) +
      |(finiteMatrixNegativeCount (projectedInvolution J S -
          S.subtypeL.adjoint.comp
            ((finiteSpectralTruncation (compressedResolvent A C)
              (compressedResolvent_selfAdjoint hA C) T).comp S.subtypeL)) : ℝ) -
        finiteMatrixNegativeCount (projectedInvolution J S)| := by
  rw [finiteMatrixNegativeCount_projected_schur_difference A C J hA hJ hAu S hJ2]
  exact (abs_sub_le
    (finiteMatrixNegativeCount (projectedInvolution J S -
      S.subtypeL.adjoint.comp ((compressedResolvent A C).comp S.subtypeL)) : ℝ)
    (finiteMatrixNegativeCount (projectedInvolution J S -
      S.subtypeL.adjoint.comp
        ((finiteSpectralTruncation (compressedResolvent A C)
          (compressedResolvent_selfAdjoint hA C) T).comp S.subtypeL)) : ℝ)
    (finiteMatrixNegativeCount (projectedInvolution J S))).trans
      (add_le_add (finiteMatrixNegativeCount_compression_truncation
        (compressedResolvent A C) (compressedResolvent_selfAdjoint hA C) S.subtypeL
        (projectedInvolution J S) (projectedInvolution_isSelfAdjoint J hJ S) T) le_rfl)

end HighDimensionalNeumannPolya
