module

public import HighDimensionalNeumannPolya.LocalSpectralAverages
public import HighDimensionalNeumannPolya.FiniteSpectralTruncation
public import HighDimensionalNeumannPolya.RectangularRank

/-! A bounded factor converts a signed damped resolvent to the actual
hard spectral truncation. This comparison also works on rectangular
links, without assuming commutation of two positive matrices. -/

@[expose] public noncomputable section
open Module
namespace HighDimensionalNeumannPolya

variable {K J : Type}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]

theorem stripTrace_hs {L : K →L[ℂ] K} (hL : IsSelfAdjoint L) {a : ℝ} (ha : 0 ≤ a) :
    stripTrace L a = hilbertSchmidtNorm (signedDampedResolvent L a 1) ^ 2 := by
  unfold stripTrace
  rw [compressedPositiveResolvent_eq_adjoint_square hL ha, ContinuousLinearMap.mul_def,
    operatorTrace_adjoint_comp_self (isHilbertSchmidt_of_finiteDimensional_domain _),
    Complex.ofReal_re, hilbertSchmidtNorm_sq]

theorem stripPair_hs {L : K →L[ℂ] K} {M : J →L[ℂ] J} (hL : IsSelfAdjoint L)
    (hM : IsSelfAdjoint M) (U : J →L[ℂ] K) {a : ℝ} (ha : 0 ≤ a) :
    stripPair L M U a = hilbertSchmidtNorm ((signedDampedResolvent L a 1).comp
        (U.comp (signedDampedResolvent M a 1).adjoint)) ^ 2 := by
  unfold stripPair
  rw [positiveCompressedPairTrace_eq_adjoint_square hL hM U ha,
    operatorTrace_adjoint_comp_self (isHilbertSchmidt_of_finiteDimensional_domain _),
    Complex.ofReal_re, ← hilbertSchmidtNorm_sq, ← hilbertSchmidtNorm_adjoint
      ((signedDampedResolvent M a 1).comp
        (U.adjoint.comp (signedDampedResolvent L a 1).adjoint))]
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

theorem truncated_low_projection_norm (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (T : ℝ) :
    ‖1 - finiteSpectralTailProjection L hL T‖ ≤ 1 := by
  unfold finiteSpectralTailProjection
  rw [← Submodule.starProjection_orthogonal']
  exact Submodule.starProjection_norm_le _

theorem truncated_left_damping {L : K →L[ℂ] K} (hL : IsSelfAdjoint L) {T : ℝ}
    (hT : 0 < T) :
    ∃ F : K →L[ℂ] K, ‖F‖ ≤ 2 * T ∧
      finiteSpectralTruncation L hL T = F.comp (signedDampedResolvent L T⁻¹ 1) := by
  let P := 1 - finiteSpectralTailProjection L hL T
  let D := signedDampedDenominator L T⁻¹ 1
  have hd : IsUnit D :=
    (signedDampedDenominator_selfAdjoint_isUnit_inverse_norm_le hL (by positivity)).1
  have hc : D * L = L * D := by
    simp only [D, signedDampedDenominator, add_mul, mul_add, one_mul, mul_one,
      smul_mul_assoc, mul_smul_comm]
  have hpl : P * L = finiteSpectralTruncation L hL T := by
    rw [show P = _ from rfl, sub_mul, one_mul, finiteSpectralTruncation, mul_sub, mul_one,
      finiteSpectralTruncation_commutes]
  refine ⟨(T:ℂ) • (P * D), ?_, ?_⟩
  · have hbd : ‖P*D‖ ≤ 2 := by
      dsimp only [D, signedDampedDenominator]
      rw [mul_add, mul_one,
        mul_smul_comm, hpl, one_mul]
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hT)]
      have hb := mul_le_mul_of_nonneg_left (finiteSpectralTruncation_norm_le L hL hT.le)
        (inv_pos.mpr hT).le
      rw [inv_mul_cancel₀ hT.ne'] at hb
      have hp : ‖P‖ ≤ 1 := truncated_low_projection_norm _ _ _
      linarith only [hb,hp]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT, mul_comm]
    exact mul_le_mul_of_nonneg_right hbd hT.le
  · change _ = ((T:ℂ) • (P * D)) * ((T⁻¹:ℝ) : ℂ) • (L * Ring.inverse D)
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hT.ne', Complex.ofReal_one, one_smul, mul_assoc P,
      ← mul_assoc D, hc, mul_assoc L, Ring.mul_inverse_cancel D hd, mul_one, hpl]

end HighDimensionalNeumannPolya
