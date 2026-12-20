module

public import HighDimensionalNeumannPolya.ImaginaryCoerciveInverse

/-! Genuine inverse bounds for either common sign of the imaginary numerical range. -/

@[expose] public noncomputable section

open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem signedImaginaryCoercivity_isUnit_inverse_norm_le (A : H →L[ℂ] H)
    {c : ℝ≥0} (hc : 0 < c) {σ : ℝ} (hσ : |σ| = 1)
    (hA : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A v⟫_ℂ).im) :
    IsUnit A ∧ ‖Ring.inverse A‖ ≤ (c : ℝ)⁻¹ := by
  apply numericalCoercivity_isUnit_inverse_norm_le A hc
  intro v
  calc
    _ = (c : ℝ) * ‖v‖ ^ 2 := mul_comm _ _
    _ ≤ σ * (⟪v, A v⟫_ℂ).im := hA v
    _ ≤ |σ * (⟪v, A v⟫_ℂ).im| := le_abs_self _
    _ = |(⟪v, A v⟫_ℂ).im| := by rw [abs_mul, hσ, one_mul]
    _ ≤ ‖⟪v, A v⟫_ℂ‖ := Complex.abs_im_le_norm _
    _ = _ := norm_inner_symm _ _

theorem signedImaginaryCoercivity_selfAdjoint_perturbation_inverse (A Y : H →L[ℂ] H)
    (hY : IsSelfAdjoint Y) {c : ℝ≥0} (hc : 0 < c) {σ : ℝ} (hσ : |σ| = 1)
    (hA : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ σ * (⟪v, A v⟫_ℂ).im) (θ : ℝ) :
    IsUnit (A - (θ : ℂ) • Y) ∧
      ‖Ring.inverse (A - (θ : ℂ) • Y)‖ ≤ (c : ℝ)⁻¹ := by
  apply signedImaginaryCoercivity_isUnit_inverse_norm_le _ hc hσ
  intro v
  simpa only [sub_apply, smul_apply, inner_sub_right, inner_smul_right, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_add,
    selfAdjoint_inner_im_zero Y hY v, mul_zero, sub_zero] using hA v

end HighDimensionalNeumannPolya
