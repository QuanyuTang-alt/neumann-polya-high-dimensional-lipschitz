module

public import Mathlib.Analysis.InnerProductSpace.Positive

/-!
Invertibility and the inverse norm bound from a positive imaginary
numerical range. Self-adjoint perturbations do not change the bound.
The inverse is mathlib's actual two-sided ring inverse.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem numericalCoercivity_isUnit_inverse_norm_le (A : H →L[ℂ] H)
    {c : ℝ≥0} (hc : 0 < c)
    (hA : ∀ v, ‖v‖ ^ 2 * c ≤ ‖⟪A v, v⟫_ℂ‖) :
    IsUnit A ∧ ‖Ring.inverse A‖ ≤ (c : ℝ)⁻¹ := by
  have hunit := ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A hc hA
  have hanti := ContinuousLinearMap.antilipschitz_of_forall_le_inner_map A hc hA
  refine ⟨hunit, ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_⟩
  intro v
  have h := hanti.le_mul_dist (Ring.inverse A v) 0
  have hinv : A (Ring.inverse A v) = v := by
    have hi := congrArg (fun B : H →L[ℂ] H => B v) (Ring.mul_inverse_cancel A hunit)
    exact hi
  simpa only [map_zero, dist_zero_right, hinv, NNReal.coe_inv] using h

theorem imaginaryCoercivity_isUnit_inverse_norm_le (A : H →L[ℂ] H)
    {c : ℝ≥0} (hc : 0 < c)
    (hA : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, A v⟫_ℂ).im) :
    IsUnit A ∧ ‖Ring.inverse A‖ ≤ (c : ℝ)⁻¹ := by
  apply numericalCoercivity_isUnit_inverse_norm_le A hc
  intro v
  calc
    _ = (c : ℝ) * ‖v‖ ^ 2 := mul_comm _ _
    _ ≤ (⟪v, A v⟫_ℂ).im := hA v
    _ ≤ ‖⟪v, A v⟫_ℂ‖ := Complex.im_le_norm _
    _ = _ := norm_inner_symm _ _

theorem selfAdjoint_inner_im_zero (Z : H →L[ℂ] H)
    (hZ : IsSelfAdjoint Z) (v : H) : (⟪v, Z v⟫_ℂ).im = 0 := by
  have h := congrArg Complex.im (hZ.isSymmetric v v)
  have hs := inner_im_symm (𝕜 := ℂ) (Z v) v
  change (⟪Z v, v⟫_ℂ).im = -(⟪v, Z v⟫_ℂ).im at hs
  change (⟪Z v, v⟫_ℂ).im = (⟪v, Z v⟫_ℂ).im at h
  linarith

theorem imaginaryCoercivity_selfAdjoint_perturbation_inverse (M Z : H →L[ℂ] H)
    (hZ : IsSelfAdjoint Z) {c : ℝ≥0} (hc : 0 < c)
    (hM : ∀ v, (c : ℝ) * ‖v‖ ^ 2 ≤ (⟪v, M v⟫_ℂ).im) :
    IsUnit (M - Z) ∧ ‖Ring.inverse (M - Z)‖ ≤ (c : ℝ)⁻¹ := by
  apply imaginaryCoercivity_isUnit_inverse_norm_le (M - Z) hc
  intro v
  simpa only [sub_apply, inner_sub_right, Complex.sub_im,
    selfAdjoint_inner_im_zero Z hZ v, sub_zero] using hM v

end HighDimensionalNeumannPolya
