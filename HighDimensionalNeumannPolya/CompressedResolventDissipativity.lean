module

public import HighDimensionalNeumannPolya.SignedImaginaryCoerciveInverse
public import HighDimensionalNeumannPolya.FiniteRankInverseReduction

/-!
The actual compressed ring inverse has the opposite imaginary sign.
Its damped denominator is invertible with inverse norm at most one,
and its signed damped resolvent has norm at most two. No count or
boundary hypotheses enter these operator identities.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace NNReal

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]

def compressedResolvent (A : H →L[ℂ] H) (C : K →L[ℂ] H) : K →L[ℂ] K :=
  C.adjoint.comp ((Ring.inverse A).comp C)

def signedDampedDenominator (L : K →L[ℂ] K) (a σ : ℝ) : K →L[ℂ] K :=
  1 + (Complex.I * (σ * a : ℝ)) • L

def signedDampedResolvent (L : K →L[ℂ] K) (a σ : ℝ) : K →L[ℂ] K :=
  (a : ℂ) • (L * Ring.inverse (signedDampedDenominator L a σ))

theorem compressedResolvent_opposite_imaginary_sign
    {A : H →L[ℂ] H} (hA : IsUnit A) (C : K →L[ℂ] H) {σ : ℝ}
    (hnum : ∀ v, 0 ≤ σ * (⟪v, A v⟫_ℂ).im) (w : K) :
    0 ≤ -σ * (⟪w, compressedResolvent A C w⟫_ℂ).im := by
  let v := Ring.inverse A (C w)
  have hav : A v = C w := congrArg (fun T : H →L[ℂ] H => T (C w))
    (Ring.mul_inverse_cancel A hA)
  have he : ⟪w, compressedResolvent A C w⟫_ℂ = ⟪A v, v⟫_ℂ := by
    simp only [compressedResolvent, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun x : H => ⟪x, v⟫_ℂ) hav.symm
  have hs : (⟪A v, v⟫_ℂ).im = -(⟪v, A v⟫_ℂ).im := inner_im_symm (𝕜 := ℂ) _ _
  rw [he, hs]
  simpa only [neg_mul, mul_neg, neg_neg] using hnum v

omit [CompleteSpace H] [CompleteSpace K] in
theorem signedDampedDenominator_real_coercivity
    (L : K →L[ℂ] K) {a σ : ℝ} (ha : 0 ≤ a)
    (hL : ∀ w, 0 ≤ -σ * (⟪w, L w⟫_ℂ).im) (w : K) :
    ‖w‖ ^ 2 ≤ (⟪w, signedDampedDenominator L a σ w⟫_ℂ).re := by
  have he : (⟪w, signedDampedDenominator L a σ w⟫_ℂ).re =
      ‖w‖ ^ 2 + a * (-σ * (⟪w, L w⟫_ℂ).im) := by
    have hs : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) w
    simp only [signedDampedDenominator, add_apply, one_apply_eq_self, smul_apply,
      inner_add_right, inner_smul_right, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, zero_sub, one_mul, zero_add, hs]
    ring
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg ha (hL w))

omit [CompleteSpace H] in
theorem signedDampedDenominator_isUnit_inverse_norm_le
    (L : K →L[ℂ] K) {a σ : ℝ} (ha : 0 ≤ a)
    (hL : ∀ w, 0 ≤ -σ * (⟪w, L w⟫_ℂ).im) :
    IsUnit (signedDampedDenominator L a σ) ∧
      ‖Ring.inverse (signedDampedDenominator L a σ)‖ ≤ 1 := by
  suffices IsUnit (signedDampedDenominator L a σ) ∧
      ‖Ring.inverse (signedDampedDenominator L a σ)‖ ≤ ((1 : ℝ≥0) : ℝ)⁻¹ by
    simpa only [NNReal.coe_one, inv_one] using this
  apply numericalCoercivity_isUnit_inverse_norm_le
    (signedDampedDenominator L a σ) (c := 1) zero_lt_one
  intro w
  calc
    _ = ‖w‖ ^ 2 := by simp
    _ ≤ (⟪w, signedDampedDenominator L a σ w⟫_ℂ).re :=
      signedDampedDenominator_real_coercivity L ha hL w
    _ ≤ ‖⟪w, signedDampedDenominator L a σ w⟫_ℂ‖ := Complex.re_le_norm _
    _ = _ := norm_inner_symm _ _

omit [CompleteSpace H] [CompleteSpace K] in
theorem signedDampedResolvent_identity
    (L : K →L[ℂ] K) (a σ : ℝ) (hD : IsUnit (signedDampedDenominator L a σ)) :
    (Complex.I * (σ : ℂ)) • signedDampedResolvent L a σ =
      1 - Ring.inverse (signedDampedDenominator L a σ) := by
  have hm := Ring.mul_inverse_cancel (signedDampedDenominator L a σ) hD
  simp only [signedDampedDenominator, add_mul, one_mul, smul_mul_assoc] at hm
  change Ring.inverse (signedDampedDenominator L a σ) +
    (Complex.I * (σ * a : ℝ)) • (L * Ring.inverse (signedDampedDenominator L a σ)) = 1 at hm
  calc
    _ = (Complex.I * (σ * a : ℝ)) •
        (L * Ring.inverse (signedDampedDenominator L a σ)) := by
      simp only [signedDampedResolvent, smul_smul, Complex.ofReal_mul, mul_assoc]
    _ = _ := eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hm)

omit [CompleteSpace H] in
theorem signedDampedResolvent_norm_le_two
    (L : K →L[ℂ] K) {a σ : ℝ} (ha : 0 ≤ a) (hσ : |σ| = 1)
    (hL : ∀ w, 0 ≤ -σ * (⟪w, L w⟫_ℂ).im) :
    ‖signedDampedResolvent L a σ‖ ≤ 2 := by
  obtain ⟨hD, hi⟩ := signedDampedDenominator_isUnit_inverse_norm_le L ha hL
  have hn : ‖Complex.I * (σ : ℂ)‖ = 1 := by
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, hσ, one_mul]
  calc
    _ = ‖(Complex.I * (σ : ℂ)) • signedDampedResolvent L a σ‖ := by
      rw [norm_smul, hn, one_mul]
    _ = ‖1 - Ring.inverse (signedDampedDenominator L a σ)‖ :=
      congrArg norm (signedDampedResolvent_identity L a σ hD)
    _ ≤ ‖(1 : K →L[ℂ] K)‖ + ‖Ring.inverse (signedDampedDenominator L a σ)‖ :=
      norm_sub_le _ _
    _ ≤ 2 := by
      have h1 : ‖(1 : K →L[ℂ] K)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      linarith

end HighDimensionalNeumannPolya
