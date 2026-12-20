module

public import HighDimensionalNeumannPolya.FrozenSquare

/-!
Square completion with the derivative of a real spatial multiplier.
The derivative maps are genuine bounded maps between Hilbert spaces.
Self-adjointness of `T† Qᵢ` is precisely the reality of `f ∂ᵢ f`;
it removes the modulation vector from the gradient correction.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya.FrozenTrial

variable {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ H] [InnerProductSpace ℂ K]
  [CompleteSpace H] [CompleteSpace K] {d : ℕ}

def cutoffGradientCorrection (T : H →L[ℂ] K)
    (Q : Fin d → H →L[ℂ] K) (Ξ : Fin d → H →L[ℂ] H) :
    H →L[ℂ] H :=
  -(∑ i, gram (Q i)) +
    Complex.I • ∑ i, (Ξ i * (T.adjoint.comp (Q i)) -
      (T.adjoint.comp (Q i)) * Ξ i)

theorem cutoffGradientCorrection_selfAdjoint (T : H →L[ℂ] K)
    (Q : Fin d → H →L[ℂ] K) (Ξ : Fin d → H →L[ℂ] H)
    (hΞ : ∀ i, IsSelfAdjoint (Ξ i))
    (hC : ∀ i, IsSelfAdjoint (T.adjoint.comp (Q i))) :
    IsSelfAdjoint (cutoffGradientCorrection T Q Ξ) := by
  rw [cutoffGradientCorrection, Finset.smul_sum]
  apply (isSelfAdjoint_sum _ (fun i _ => gram_selfAdjoint (Q i))).neg.add
  apply isSelfAdjoint_sum
  intro i _
  rw [isSelfAdjoint_iff]
  simp only [star_smul, Complex.star_def, Complex.conj_I, star_sub, star_mul,
    (hΞ i).star_eq, (hC i).star_eq, neg_smul, smul_sub]
  abel

theorem imaginary_commutator_re (T Q : H →L[ℂ] K)
    (X : H →L[ℂ] H) (hX : IsSelfAdjoint X)
    (hC : IsSelfAdjoint (T.adjoint.comp Q)) (u : H) :
    (⟪u, (Complex.I •
      (X * (T.adjoint.comp Q) - (T.adjoint.comp Q) * X)) u⟫_ℂ).re =
      -2 * (⟪T (X u), Q u⟫_ℂ).im := by
  have ha : ⟪u, X ((T.adjoint.comp Q) u)⟫_ℂ =
      ⟪T (X u), Q u⟫_ℂ := by
    have hs := (hX.isSymmetric u ((T.adjoint.comp Q) u)).symm
    change ⟪u, X ((T.adjoint.comp Q) u)⟫_ℂ =
      ⟪X u, (T.adjoint.comp Q) u⟫_ℂ at hs
    rw [hs, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  have hb : ⟪u, (T.adjoint.comp Q) (X u)⟫_ℂ =
      (starRingEnd ℂ) ⟪T (X u), Q u⟫_ℂ := by
    have hs := (hC.isSymmetric u (X u)).symm
    change ⟪u, (T.adjoint.comp Q) (X u)⟫_ℂ =
      ⟪(T.adjoint.comp Q) u, X u⟫_ℂ at hs
    rw [hs, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left, inner_conj_symm]
  simp only [smul_apply, sub_apply, mul_apply_eq_comp, inner_smul_right,
    inner_sub_right, ha, hb, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, Complex.sub_im, Complex.conj_im]
  ring

theorem real_derivative_pairing (T Q : H →L[ℂ] K)
    (hC : IsSelfAdjoint (T.adjoint.comp Q)) (u : H) :
    (⟪T u, Q u⟫_ℂ).im = 0 := by
  have hs := hC.isSymmetric u u
  change ⟪T.adjoint (Q u), u⟫_ℂ = ⟪u, T.adjoint (Q u)⟫_ℂ at hs
  rw [ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (𝕜 := ℂ) (T u) (Q u)] at hs
  have hi := congrArg Complex.im hs
  simp only [Complex.conj_im] at hi
  have hz : (⟪Q u, T u⟫_ℂ).im = 0 := by linarith only [hi]
  have he := congrArg Complex.im (inner_conj_symm (𝕜 := ℂ) (Q u) (T u))
  simp only [Complex.conj_im] at he
  linarith only [hz, he]

theorem cutoff_shifted_gradient_norm (T Q : H →L[ℂ] K)
    (X : H →L[ℂ] H) (hX : IsSelfAdjoint X)
    (hC : IsSelfAdjoint (T.adjoint.comp Q)) (r : ℝ) (u : H) :
    ‖T (X u) + (r : ℂ) • T u - Complex.I • Q u‖ ^ 2 =
      ‖T (X u) + (r : ℂ) • T u‖ ^ 2 + ‖Q u‖ ^ 2 -
        (⟪u, (Complex.I •
          (X * (T.adjoint.comp Q) - (T.adjoint.comp Q) * X)) u⟫_ℂ).re := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_I, one_mul,
    inner_smul_right, inner_add_left, inner_smul_left,
    imaginary_commutator_re T Q X hX hC]
  change _ - 2 *
    (Complex.I * (⟪T (X u), Q u⟫_ℂ +
      (starRingEnd ℂ) (r : ℂ) * ⟪T u, Q u⟫_ℂ)).re + ‖Q u‖ ^ 2 = _
  simp only [Complex.conj_ofReal, Complex.mul_re, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    real_derivative_pairing T Q hC u, mul_zero]
  ring

theorem cutoffGradientCorrection_re (T : H →L[ℂ] K)
    (Q : Fin d → H →L[ℂ] K) (Ξ : Fin d → H →L[ℂ] H)
    (hΞ : ∀ i, IsSelfAdjoint (Ξ i))
    (hC : ∀ i, IsSelfAdjoint (T.adjoint.comp (Q i))) (u : H) :
    (⟪u, cutoffGradientCorrection T Q Ξ u⟫_ℂ).re =
      -(∑ i, ‖Q i u‖ ^ 2) -
        2 * ∑ i, (⟪T (Ξ i u), Q i u⟫_ℂ).im := by
  rw [cutoffGradientCorrection, Finset.smul_sum]
  simp only [add_apply, neg_apply, smul_apply,
    sum_apply, inner_add_right, inner_neg_right, inner_sum,
    Complex.add_re, Complex.neg_re, Complex.re_sum, gram_re]
  change -(∑ i, ‖Q i u‖ ^ 2) +
    ∑ i, (⟪u, (Complex.I • (Ξ i * (T.adjoint.comp (Q i)) -
      (T.adjoint.comp (Q i)) * Ξ i)) u⟫_ℂ).re = _
  simp only [imaginary_commutator_re T (Q _) (Ξ _) (hΞ _) (hC _)]
  rw [← Finset.mul_sum]
  ring

theorem cutoff_square_completion (T : H →L[ℂ] K)
    (Q : Fin d → H →L[ℂ] K) (Ξ : Fin d → H →L[ℂ] H)
    (hΞ : ∀ i, IsSelfAdjoint (Ξ i))
    (hC : ∀ i, IsSelfAdjoint (T.adjoint.comp (Q i)))
    (G : H →L[ℂ] H) (hG : IsSelfAdjoint G)
    (p t : ℝ) (r : Fin d → ℝ) (u : H) :
    (⟪u, (numerator T Ξ G p t + (2 : ℂ) • cutoffGradientCorrection T Q Ξ -
      denominator Ξ G t r * denominator Ξ G t r) u⟫_ℂ).re =
      2 * (p * ‖T u‖ ^ 2 -
        ∑ i, ‖T (Ξ i u) + (r i : ℂ) • T u - Complex.I • Q i u‖ ^ 2) -
        ‖gram T u - denominator Ξ G t r u‖ ^ 2 := by
  have hs := square_completion T Ξ hΞ G hG p t r u
  have hg := cutoffGradientCorrection_re T Q Ξ hΞ hC u
  have hn :
      (∑ i, ‖T (Ξ i u) + (r i : ℂ) • T u - Complex.I • Q i u‖ ^ 2) =
        (∑ i, ‖T (Ξ i u) + (r i : ℂ) • T u‖ ^ 2) +
          (∑ i, ‖Q i u‖ ^ 2) + 2 * ∑ i, (⟪T (Ξ i u), Q i u⟫_ℂ).im := by
    simp only [cutoff_shifted_gradient_norm T (Q _) (Ξ _) (hΞ _) (hC _),
      imaginary_commutator_re T (Q _) (Ξ _) (hΞ _) (hC _)]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have he :
      numerator T Ξ G p t + (2 : ℂ) • cutoffGradientCorrection T Q Ξ -
          denominator Ξ G t r * denominator Ξ G t r =
        (numerator T Ξ G p t - denominator Ξ G t r * denominator Ξ G t r) +
          (2 : ℂ) • cutoffGradientCorrection T Q Ξ := by abel
  rw [he, add_apply, inner_add_right, Complex.add_re, hs,
    smul_apply, inner_smul_right]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  rw [hg, hn]
  ring

end HighDimensionalNeumannPolya.FrozenTrial
