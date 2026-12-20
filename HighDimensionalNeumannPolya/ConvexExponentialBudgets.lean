module

public import HighDimensionalNeumannPolya.ConvexPolynomialBudgets

/-!
Polynomial cutoff budgets are absorbed into the actual high-frequency
gain. Both the full numerator variation defect and the signed derivative
Taylor constant decay exponentially, with constants independent of the
dimension, domain and interpolation parameter.
-/

@[expose] public noncomputable section

open scoped NNReal

namespace HighDimensionalNeumannPolya

def CutoffExponentialBound (η : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 ≤ R → |f R| ≤ C * Real.exp (-η * R)

namespace CutoffExponentialBound

theorem add {η : ℝ} {f g : ℝ → ℝ}
    (hf : CutoffExponentialBound η f) (hg : CutoffExponentialBound η g) :
    CutoffExponentialBound η (fun R => f R + g R) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, fun R hR => ?_⟩
  exact ((abs_add_le _ _).trans (add_le_add (hf R hR) (hg R hR))).trans_eq (by ring)

theorem const_mul {η : ℝ} {f : ℝ → ℝ}
    (hf : CutoffExponentialBound η f) (z : ℝ) :
    CutoffExponentialBound η (fun R => z * f R) := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨|z| * C, mul_nonneg (abs_nonneg _) hC, fun R hR => ?_⟩
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hf R hR) (abs_nonneg _)).trans_eq (by ring)

theorem mono {η θ : ℝ} {f : ℝ → ℝ}
    (hf : CutoffExponentialBound η f) (hθ : θ ≤ η) :
    CutoffExponentialBound θ f := by
  obtain ⟨C, hC, hf⟩ := hf
  refine ⟨C, hC, fun R hR => (hf R hR).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith only [hθ, hR])) hC

theorem mul {η θ : ℝ} {f g : ℝ → ℝ}
    (hf : CutoffExponentialBound η f) (hg : CutoffExponentialBound θ g) :
    CutoffExponentialBound (η + θ) (fun R => f R * g R) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C * D, mul_nonneg hC hD, fun R hR => ?_⟩
  rw [abs_mul]
  exact (mul_le_mul (hf R hR) (hg R hR) (abs_nonneg _) (by positivity)).trans_eq (by
    simp only [mul_assoc, mul_left_comm, ← Real.exp_add]
    congr 3
    ring)

theorem sq {η : ℝ} {f : ℝ → ℝ} (hf : CutoffExponentialBound η f) :
    CutoffExponentialBound (2 * η) (fun R => f R ^ 2) := by
  simpa only [two_mul, pow_two] using hf.mul hf

theorem mul_polynomial {η : ℝ} {f g : ℝ → ℝ}
    (hf : CutoffExponentialBound η f) (hg : CutoffPolynomialBound g) (hη : 0 < η) :
    CutoffExponentialBound (η / 2) (fun R => f R * g R) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg.exponential_absorption hη
  refine ⟨C * D, mul_nonneg hC hD, fun R hR => ?_⟩
  rw [abs_mul]
  exact ((mul_le_mul_of_nonneg_right (hf R hR) (abs_nonneg _)).trans
    (by
      calc
        C * Real.exp (-η * R) * |g R| = C * (|g R| * Real.exp (-η * R)) := by ring
        _ ≤ C * (D * Real.exp (-η * R / 2)) := mul_le_mul_of_nonneg_left (hg R hR) hC
        _ = C * D * Real.exp (-(η / 2) * R) := by
          rw [show -η * R / 2 = -(η / 2) * R by ring]; ring))

end CutoffExponentialBound

theorem real_sqrt_exp_half (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  have he : Real.exp x = (Real.exp (x / 2)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he, Real.sqrt_sq (Real.exp_pos _).le]

theorem cutoffExponential_highXGain (ε : ℝ≥0) :
    CutoffExponentialBound (fullWeightExponent ε / 4)
      (fun R => fixedProductMarkGain ε .highX (2 * (R - 1))) := by
  refine ⟨Real.exp (fullWeightExponent ε / 4), (Real.exp_pos _).le, fun R _ => le_of_eq ?_⟩
  rw [abs_of_pos (fixedProductMarkGain_pos _ _ _)]
  dsimp only [fixedProductMarkGain]
  rw [← Real.exp_add]
  congr 1
  ring

theorem cutoffExponential_highXRootGain (ε : ℝ≥0) :
    CutoffExponentialBound (fullWeightExponent ε / 8)
      (fun R => Real.sqrt (fixedProductMarkGain ε .highX (2 * (R - 1)))) := by
  refine ⟨Real.exp (fullWeightExponent ε / 8), (Real.exp_pos _).le, fun R _ => le_of_eq ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  dsimp only [fixedProductMarkGain]
  rw [real_sqrt_exp_half, ← Real.exp_add]
  congr 1
  ring

theorem cutoffExponential_convexVariation (ε : ℝ≥0) (a : ℝ) (ha : 0 < a) (δ T : ℝ) :
    CutoffExponentialBound (fullWeightExponent ε / 16)
      (fun R => convexVariationDefectConstant ε a ha δ T R) := by
  have hη : 0 < fullWeightExponent ε / 8 := div_pos (fullWeightExponent_pos ε) (by norm_num)
  have hg := (cutoffExponential_highXGain ε).mono
    (show fullWeightExponent ε / 8 ≤ fullWeightExponent ε / 4 by
      linarith only [fullWeightExponent_pos ε])
  have h₁ := hg.mul_polynomial (cutoffPolynomial_convexVariation ε a ha δ T) hη
  have h₂ := (cutoffExponential_highXRootGain ε).mul_polynomial
    (CutoffPolynomialBound.const
      (2 * convexIncrementDampedConstant ε a ha δ T fixedLowXRootPowers fixedLowXRootPowers)) hη
  rw [show fullWeightExponent ε / 8 / 2 = fullWeightExponent ε / 16 by ring] at h₁ h₂
  exact h₁.add h₂

theorem cutoffExponential_convexHighXRootDefect (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (τ : ℝ≥0) :
    CutoffExponentialBound (fullWeightExponent ε / 16)
      (fun R => convexHighXRootDefectConstant ε a ha δ T R (2 * (R - 1)) τ) := by
  have hη : 0 < fullWeightExponent ε / 8 := div_pos (fullWeightExponent_pos ε) (by norm_num)
  have hg := (cutoffExponential_highXGain ε).mono
    (show fullWeightExponent ε / 8 ≤ fullWeightExponent ε / 4 by
      linarith only [fullWeightExponent_pos ε])
  have h₁ := hg.mul_polynomial
    (cutoffPolynomial_convexMarkedDefect ε a ha δ T .highX convexHighXRootPowers τ) hη
  have h₂ := (cutoffExponential_highXRootGain ε).mul_polynomial
    (CutoffPolynomialBound.const (Real.sqrt (convexRetainedMarkedDampedSquareConstant ε a ha δ T
      .highX (convexHighXRootPowers.advance fixedLowXRootPowers) fixedLowXRootPowers))) hη
  rw [show fullWeightExponent ε / 8 / 2 = fullWeightExponent ε / 16 by ring] at h₁ h₂
  exact h₁.add h₂

theorem cutoffExponential_convexDerivativeTaylor (ε : ℝ≥0) (a : ℝ) (ha : 0 < a)
    (δ T : ℝ) (τ : ℝ≥0) (q : ℝ≥0) (f : ℝ → ℂ) :
    CutoffExponentialBound (fullWeightExponent ε / 16)
      (fun R => convexDerivativeTaylorConstant ε a ha δ T R τ q f) := by
  have hη : 0 < fullWeightExponent ε / 8 := div_pos (fullWeightExponent_pos ε) (by norm_num)
  have hroot := (cutoffExponential_convexHighXRootDefect ε a ha δ T τ).sq
  rw [show 2 * (fullWeightExponent ε / 16) = fullWeightExponent ε / 8 by ring] at hroot
  have hp := (((cutoffPolynomial_convexDerivativeNorm δ).sqrt).mul
    (CutoffPolynomialBound.const (Real.sqrt a)⁻¹)).pow 2
  have h₁ := (hroot.mul_polynomial hp hη).const_mul (smoothTraceFourierConstant f)
  have hg := (cutoffExponential_highXGain ε).mono
    (show fullWeightExponent ε / 8 ≤ fullWeightExponent ε / 4 by
      linarith only [fullWeightExponent_pos ε])
  have h₂ := hg.mul_polynomial
    (cutoffPolynomial_convexDerivativeLinearTrace ε a ha δ T q f) hη
  rw [show fullWeightExponent ε / 8 / 2 = fullWeightExponent ε / 16 by ring] at h₁ h₂
  simpa only [convexDerivativeTaylorConstant, div_eq_mul_inv, mul_pow, mul_comm, mul_left_comm,
    mul_assoc] using h₁.add h₂

end HighDimensionalNeumannPolya
