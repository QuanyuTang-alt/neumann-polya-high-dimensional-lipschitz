module

public import HighDimensionalNeumannPolya.GaussianExponential
public import HighDimensionalNeumannPolya.GaussianAngularCoupling

/-!
The original frozen Gaussian weight is exp(t + g(y)), with the actual
source regularization g. Its integrability and dimension-free bound
hold for every regularization parameter. The resulting integration
lemma retains the relative heat scale of a uniformly small error.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

def gaussianRegularizationSquareScale (ε : ℝ≥0) : ℝ :=
  (3200 * (ε : ℝ) ^ 2 + 1)⁻¹

theorem gaussianRegularizationSquareScale_pos (ε : ℝ≥0) :
    0 < gaussianRegularizationSquareScale ε := by
  unfold gaussianRegularizationSquareScale
  positivity

theorem gaussianRegularizationSquareScale_small (ε : ℝ≥0) :
    1600 * gaussianRegularizationSquareScale ε * (ε : ℝ) ^ 2 < 1 := by
  have hden : 0 < 3200 * (ε : ℝ) ^ 2 + 1 := by positivity
  rw [gaussianRegularizationSquareScale, mul_comm 1600, mul_assoc,
    ← div_eq_inv_mul]
  exact (div_lt_one hden).mpr (by nlinarith only [sq_nonneg (ε : ℝ)])

theorem self_le_scaled_square {c : ℝ} (hc : 0 < c) (x : ℝ) :
    x ≤ 1 / (4 * c) + c * x ^ 2 := by
  have h4 : 0 < 4 * c := by positivity
  have hi : (1 / (4 * c)) * (4 * c) = 1 := div_mul_cancel₀ _ h4.ne'
  apply (mul_le_mul_iff_of_pos_right h4).mp
  nlinarith only [sq_nonneg (2 * c * x - 1), hi]

def gaussianRegularizationExponentialConstant (ε : ℝ≥0) : ℝ :=
  let c := gaussianRegularizationSquareScale ε
  Real.exp (1 / (4 * c)) * Real.exp (1600 * c * (ε : ℝ) ^ 2) *
    (1 + gaussianSquareIntegral ((1600 * c * (ε : ℝ) ^ 2) / 2))

theorem gaussianRegularizationExponentialConstant_pos (ε : ℝ≥0) :
    0 < gaussianRegularizationExponentialConstant ε := by
  unfold gaussianRegularizationExponentialConstant
  have hG := gaussianSquareIntegral_nonneg
    ((1600 * gaussianRegularizationSquareScale ε * (ε : ℝ) ^ 2) / 2)
  exact mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (by linarith only [hG])

variable {d : ℕ}

theorem integrable_relativeGaussian_exp_regularization (ε : ℝ≥0) :
    Integrable (fun y : Point d =>
      Real.exp (regularization ε (momentumToFrequency y))) (relativeGaussian d) := by
  let c := gaussianRegularizationSquareScale ε
  have hc : 0 < c := gaussianRegularizationSquareScale_pos ε
  have hsmall := gaussianRegularizationSquareScale_small ε
  have hi := (integrable_relativeGaussian_exp_regularization_sq (d := d) ε hc.le hsmall).const_mul
    (Real.exp (1 / (4 * c)))
  apply hi.mono'
  · exact (Real.continuous_exp.comp
      ((regularization_continuous ε).comp momentumToFrequency_continuous)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (self_le_scaled_square hc _)

theorem integral_relativeGaussian_exp_regularization_le (ε : ℝ≥0) :
    (∫ y : Point d, Real.exp (regularization ε (momentumToFrequency y))
      ∂relativeGaussian d) ≤ gaussianRegularizationExponentialConstant ε := by
  let c := gaussianRegularizationSquareScale ε
  have hc : 0 < c := gaussianRegularizationSquareScale_pos ε
  have hsmall := gaussianRegularizationSquareScale_small ε
  calc
    _ ≤ ∫ y : Point d, Real.exp (1 / (4 * c)) *
        Real.exp (c * regularization ε (momentumToFrequency y) ^ 2) ∂relativeGaussian d :=
      integral_mono (integrable_relativeGaussian_exp_regularization ε)
        ((integrable_relativeGaussian_exp_regularization_sq ε hc.le hsmall).const_mul _)
        (fun y => by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (self_le_scaled_square hc _))
    _ = Real.exp (1 / (4 * c)) *
        (∫ y : Point d, Real.exp (c * regularization ε (momentumToFrequency y) ^ 2)
          ∂relativeGaussian d) := integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left
      (integral_relativeGaussian_exp_regularization_sq_le ε hc.le hsmall)
        (Real.exp_pos _).le).trans_eq (by
          change _ = Real.exp (1 / (4 * c)) * Real.exp (1600 * c * (ε : ℝ) ^ 2) *
            (1 + gaussianSquareIntegral ((1600 * c * (ε : ℝ) ^ 2) / 2))
          ring)

theorem integrable_relativeGaussian_exp_shift_regularization (ε : ℝ≥0) (t : ℝ) :
    Integrable (fun y : Point d =>
      Real.exp (t + regularization ε (momentumToFrequency y))) (relativeGaussian d) := by
  simpa only [Real.exp_add] using
    (integrable_relativeGaussian_exp_regularization (d := d) ε).const_mul (Real.exp t)

theorem integral_relativeGaussian_exp_shift_regularization_le (ε : ℝ≥0)
    {t T : ℝ} (htT : t ≤ T) :
    (∫ y : Point d, Real.exp (t + regularization ε (momentumToFrequency y))
      ∂relativeGaussian d) ≤ Real.exp T * gaussianRegularizationExponentialConstant ε := by
  simp_rw [Real.exp_add]
  rw [integral_const_mul]
  exact mul_le_mul (Real.exp_le_exp.mpr htT)
    (integral_relativeGaussian_exp_regularization_le ε)
    (integral_nonneg fun _ => (Real.exp_pos _).le)
    (Real.exp_pos _).le

def gaussianFrozenDenominator (ε : ℝ≥0) (t : ℝ) (r y : Point d) : ℝ :=
  frozenDSymbol ε t r (momentumToFrequency y)

theorem gaussianFrozenDenominator_ge (ε : ℝ≥0) {δ t : ℝ} (hδt : δ ≤ t)
    (r : Point d) (hr : ∀ i : Fin d, |r i| ≤ ε * decayWeight i.val) (y : Point d) :
    δ ≤ gaussianFrozenDenominator ε t r y :=
  hδt.trans (frozenDSymbol_ge ε t r (momentumToFrequency y) hr)

theorem gaussianFrozenError_weighted_integral_le (ε : ℝ≥0) {t T η B : ℝ}
    (htT : t ≤ T) (hη : 0 ≤ η) (hB : 0 ≤ B) {F : Point d → ℂ}
    (hF : AEStronglyMeasurable F (relativeGaussian d))
    (hbound : ∀ y, ‖F y‖ ≤ η * B) :
    Integrable (fun y => (Real.exp (t + regularization ε (momentumToFrequency y)) : ℂ) * F y)
      (relativeGaussian d) ∧
      ‖∫ y, (Real.exp (t + regularization ε (momentumToFrequency y)) : ℂ) * F y
        ∂relativeGaussian d‖ ≤
        (η * Real.exp T * gaussianRegularizationExponentialConstant ε) * B := by
  let w : Point d → ℝ := fun y => Real.exp (t + regularization ε (momentumToFrequency y))
  have hw : Integrable w (relativeGaussian d) :=
    integrable_relativeGaussian_exp_shift_regularization ε t
  have hwc : Continuous w := Real.continuous_exp.comp
    (continuous_const.add ((regularization_continuous ε).comp momentumToFrequency_continuous))
  have hm : AEStronglyMeasurable (fun y => (w y : ℂ) * F y) (relativeGaussian d) :=
    (Complex.continuous_ofReal.comp hwc).aestronglyMeasurable.mul hF
  have hp (y : Point d) : ‖(w y : ℂ) * F y‖ ≤ (η * B) * w y := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (hbound y) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hdom := hw.const_mul (η * B)
  have hi := hdom.mono' hm (Filter.Eventually.of_forall hp)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ y, ‖(w y : ℂ) * F y‖ ∂relativeGaussian d := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (η * B) * w y ∂relativeGaussian d := integral_mono hi.norm hdom hp
    _ = (η * B) * ∫ y, w y ∂relativeGaussian d := integral_const_mul _ _
    _ ≤ (η * B) * (Real.exp T * gaussianRegularizationExponentialConstant ε) :=
      mul_le_mul_of_nonneg_left (integral_relativeGaussian_exp_shift_regularization_le ε htT)
        (mul_nonneg hη hB)
    _ = _ := by ring

theorem exists_gaussianFrozenError_accuracy (ε : ℝ≥0) (T : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∀ d : ℕ, ∀ B : ℝ, 0 ≤ B → ∀ t : ℝ, t ≤ T →
      ∀ F : Point d → ℂ, AEStronglyMeasurable F (relativeGaussian d) →
        (∀ y, ‖F y‖ ≤ ζ * B) →
          Integrable (fun y => (Real.exp (t + regularization ε (momentumToFrequency y)) : ℂ) * F y)
            (relativeGaussian d) ∧
            ‖∫ y, (Real.exp (t + regularization ε (momentumToFrequency y)) : ℂ) * F y
              ∂relativeGaussian d‖ ≤ η * B := by
  let C := Real.exp T * gaussianRegularizationExponentialConstant ε
  have hC : 0 < C := mul_pos (Real.exp_pos _) (gaussianRegularizationExponentialConstant_pos ε)
  let ζ := η / (C + 1)
  have hζ : 0 < ζ := div_pos hη (by linarith only [hC])
  refine ⟨ζ, hζ, ?_⟩
  intro d B hB t htT F hF hb
  obtain ⟨hi, hn⟩ := gaussianFrozenError_weighted_integral_le ε htT hζ.le hB hF hb
  refine ⟨hi, hn.trans (mul_le_mul_of_nonneg_right ?_ hB)⟩
  calc
    _ = ζ * C := by dsimp only [C]; ring
    _ ≤ ζ * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) hζ.le
    _ = η := div_mul_cancel₀ _ (by linarith only [hC])

end HighDimensionalNeumannPolya
