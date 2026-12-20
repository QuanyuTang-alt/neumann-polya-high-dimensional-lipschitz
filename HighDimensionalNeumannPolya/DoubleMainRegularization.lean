module

public import HighDimensionalNeumannPolya.InsideRootRegularization

/-!
The scalar two-variable trace converges with an explicit square-root
modulus. Both integrands are integrable actual operator kernels.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem cutoffRootProduct_abs_error_le_overlap {a : ℝ} (ha : 0 < a)
    (t : ℝ) (ξ η : Point d) :
    |FrozenTrial.cutoffRoot a (shellX d t ξ) * FrozenTrial.cutoffRoot a (shellX d t η) -
      Real.sqrt (shellX d t ξ) * Real.sqrt (shellX d t η)| ≤
        (2 * Real.sqrt a) * shellOverlapProfile t 1 (η - ξ) ξ := by
  by_cases hξ : 0 < shellX d t ξ
  · by_cases hη : 0 < shellX d t η
    · have hmem : 0 < shellX d t ξ ∧ 0 < shellX d t (ξ + (η - ξ)) := by
        simpa only [add_sub_cancel] using And.intro hξ hη
      rw [shellOverlapProfile, indicator_of_mem hmem, add_sub_cancel, pow_one]
      let x := shellX d t ξ
      let y := shellX d t η
      let v := FrozenTrial.cutoffRoot a x * FrozenTrial.cutoffRoot a y -
        Real.sqrt x * Real.sqrt y
      have he : v ^ 2 ≤ 2 * a * (x + y) := cutoffRootProduct_error_sq_le ha hξ.le hη.le
      have hm : x + y ≤ 2 * (1 + x + y) ^ 2 := by
        nlinarith only [hξ, hη, sq_nonneg (x + y)]
      have hb : v ^ 2 ≤ (2 * Real.sqrt a * (1 + x + y)) ^ 2 := by
        apply he.trans
        rw [mul_pow, mul_pow, Real.sq_sqrt ha.le]
        exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2 * a)).trans_eq (by ring)
      change |v| ≤ 2 * Real.sqrt a * (1 + x + y)
      nlinarith only [hb, sq_abs v, abs_nonneg v,
        mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg a))
          (by dsimp only [x, y]; linarith only [hξ, hη] : 0 ≤ 1 + x + y)]
    · rw [(regularizedRoot_edgeBounds ha).zero _ (le_of_not_gt hη),
        Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hη), mul_zero, mul_zero, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (shellOverlapProfile_nonneg t 1 (η - ξ) ξ)
  · rw [(regularizedRoot_edgeBounds ha).zero _ (le_of_not_gt hξ),
      Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hξ), zero_mul, zero_mul, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (shellOverlapProfile_nonneg t 1 (η - ξ) ξ)

def doubleTraceIntegrand (Ω : Opens (Point d)) (m : BoundedSymbol (Point d))
    (k : ℝ → ℝ) (t : ℝ) (z : Point d × Point d) : ℂ :=
  m.symbol z.2 * ((k (shellX d t z.1) * k (shellX d t z.2) *
    momentumLength (z.2 - z.1) ^ 2 * ‖positionKernel Ω z.1 z.2‖ ^ 2 : ℝ) : ℂ)

theorem doubleTraceIntegrand_difference_norm_le
    (Ω : Opens (Point d)) (m : BoundedSymbol (Point d)) {a : ℝ} (ha : 0 < a)
    (t : ℝ) (z : Point d × Point d) :
    ‖doubleTraceIntegrand Ω m (FrozenTrial.cutoffRoot a) t z -
      doubleTraceIntegrand Ω m Real.sqrt t z‖ ≤
        (2 * (m.bound : ℝ) * Real.sqrt a) * midpointKernelDensity Ω 1 1 t z := by
  have he : doubleTraceIntegrand Ω m (FrozenTrial.cutoffRoot a) t z -
      doubleTraceIntegrand Ω m Real.sqrt t z =
      m.symbol z.2 *
        (((FrozenTrial.cutoffRoot a (shellX d t z.1) * FrozenTrial.cutoffRoot a (shellX d t z.2) -
          Real.sqrt (shellX d t z.1) * Real.sqrt (shellX d t z.2)) *
          momentumLength (z.2 - z.1) ^ 2 * ‖positionKernel Ω z.1 z.2‖ ^ 2 : ℝ) : ℂ) := by
    unfold doubleTraceIntegrand
    push_cast
    ring
  rw [he]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, sq_abs,
    abs_of_nonneg (sq_nonneg ‖positionKernel Ω z.1 z.2‖)]
  simp only [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (m.norm_le z.2) (cutoffRootProduct_abs_error_le_overlap ha t z.1 z.2)
      (abs_nonneg _) m.bound.coe_nonneg) (sq_nonneg _)) (sq_nonneg _)).trans_eq
  unfold midpointKernelDensity
  simp only [Nat.mul_one]
  ring

theorem doubleMainTrace_regularization_difference_heat_le
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (hd : 4 ≤ d)
    (m : BoundedSymbol (Point d)) (hi : Integrable (fun ξ => ‖m.symbol ξ‖ ^ 2))
    {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖operatorTrace (m.operator volume * positionProjection Ω *
        regularizedRootDoubleCommutator Ω a ha t) -
      operatorTrace (m.operator volume * positionProjection Ω * sharpRootDoubleCommutator Ω t)‖ ≤
      (2 * (m.bound : ℝ) * Real.sqrt a) * insideDoubleMainHeatConstant 0 *
        relativeHeatMass Ω hfinite := by
  rw [regularizedRootDoubleCommutator, sharpRootDoubleCommutator,
    operatorTrace_multiplier_position_double_eq_scalar Ω hfinite hpos hd m hi
      (regularizedRoot_edgeBounds ha) (FrozenTrial.cutoffRoot_continuous a).measurable
      (regularizedRoot_abs_le_sqrt a) ht ht1,
    operatorTrace_multiplier_position_double_eq_scalar Ω hfinite hpos hd m hi
      sharpRoot_edgeBounds Real.continuous_sqrt.measurable sharpRoot_abs_le_sqrt ht ht1]
  have hi₁ : Integrable (doubleTraceIntegrand Ω m (FrozenTrial.cutoffRoot a) t)
      (volume.prod volume) :=
    multiplier_position_double_pairing_integrable Ω hfinite hpos hd m hi
      (regularizedRoot_edgeBounds ha) (FrozenTrial.cutoffRoot_continuous a).measurable
      (regularizedRoot_abs_le_sqrt a) ht ht1
  have hi₀ : Integrable (doubleTraceIntegrand Ω m Real.sqrt t) (volume.prod volume) :=
    multiplier_position_double_pairing_integrable Ω hfinite hpos hd m hi
      sharpRoot_edgeBounds Real.continuous_sqrt.measurable sharpRoot_abs_le_sqrt ht ht1
  change ‖(∫ z, doubleTraceIntegrand Ω m (FrozenTrial.cutoffRoot a) t z ∂volume.prod volume) -
    ∫ z, doubleTraceIntegrand Ω m Real.sqrt t z ∂volume.prod volume‖ ≤ _
  rw [← integral_sub hi₁ hi₀]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (hi₁.sub hi₀).norm
    ((integrable_midpointKernelDensity Ω hfinite hpos hd 1 (by norm_num : 1 ≤ 1)
      ht ht1).const_mul (2 * (m.bound : ℝ) * Real.sqrt a))
    (doubleTraceIntegrand_difference_norm_le Ω m ha t)).trans
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left
    (integral_midpointKernelDensity_heat_le Ω hfinite hpos hd 1 (by norm_num : 1 ≤ 1) ht ht1)
    (by positivity : 0 ≤ 2 * (m.bound : ℝ) * Real.sqrt a)).trans_eq (by
      unfold insideDoubleMainHeatConstant
      norm_num
      ring)

end HighDimensionalNeumannPolya
