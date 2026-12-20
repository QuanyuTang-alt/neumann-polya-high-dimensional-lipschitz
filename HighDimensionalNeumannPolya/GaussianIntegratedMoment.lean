module

public import HighDimensionalNeumannPolya.GaussianLayer
public import HighDimensionalNeumannPolya.MomentAverage

/-! After time integration, the Gaussian side converges uniformly to the
test at zero translation and unit threshold. The translation vector is
held fixed throughout the time integral. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

namespace NormalizedDomain

variable {q T η a : ℝ}

theorem integrated_pointwise_accuracy (hq : 0 < q) (hT : q ≤ T) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ≥0, (ε : ℝ) ≤ δ →
      ∀ u v : ℝ, 1/2 ≤ u → u < v → v ≤ 2 → 1-δ ≤ u → v ≤ 1+δ →
      ∀ X : NormalizedDomain, 4 ≤ X.d → ∀ (a : ℝ) (ha : 0 < a),
      ∀ r : Point X.d, (∀ i : Fin X.d, |r i| ≤ ε * decayWeight i.val) → ∀ y : Point X.d,
        let D := X.regularizedDistribution ha (momentFloor_pos hq)
        |(∫ t, D.gaussianLayer ε u v t r y ∂momentLaw q T) -
          X.regularized ha (cappedMoment q T)| ≤ η * gaussianMomentWeight y * X.B := by
  obtain ⟨δ, hδ, hs⟩ := gaussian_moment_accuracy hq hT hη
  refine ⟨δ, hδ, ?_⟩
  intro ε hε u v hu huv hv hu' hv' X hd a ha r hr y D
  have hh : 0 ≤ gaussianShift ε r y := gaussianFrozenDenominator_ge ε le_rfl r hr y
  have h := D.integrated_layer hq hT (lt_of_lt_of_le (by norm_num) hu) huv hh
  have := intervalLaw_probability huv
  simp only [TraceDistribution.gaussianLayer, integral_const_mul, h.2]
  rw [← integral_const_mul]
  refine abs_probability_integral_sub_le_const (h.1.const_mul _) ?_
  filter_upwards [intervalLaw_supported huv] with l hl
  have hl₀ := hu.trans hl.1
  have hl' : |l-1| ≤ δ := abs_le.mpr ⟨by linarith [hl.1], by linarith [hl.2]⟩
  dsimp only [D]
  rw [X.regularizedDistribution_shifted ha hq hT hl₀ hh]
  exact hs ε hε l ⟨hl₀, hl.2.trans hv⟩ hl' X hd a ha r hr y

theorem integrated_gaussian_accuracy (hq : 0 < q) (hT : q ≤ T) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ≥0, (ε : ℝ) ≤ δ →
      ∀ u v : ℝ, 1/2 ≤ u → u < v → v ≤ 2 → 1-δ ≤ u → v ≤ 1+δ →
      ∀ X : NormalizedDomain, 4 ≤ X.d → ∀ (a : ℝ) (ha : 0 < a),
      ∀ r : Point X.d, (∀ i : Fin X.d, |r i| ≤ ε * decayWeight i.val) →
        let D := X.regularizedDistribution ha (momentFloor_pos hq)
        |(∫ t, D.gaussianMean ε u v t r ∂momentLaw q T) -
          X.regularized ha (cappedMoment q T)| ≤ η * X.B := by
  let C := gaussianRegularizationExponentialConstant 4
  have hC : 0 < C := gaussianRegularizationExponentialConstant_pos _
  obtain ⟨δ, hδ, hs⟩ := integrated_pointwise_accuracy hq hT (div_pos hη hC)
  refine ⟨δ, hδ, ?_⟩
  intro ε hε u v hu huv hv hu' hv' X hd a ha r hr D
  have := momentLaw_finite hq hT
  have hi := D.gaussianLayer_integrable (μ := momentLaw q T) ε u v measurable_id
    (measurable_const (a := r))
  have he := D.gaussianMean_swap (μ := momentLaw q T) ε u v measurable_id
    (measurable_const (a := r))
  simp only [id_eq] at he
  rw [he]
  refine (abs_probability_integral_sub_le hi.integral_prod_right
    (((integrable_gaussianMomentWeight X.d).const_mul (η/C)).mul_const X.B)
      (Eventually.of_forall (hs ε hε u v hu huv hv hu' hv' X hd a ha r hr))).trans ?_
  rw [integral_mul_const, integral_const_mul]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (integral_gaussianMomentWeight_le X.d) (div_pos hη hC).le).trans_eq
      (div_mul_cancel₀ η hC.ne')) X.B_pos.le

end NormalizedDomain

end HighDimensionalNeumannPolya
