module

public import HighDimensionalNeumannPolya.RegularizedDistributionTests
public import HighDimensionalNeumannPolya.GaussianMomentAccuracy

/-! Measurability and integration of the Gaussian side with the exponential
time factor cancelled. The estimates here are for fixed dimension. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

theorem measurable_gaussianShift (ε : ℝ≥0) :
    Measurable (Function.uncurry (gaussianShift (d := d) ε)) := by
  have he : Function.uncurry (gaussianShift (d := d) ε) = fun z : Point d × Point d =>
      physicalRegularization ε z.2 + 2 * ⟪z.2, z.1⟫_ℝ + ‖z.1‖ ^ 2 := by
    funext z
    simp only [Function.uncurry, gaussianShift, gaussianFrozenDenominator, frozenDSymbol,
      physicalRegularization, physicalMomentum_momentumToFrequency, zero_add]
  rw [he]
  have hc := (contDiff_physicalRegularization ε (d := d) (n := 1)).continuous
  exact Continuous.measurable (by fun_prop)

namespace TraceDistribution

variable (D : TraceDistribution)

def gaussianLayer (ε : ℝ≥0) (u v t : ℝ) (r y : Point d) : ℝ :=
  Real.exp (physicalRegularization ε y) *
    D.eval (rescaledRealTest (intervalStep u v) (t + gaussianShift ε r y))

def gaussianMean (ε : ℝ≥0) (u v t : ℝ) (r : Point d) : ℝ :=
  ∫ y, D.gaussianLayer ε u v t r y ∂relativeGaussian d

theorem gaussianLayer_abs (ε : ℝ≥0) (u v t : ℝ) (r y : Point d) :
    |D.gaussianLayer ε u v t r y| ≤ Real.exp (physicalRegularization ε y) * D.mass := by
  rw [gaussianLayer, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((D.abs_eval_le (f := rescaledRealTest (intervalStep u v)
    (t + gaussianShift ε r y)) (M := 1) (fun _ => intervalStep_abs_le _ _ _)).trans_eq
      (mul_one _)) (Real.exp_pos _).le

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {t : S → ℝ} {r : S → Point d}

set_option maxHeartbeats 800000 in
theorem gaussianLayer_measurable (ε : ℝ≥0) (u v : ℝ) (ht : Measurable t) (hr : Measurable r) :
    Measurable (fun p : S × Point d => D.gaussianLayer ε u v (t p.1) (r p.1) p.2) := by
  have hc := (contDiff_physicalRegularization ε (d := d) (n := 1)).continuous
  refine (Real.continuous_exp.comp hc).measurable.comp measurable_snd |>.mul ?_
  refine D.measurable_eval (f := fun p : S × Point d =>
    rescaledRealTest (intervalStep u v) (t p.1 + gaussianShift ε (r p.1) p.2)) ?_
  let φ : S × Point d → Point d × Point d := fun z => (r z.1, z.2)
  have hφ : Measurable φ := by
    unfold φ
    fun_prop
  have hs := (measurable_gaussianShift (d := d) ε).comp hφ
  have hm : Measurable (fun z : S × Point d => t z.1 + gaussianShift ε (r z.1) z.2) :=
    (ht.comp measurable_fst).add hs
  have hy : Measurable (fun p : (S × Point d) × ℝ =>
      p.2 / (t p.1.1 + gaussianShift ε (r p.1.1) p.1.2)^2) :=
    measurable_snd.div ((hm.comp measurable_fst).pow_const 2)
  exact (intervalStep_smooth u v).continuous.measurable.comp hy

theorem gaussianLayer_integrable [IsFiniteMeasure μ] (ε : ℝ≥0) (u v : ℝ)
    (ht : Measurable t) (hr : Measurable r) :
    Integrable (fun p : S × Point d => D.gaussianLayer ε u v (t p.1) (r p.1) p.2)
      (μ.prod (relativeGaussian d)) := by
  apply (((integrable_relativeGaussian_exp_regularization (d := d) ε).comp_snd μ).mul_const
    D.mass).mono' (D.gaussianLayer_measurable ε u v ht hr).aestronglyMeasurable
  exact Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs]
    exact D.gaussianLayer_abs ε u v (t p.1) (r p.1) p.2

theorem gaussianMean_integrable [IsFiniteMeasure μ] (ε : ℝ≥0) (u v : ℝ)
    (ht : Measurable t) (hr : Measurable r) :
    Integrable (fun p : S => D.gaussianMean ε u v (t p) (r p)) μ :=
  (D.gaussianLayer_integrable ε u v ht hr).integral_prod_left

theorem gaussianMean_swap [IsFiniteMeasure μ] (ε : ℝ≥0) (u v : ℝ)
    (ht : Measurable t) (hr : Measurable r) :
    (∫ p, D.gaussianMean ε u v (t p) (r p) ∂μ) =
      ∫ y, ∫ p, D.gaussianLayer ε u v (t p) (r p) y ∂μ ∂relativeGaussian d :=
  integral_integral_swap (f := fun p y => D.gaussianLayer ε u v (t p) (r p) y)
    (D.gaussianLayer_integrable ε u v ht hr)

end TraceDistribution
end HighDimensionalNeumannPolya
