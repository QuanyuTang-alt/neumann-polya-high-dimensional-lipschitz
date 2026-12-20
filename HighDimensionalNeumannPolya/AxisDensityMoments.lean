module

public import HighDimensionalNeumannPolya.GridSourceSpectra

/-! One scalar moment controls both the actual heat cost and the
directional differences of the multiplier. -/

@[expose] public noncomputable section
open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace
namespace HighDimensionalNeumannPolya
open NeumannProduct (Point)
open ComplexNeumann
variable {d : ℕ}

def axisMass (a : ℝ) (n : ℕ) (i : Fin d) (b : Point d → ℂ) :=
  ∫ v, axisMoment a n i v * ‖𝓕 b v‖^2

theorem axisMass_nonneg (a : ℝ) (n : ℕ) (i : Fin d) (b : Point d → ℂ) :
    0 ≤ axisMass a n i b :=
  integral_nonneg fun _ => mul_nonneg (axisMoment_nonneg _ _ _ _) (sq_nonneg _)

theorem axisMass_le_moving {b : Point d → ℂ} (hb : Integrable b)
    {F : Point d → ℝ} (hi : Integrable F) {a c : ℝ} (ha : 0 < a) (hc : a ≤ c)
    (n : ℕ) (i : Fin d) (U : OrthogonalFrame d)
    (hm : ∀ v, ‖𝓕 b (frameIsometry U v)‖^2 ≤ F v) :
    axisMass c n i b ≤ movingMoment F a n i U := by
  have hn (v : Point d) := (sq_nonneg _).trans (hm v)
  have hi' := (axisMoment_continuous a n i).comp (frameIsometry U).continuous
  have hj : Integrable (fun v => axisMoment a n i (frameIsometry U v) * F v) := by
    apply (radialMoment_integrable ha n hi).mono'
      (hi'.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    filter_upwards with v
    rw [Pi.mul_apply,Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (axisMoment_nonneg _ _ _ _) (hn v))]
    exact mul_le_mul_of_nonneg_right (axisMoment_le _ _ _ _ _) (hn v)
  have h (v : Point d) : axisMoment c n i (frameIsometry U v) * ‖𝓕 b (frameIsometry U v)‖^2 ≤
      axisMoment a n i (frameIsometry U v) * F v := by
    refine mul_le_mul ?_ (hm v) (sq_nonneg _) (axisMoment_nonneg _ _ _ _)
    unfold axisMoment
    gcongr
  rw [axisMass,← (frameIsometry U).measurePreserving.integral_comp
    (frameIsometry U).toHomeomorph.measurableEmbedding]
  refine integral_mono (hj.mono' ?_ ?_) hj h
  · exact (((axisMoment_continuous c n i).mul ((continuous_fourierIntegral hb).norm.pow 2)).comp
      (frameIsometry U).continuous).aestronglyMeasurable
  filter_upwards with v
  change ‖axisMoment c n i (frameIsometry U v) * ‖𝓕 b (frameIsometry U v)‖^2‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (axisMoment_nonneg _ _ _ _) (sq_nonneg _))]
  exact h v

theorem GridSource.axisEnergy_eq (C : GridSource d) (i : Fin d) :
    axisEnergy C.Ω C.fin i = axisMass (1/2) 1 i C.χ := by
  unfold axisEnergy heatDirectionEnergy heatDirectionFunction axisMass
  rw [fourier_freeHeat]
  apply integral_congr_ae
  filter_upwards [heatMultiplier_coeFn (1/4) (𝓕 (domainIndicator C.Ω C.fin)),
    fourier_domainIndicator_positionIndicator C.Ω C.fin] with v hv hz
  rw [EuclideanSpace.basisFun_inner,hv,hz,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,heatSymbol_eq_momentumLength,axisMoment,mul_one,sq_abs]
  rw [sq (Real.exp _),← Real.exp_add]
  norm_num only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  unfold χ
  rw [show ∀ x : ℝ, -(1/4)*x + -(1/4)*x = -(1/2)*x by intro; ring]
  ring

end HighDimensionalNeumannPolya
