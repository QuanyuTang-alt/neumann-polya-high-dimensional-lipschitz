module

public import HighDimensionalNeumannPolya.SmoothDensityLaw
public import HighDimensionalNeumannPolya.EdgeDerivative
public import HighDimensionalNeumannPolya.TraceDistributionFubini

/-! A smooth threshold law with strictly open layer-cake convention. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HighDimensionalNeumannPolya

def intervalStep (a b x : ℝ) := Real.smoothTransition ((x-a)/(b-a))

def intervalLaw (a b : ℝ) := densityLaw (deriv (intervalStep a b))

variable {a b : ℝ}

theorem intervalStep_mem (a b x : ℝ) : intervalStep a b x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem intervalStep_abs_le (a b x : ℝ) : |intervalStep a b x| ≤ 1 := by
  rw [abs_of_nonneg (intervalStep_mem a b x).1]
  exact (intervalStep_mem a b x).2

theorem intervalStep_zero (hab : a < b) {x : ℝ} (hx : x ≤ a) : intervalStep a b x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le))

theorem intervalStep_one (hab : a < b) {x : ℝ} (hx : b ≤ x) : intervalStep a b x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hab)).mpr
    (sub_le_sub hx le_rfl))

theorem intervalStep_smooth (a b : ℝ) : ContDiff ℝ ∞ (intervalStep a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem intervalStep_deriv_smooth (a b : ℝ) : ContDiff ℝ ∞ (deriv (intervalStep a b)) :=
  (contDiff_infty_iff_deriv.mp (intervalStep_smooth a b)).2

theorem intervalStep_mono (hab : a < b) : Monotone (intervalStep a b) :=
  fun _ _ h => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) (sub_nonneg.mpr hab.le))

theorem intervalStep_support (hab : a < b) :
    Function.support (deriv (intervalStep a b)) ⊆ Icc a b := by
  intro x hx
  constructor
  · by_contra! h
    have he : intervalStep a b =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
      (eventually_lt_nhds h).mono fun _ hy => intervalStep_zero hab hy.le
    exact hx (by rw [he.deriv_eq, deriv_const'])
  · by_contra! h
    have he : intervalStep a b =ᶠ[𝓝 x] fun _ => (1:ℝ) :=
      (eventually_gt_nhds h).mono fun _ hy => intervalStep_one hab hy.le
    exact hx (by rw [he.deriv_eq, deriv_const'])

theorem intervalStep_compact (hab : a < b) : HasCompactSupport (deriv (intervalStep a b)) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (intervalStep_support hab)

theorem intervalStep_integrable (hab : a < b) : Integrable (deriv (intervalStep a b)) :=
  (intervalStep_deriv_smooth a b).continuous.integrable_of_hasCompactSupport
    (intervalStep_compact hab)

theorem intervalStep_tendsto_bot (hab : a < b) : Tendsto (intervalStep a b) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' ((eventually_le_atBot a).mono fun _ hx =>
    (intervalStep_zero hab hx).symm)

theorem intervalStep_integral (hab : a < b) : (∫ x, deriv (intervalStep a b) x) = 1 := by
  have ht : Tendsto (intervalStep a b) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop b).mono fun _ hx =>
      (intervalStep_one hab hx).symm)
  simpa only [sub_zero] using integral_of_hasDerivAt_of_tendsto
    (fun x => ((contDiff_infty_iff_deriv.mp (intervalStep_smooth a b)).1 x).hasDerivAt)
    (intervalStep_integrable hab) (intervalStep_tendsto_bot hab) ht

theorem intervalLaw_probability (hab : a < b) : IsProbabilityMeasure (intervalLaw a b) :=
  densityLaw_probability (intervalStep_integrable hab)
    (fun _ => (intervalStep_mono hab).deriv_nonneg) (intervalStep_integral hab)

theorem intervalLaw_supported (hab : a < b) : ∀ᵐ x ∂intervalLaw a b, x ∈ Icc a b :=
  densityLaw_supported (intervalStep_deriv_smooth a b).continuous.measurable
    (intervalStep_support hab)

theorem intervalLaw_strict (hab : a < b) (y : ℝ) :
    (∫ x, if x < y then (1 : ℝ) else 0 ∂intervalLaw a b) = intervalStep a b y :=
  densityLaw_strict_cdf (intervalStep_integrable hab)
    (intervalStep_deriv_smooth a b).continuous.measurable
    (fun _ => (intervalStep_mono hab).deriv_nonneg)
    (fun x => ((contDiff_infty_iff_deriv.mp (intervalStep_smooth a b)).1 x).hasDerivAt)
    (intervalStep_tendsto_bot hab) y

theorem TraceDistribution.intervalLaw_count (D : TraceDistribution) (hab : a < b) :
    Integrable D.count (intervalLaw a b) ∧
      (∫ l, D.count l ∂intervalLaw a b) = D.eval (intervalStep a b) := by
  have := intervalLaw_probability hab
  simpa only [id_eq, intervalLaw_strict hab] using
    D.eval_count_integral (ν := intervalLaw a b) measurable_id

end HighDimensionalNeumannPolya
