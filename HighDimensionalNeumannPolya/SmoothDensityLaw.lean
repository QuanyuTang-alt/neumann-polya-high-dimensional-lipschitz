module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! One-dimensional densities and their strictly open cumulative functions. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace HighDimensionalNeumannPolya

def densityLaw (ρ : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun t => ENNReal.ofReal (ρ t))

variable {ρ F : ℝ → ℝ}

theorem densityLaw_univ (hi : Integrable ρ) (hn : ∀ t, 0 ≤ ρ t) :
    densityLaw ρ univ = ENNReal.ofReal (∫ t, ρ t) := by
  rw [densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hn)]

theorem densityLaw_finite (hi : Integrable ρ) (hn : ∀ t, 0 ≤ ρ t) :
    IsFiniteMeasure (densityLaw ρ) :=
  ⟨(densityLaw_univ hi hn).trans_lt ENNReal.ofReal_lt_top⟩

theorem densityLaw_probability (hi : Integrable ρ) (hn : ∀ t, 0 ≤ ρ t) (he : (∫ t, ρ t) = 1) :
    IsProbabilityMeasure (densityLaw ρ) :=
  ⟨by rw [densityLaw_univ hi hn, he, ENNReal.ofReal_one]⟩

theorem densityLaw_supported (hm : Measurable ρ) {s : Set ℝ} (hs : Function.support ρ ⊆ s) :
    ∀ᵐ t ∂densityLaw ρ, t ∈ s := by
  rw [densityLaw, ae_withDensity_iff hm.ennreal_ofReal]
  exact Eventually.of_forall fun t ht => hs (show ρ t ≠ 0 from fun he =>
    ht (by rw [he, ENNReal.ofReal_zero]))

theorem integral_densityLaw (hm : Measurable ρ) (hn : ∀ t, 0 ≤ ρ t) (f : ℝ → ℝ) :
    (∫ t, f t ∂densityLaw ρ) = ∫ t, ρ t * f t := by
  rw [densityLaw, integral_withDensity_eq_integral_toReal_smul₀
    hm.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hn _), smul_eq_mul]

theorem densityLaw_strict_cdf (hi : Integrable ρ) (hm : Measurable ρ)
    (hn : ∀ t, 0 ≤ ρ t) (hd : ∀ t, HasDerivAt F (ρ t) t) (hF : Tendsto F atBot (𝓝 0))
    (x : ℝ) :
    (∫ t, if t < x then (1 : ℝ) else 0 ∂densityLaw ρ) = F x := by
  rw [integral_densityLaw hm hn]
  have he : (fun t => ρ t * (if t < x then (1:ℝ) else 0)) = (Iio x).indicator ρ := by
    funext t
    simp [indicator]
  rw [he, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hi.integrableOn hF, sub_zero]

end HighDimensionalNeumannPolya
