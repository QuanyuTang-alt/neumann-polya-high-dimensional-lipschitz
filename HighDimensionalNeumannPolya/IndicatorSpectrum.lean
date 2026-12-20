module

public import HighDimensionalNeumannPolya.HeatScale
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
The actual normalized Fourier power measure of a finite-volume
indicator. Mathlib frequencies `ξ` correspond to physical momenta
`2π ξ`; the heat-loss formulas use that conversion exactly.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def indicatorSpectrumDensity (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ξ : Point d) : ℝ :=
  ‖(𝓕 (domainIndicator Ω hfinite)) ξ‖ ^ 2 / domainVolume (Ω : Set (Point d))

theorem indicatorSpectrumDensity_nonneg (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (ξ : Point d) :
    0 ≤ indicatorSpectrumDensity Ω hfinite ξ :=
  div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg

theorem integrable_indicatorSpectrumDensity (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    Integrable (indicatorSpectrumDensity Ω hfinite) :=
  (integrable_norm_sq (𝓕 (domainIndicator Ω hfinite))).div_const _

def indicatorSpectrum (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) : Measure (Point d) :=
  volume.withDensity (fun ξ => ENNReal.ofReal (indicatorSpectrumDensity Ω hfinite ξ))

theorem indicatorSpectrum_isProbability (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) :
    IsProbabilityMeasure (indicatorSpectrum Ω hfinite) := by
  constructor
  rw [indicatorSpectrum, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_indicatorSpectrumDensity Ω hfinite)
      (Filter.Eventually.of_forall (indicatorSpectrumDensity_nonneg Ω hfinite))]
  change ENNReal.ofReal (∫ ξ, ‖(𝓕 (domainIndicator Ω hfinite)) ξ‖ ^ 2 /
    domainVolume (Ω : Set (Point d))) = 1
  rw [integral_div, integral_norm_sq, Lp.norm_fourier_eq,
    norm_domainIndicator_sq, div_self (domainVolume_pos hpos hfinite).ne',
    ENNReal.ofReal_one]

theorem integral_indicatorSpectrum (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (g : Point d → ℝ) :
    (∫ ξ, g ξ ∂indicatorSpectrum Ω hfinite) =
      (∫ ξ, g ξ * ‖(𝓕 (domainIndicator Ω hfinite)) ξ‖ ^ 2) /
        domainVolume (Ω : Set (Point d)) := by
  rw [indicatorSpectrum, integral_withDensity_eq_integral_toReal_smul₀
    (integrable_indicatorSpectrumDensity Ω hfinite).aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (indicatorSpectrumDensity_nonneg Ω hfinite _)]
  rw [← integral_div]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    change (‖(𝓕 (domainIndicator Ω hfinite)) ξ‖ ^ 2 /
      domainVolume (Ω : Set (Point d))) * g ξ =
      (g ξ * ‖(𝓕 (domainIndicator Ω hfinite)) ξ‖ ^ 2) /
        domainVolume (Ω : Set (Point d))
    ring

theorem integral_indicatorSpectrum_heatDeficit (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (s : ℝ≥0) :
    (∫ ξ, (1 - heatSymbol s ξ) ∂indicatorSpectrum Ω hfinite) =
      normalizedHeatLoss Ω hfinite s := by
  rw [integral_indicatorSpectrum, integral_heatDeficit, norm_domainIndicator_sq]
  rfl

def momentumLength (ξ : Point d) : ℝ := 2 * Real.pi * ‖ξ‖

theorem momentumLength_nonneg (ξ : Point d) : 0 ≤ momentumLength ξ := by
  unfold momentumLength
  positivity

theorem continuous_momentumLength : Continuous (momentumLength (d := d)) :=
  continuous_const.mul continuous_norm

theorem heatSymbol_eq_momentumLength (s : ℝ≥0) (ξ : Point d) :
    heatSymbol s ξ = Real.exp (-(s : ℝ) * momentumLength ξ ^ 2) := by
  unfold heatSymbol momentumLength
  congr 1
  ring

theorem heatDeficit_lower_on_unitInterval {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    u ≤ 2 * (1 - Real.exp (-u)) := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp u) (Real.exp_pos (-u)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
  by_cases h : Real.exp (-u) ≤ 1 / 2
  · linarith only [h, hu1]
  · have h' : 1 / 2 ≤ Real.exp (-u) := (lt_of_not_ge h).le
    have hm := mul_le_mul_of_nonneg_left h' hu
    nlinarith only [he, hm]

end HighDimensionalNeumannPolya
