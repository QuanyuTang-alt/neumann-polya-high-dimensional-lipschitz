module

public import HighDimensionalNeumannPolya.IndicatorSpectrum

/-!
The indicator-specific small-displacement second moment. All radii
refer to physical momentum `2π ξ`, and the constant is explicit and
independent of the domain and dimension.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def smallDisplacementProfile (q : ℝ) (ξ : Point d) : ℝ :=
  {v : Point d | momentumLength v ≤ q}.indicator (fun v => momentumLength v ^ 2) ξ

theorem measurable_smallDisplacementProfile (q : ℝ) :
    Measurable (smallDisplacementProfile (d := d) q) :=
  (continuous_momentumLength.pow 2).measurable.indicator
    (isClosed_le continuous_momentumLength continuous_const).measurableSet

theorem smallDisplacementProfile_nonneg (q : ℝ) (ξ : Point d) :
    0 ≤ smallDisplacementProfile q ξ := by
  unfold smallDisplacementProfile
  exact indicator_nonneg (fun _ _ => sq_nonneg _) _

theorem smallDisplacementProfile_le_sq (q : ℝ) (ξ : Point d) :
    smallDisplacementProfile q ξ ≤ q ^ 2 := by
  unfold smallDisplacementProfile
  by_cases h : momentumLength ξ ≤ q
  · rw [indicator_of_mem h]
    nlinarith only [h, momentumLength_nonneg ξ]
  · rw [indicator_of_notMem h]
    exact sq_nonneg _

def displacementTime (q : ℝ) : ℝ≥0 := ⟨1 / q ^ 2, by positivity⟩

theorem smallDisplacementProfile_le_heatDeficit {q : ℝ} (hq : 0 < q) (ξ : Point d) :
    smallDisplacementProfile q ξ ≤ 2 * q ^ 2 * (1 - heatSymbol (displacementTime q) ξ) := by
  by_cases h : momentumLength ξ ≤ q
  · rw [smallDisplacementProfile, indicator_of_mem h,
      heatSymbol_eq_momentumLength]
    let u : ℝ := (displacementTime q : ℝ) * momentumLength ξ ^ 2
    have hu : 0 ≤ u := mul_nonneg (displacementTime q).coe_nonneg (sq_nonneg _)
    have hu1 : u ≤ 1 := by
      change 1 / q ^ 2 * momentumLength ξ ^ 2 ≤ 1
      rw [one_div, inv_mul_eq_div]
      apply (div_le_one (sq_pos_of_pos hq)).mpr
      nlinarith only [h, momentumLength_nonneg ξ, hq]
    have hlow := mul_le_mul_of_nonneg_left
      (heatDeficit_lower_on_unitInterval hu hu1) (sq_nonneg q)
    have hid : q ^ 2 * u = momentumLength ξ ^ 2 := by
      change q ^ 2 * (1 / q ^ 2 * momentumLength ξ ^ 2) = _
      field_simp
    rw [hid] at hlow
    rw [neg_mul]
    change momentumLength ξ ^ 2 ≤ 2 * q ^ 2 * (1 - Real.exp (-u))
    nlinarith only [hlow]
  · rw [smallDisplacementProfile, indicator_of_notMem h]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (heatSymbol_le_one _ _))

theorem integrable_smallDisplacementProfile (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (q : ℝ) :
    Integrable (smallDisplacementProfile q) (indicatorSpectrum Ω hfinite) := by
  let := indicatorSpectrum_isProbability Ω hfinite hpos
  apply (integrable_const (q ^ 2)).mono'
  · exact (measurable_smallDisplacementProfile q).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (smallDisplacementProfile_nonneg q ξ)]
      exact smallDisplacementProfile_le_sq q ξ

theorem integrable_indicatorSpectrum_heatDeficit (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (s : ℝ≥0) :
    Integrable (fun ξ => 1 - heatSymbol s ξ) (indicatorSpectrum Ω hfinite) := by
  let := indicatorSpectrum_isProbability Ω hfinite hpos
  apply (integrable_const (1 : ℝ)).mono'
  · exact (continuous_const.sub (continuous_heatSymbol s)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (heatSymbol_le_one s ξ))]
      linarith only [heatSymbol_pos s ξ]

theorem smallDisplacementMoment_le_heatLoss (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {q : ℝ} (hq : 0 < q) :
    (∫ ξ, smallDisplacementProfile q ξ ∂indicatorSpectrum Ω hfinite) ≤
      2 * q ^ 2 * normalizedHeatLoss Ω hfinite (displacementTime q) := by
  have h := integral_mono (integrable_smallDisplacementProfile Ω hfinite hpos q)
    ((integrable_indicatorSpectrum_heatDeficit Ω hfinite hpos (displacementTime q)).const_mul
      (2 * q ^ 2)) (smallDisplacementProfile_le_heatDeficit hq)
  rw [integral_const_mul, integral_indicatorSpectrum_heatDeficit] at h
  exact h

theorem smallDisplacementMoment_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    (∫ ξ, smallDisplacementProfile q ξ ∂indicatorSpectrum Ω hfinite) ≤
      6 * q * normalizedHeatLoss Ω hfinite (1 / 4) := by
  have hsqrt : Real.sqrt (displacementTime q : ℝ) = 1 / q := by
    change Real.sqrt (1 / q ^ 2) = 1 / q
    rw [Real.sqrt_div (by positivity), Real.sqrt_one, Real.sqrt_sq hq.le]
  have hscale := normalizedHeatLoss_le_one_add_sqrt Ω hfinite (displacementTime q)
  rw [hsqrt] at hscale
  have hcoef : 2 * q ^ 2 * (1 + 2 * (1 / q)) ≤ 6 * q := by
    have he : 2 * q ^ 2 * (1 + 2 * (1 / q)) = 2 * q ^ 2 + 4 * q := by
      field_simp
      ring
    rw [he]
    nlinarith only [hq, hq1]
  calc
    _ ≤ 2 * q ^ 2 * normalizedHeatLoss Ω hfinite (displacementTime q) :=
      smallDisplacementMoment_le_heatLoss Ω hfinite hpos hq
    _ ≤ 2 * q ^ 2 * ((1 + 2 * (1 / q)) * normalizedHeatLoss Ω hfinite (1 / 4)) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = (2 * q ^ 2 * (1 + 2 * (1 / q))) * normalizedHeatLoss Ω hfinite (1 / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (normalizedHeatLoss_nonneg Ω hfinite (1 / 4))

end HighDimensionalNeumannPolya
