module

public import HighDimensionalNeumannPolya.SmallDisplacement

/-!
The mass outside a fixed physical momentum ball is controlled by the
actual indicator heat loss. No boundary or boundedness assumption is
used.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def tailHeatDeficit (q : ℝ) : ℝ := 1 - Real.exp (-q ^ 2 / 4)

theorem tailHeatDeficit_pos {q : ℝ} (hq : 0 < q) : 0 < tailHeatDeficit q := by
  unfold tailHeatDeficit
  apply sub_pos.mpr
  apply Real.exp_lt_one_iff.mpr
  nlinarith only [sq_pos_of_pos hq]

def spectrumTailProfile (q : ℝ) : Point d → ℝ :=
  {v : Point d | q < momentumLength v}.indicator (fun _ => 1)

theorem measurable_spectrumTailProfile (q : ℝ) :
    Measurable (spectrumTailProfile (d := d) q) :=
  measurable_const.indicator (isOpen_lt continuous_const continuous_momentumLength).measurableSet

theorem spectrumTailProfile_nonneg (q : ℝ) (v : Point d) :
    0 ≤ spectrumTailProfile q v := by
  apply indicator_nonneg
  exact fun _ _ => zero_le_one

theorem spectrumTailProfile_le_one (q : ℝ) (v : Point d) :
    spectrumTailProfile q v ≤ 1 := by
  by_cases hv : q < momentumLength v
  · rw [spectrumTailProfile, indicator_of_mem hv]
  · rw [spectrumTailProfile, indicator_of_notMem hv]
    exact zero_le_one

theorem tailHeatDeficit_mul_profile_le {q : ℝ} (hq : 0 < q) (v : Point d) :
    tailHeatDeficit q * spectrumTailProfile q v ≤ 1 - heatSymbol (1 / 4) v := by
  by_cases hv : q < momentumLength v
  · rw [spectrumTailProfile, indicator_of_mem hv, mul_one,
      tailHeatDeficit, heatSymbol_eq_momentumLength]
    have hsq : q ^ 2 ≤ momentumLength v ^ 2 := by
      nlinarith only [hq, hv, momentumLength_nonneg v]
    have he : Real.exp (-((1 / 4 : ℝ≥0) : ℝ) * momentumLength v ^ 2) ≤
        Real.exp (-q ^ 2 / 4) := by
      apply Real.exp_le_exp.mpr
      norm_num
      linarith only [hsq]
    linarith only [he]
  · rw [spectrumTailProfile, indicator_of_notMem hv, mul_zero]
    exact sub_nonneg.mpr (heatSymbol_le_one _ _)

theorem integrable_spectrumTailProfile (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (q : ℝ) :
    Integrable (spectrumTailProfile q) (indicatorSpectrum Ω hfinite) := by
  let := indicatorSpectrum_isProbability Ω hfinite hpos
  apply (integrable_const (1 : ℝ)).mono'
  · exact (measurable_spectrumTailProfile q).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (spectrumTailProfile_nonneg q v)]
      exact spectrumTailProfile_le_one q v

theorem integral_spectrumTailProfile_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {q : ℝ} (hq : 0 < q) :
    (∫ v, spectrumTailProfile q v ∂indicatorSpectrum Ω hfinite) ≤
      normalizedHeatLoss Ω hfinite (1 / 4) / tailHeatDeficit q := by
  have h := integral_mono
    ((integrable_spectrumTailProfile Ω hfinite hpos q).const_mul (tailHeatDeficit q))
    (integrable_indicatorSpectrum_heatDeficit Ω hfinite hpos (1 / 4))
    (tailHeatDeficit_mul_profile_le hq)
  rw [integral_const_mul, integral_indicatorSpectrum_heatDeficit] at h
  exact (le_div_iff₀ (tailHeatDeficit_pos hq)).mpr ((mul_comm _ _).le.trans h)

theorem indicatorSpectrum_tailMass_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {q : ℝ} (hq : 0 < q) :
    (indicatorSpectrum Ω hfinite).real {v | q < momentumLength v} ≤
      normalizedHeatLoss Ω hfinite (1 / 4) / tailHeatDeficit q := by
  have h := integral_spectrumTailProfile_le Ω hfinite hpos hq
  rw [spectrumTailProfile] at h
  change (∫ v, {v : Point d | q < momentumLength v}.indicator (1 : Point d → ℝ) v
      ∂indicatorSpectrum Ω hfinite) ≤ _ at h
  rw [integral_indicator_one
    (isOpen_lt continuous_const continuous_momentumLength).measurableSet] at h
  exact h

end HighDimensionalNeumannPolya
