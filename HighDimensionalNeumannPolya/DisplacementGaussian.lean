module

public import HighDimensionalNeumannPolya.SupportedPolynomialOverlap
public import HighDimensionalNeumannPolya.MidpointHeat

/-!
Polynomial displacement integrals with an arbitrary positive Gaussian
exponent. All moments of positive even degree are bounded by the actual
indicator heat loss, with constants independent of dimension and domain.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def displacementGaussianConstant (a : ℝ) (n : ℕ) : ℝ :=
  max 1 ((n.factorial : ℝ) / a ^ n)

theorem displacementGaussianConstant_pos (a : ℝ) (n : ℕ) :
    0 < displacementGaussianConstant a n :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem momentum_pow_scaledGaussian_le_constant {a : ℝ} (ha : 0 < a)
    (n : ℕ) (v : Point d) :
    momentumLength v ^ (2 * n) * Real.exp (-a * momentumLength v ^ 2) ≤
      displacementGaussianConstant a n := by
  have h := mul_le_mul_of_nonneg_right
    (polynomial_le_scaled_exp n ha (sq_nonneg (momentumLength v))) (Real.exp_pos
      (-a * momentumLength v ^ 2)).le
  rw [mul_assoc, ← Real.exp_add,
    show a * momentumLength v ^ 2 + -a * momentumLength v ^ 2 = 0 by ring,
    Real.exp_zero, mul_one] at h
  rw [pow_mul]
  exact h.trans (le_max_right _ _)

theorem momentum_pow_scaledGaussian_le_split {a : ℝ} (ha : 0 < a)
    {n : ℕ} (hn : 1 ≤ n) (v : Point d) :
    momentumLength v ^ (2 * n) * Real.exp (-a * momentumLength v ^ 2) ≤
      displacementGaussianConstant a n *
        (smallDisplacementProfile 1 v + spectrumTailProfile 1 v) := by
  by_cases hv : momentumLength v ≤ 1
  · rw [smallDisplacementProfile, indicator_of_mem hv, spectrumTailProfile,
      indicator_of_notMem (not_lt.mpr hv), add_zero]
    have hz1 : momentumLength v ^ 2 ≤ 1 := by
      nlinarith only [momentumLength_nonneg v, hv]
    have hp : momentumLength v ^ (2 * n) ≤ momentumLength v ^ 2 := by
      rw [pow_mul]
      simpa only [pow_one] using pow_le_pow_of_le_one (sq_nonneg (momentumLength v)) hz1 hn
    have he : Real.exp (-a * momentumLength v ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))
    exact (mul_le_of_le_one_right (pow_nonneg (momentumLength_nonneg v) _) he).trans
      (hp.trans (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)))
  · have hv' : 1 < momentumLength v := lt_of_not_ge hv
    rw [smallDisplacementProfile, indicator_of_notMem hv, spectrumTailProfile,
      indicator_of_mem hv', zero_add, mul_one]
    exact momentum_pow_scaledGaussian_le_constant ha n v

theorem integrable_momentum_pow_scaledGaussian (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun v => momentumLength v ^ (2 * n) * Real.exp (-a * momentumLength v ^ 2))
      (indicatorSpectrum Ω hfinite) := by
  let := indicatorSpectrum_isProbability Ω hfinite hpos
  apply (integrable_const (displacementGaussianConstant a n)).mono'
  · exact ((continuous_momentumLength.pow (2 * n)).mul
      ((continuous_const.mul (continuous_momentumLength.pow 2)).rexp)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (pow_nonneg (momentumLength_nonneg v) _) (Real.exp_pos _).le)]
      exact momentum_pow_scaledGaussian_le_constant ha n v

def displacementGaussianHeatConstant (a : ℝ) (n : ℕ) : ℝ :=
  displacementGaussianConstant a n * (6 + 1 / tailHeatDeficit 1)

theorem displacementGaussianHeatConstant_pos (a : ℝ) (n : ℕ) :
    0 < displacementGaussianHeatConstant a n := by
  unfold displacementGaussianHeatConstant
  have hg := displacementGaussianConstant_pos a n
  have ht := tailHeatDeficit_pos (by norm_num : (0 : ℝ) < 1)
  positivity

theorem integral_momentum_pow_scaledGaussian_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {a : ℝ} (ha : 0 < a)
    {n : ℕ} (hn : 1 ≤ n) :
    (∫ v, momentumLength v ^ (2 * n) * Real.exp (-a * momentumLength v ^ 2)
      ∂indicatorSpectrum Ω hfinite) ≤
        displacementGaussianHeatConstant a n * normalizedHeatLoss Ω hfinite (1 / 4) := by
  have hi := integral_mono (integrable_momentum_pow_scaledGaussian Ω hfinite hpos ha n)
    (((integrable_smallDisplacementProfile Ω hfinite hpos 1).add
      (integrable_spectrumTailProfile Ω hfinite hpos 1)).const_mul
        (displacementGaussianConstant a n)) (momentum_pow_scaledGaussian_le_split ha hn)
  rw [integral_const_mul] at hi
  simp only [Pi.add_apply] at hi
  rw [integral_add
    (integrable_smallDisplacementProfile Ω hfinite hpos 1)
    (integrable_spectrumTailProfile Ω hfinite hpos 1)] at hi
  have hs := smallDisplacementMoment_le Ω hfinite hpos
    (by norm_num : (0 : ℝ) < 1) (le_refl (1 : ℝ))
  have ht := integral_spectrumTailProfile_le Ω hfinite hpos
    (by norm_num : (0 : ℝ) < 1)
  norm_num only [mul_one] at hs
  exact (hi.trans (mul_le_mul_of_nonneg_left (add_le_add hs ht)
    (displacementGaussianConstant_pos a n).le)).trans_eq (by
      unfold displacementGaussianHeatConstant
      ring)

end HighDimensionalNeumannPolya
