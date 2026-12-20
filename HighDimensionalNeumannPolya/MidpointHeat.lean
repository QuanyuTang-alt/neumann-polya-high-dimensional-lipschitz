module

public import HighDimensionalNeumannPolya.MidpointOverlap
public import HighDimensionalNeumannPolya.SpectrumTail

/-!
Polynomial momentum weights in the midpoint Gaussian are controlled
by the actual indicator heat deficit. Constants depend only on the
polynomial degree, not on the dimension or the domain.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def midpointGaussianConstant (n : ℕ) : ℝ :=
  max 1 ((4 : ℝ) ^ n * polynomialExpConstant n)

theorem midpointGaussianConstant_pos (n : ℕ) :
    0 < midpointGaussianConstant n :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem momentum_pow_gaussian_le_constant (n : ℕ) (v : Point d) :
    momentumLength v ^ (2 * n) * Real.exp (-momentumLength v ^ 2 / 8) ≤
      midpointGaussianConstant n := by
  let z := momentumLength v ^ 2 / 4
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hpoly := polynomial_exp_le n hz
  have hpow : z ^ n ≤ (1 + z) ^ n :=
    pow_le_pow_left₀ hz (by linarith only [hz]) n
  have hexp : Real.exp (-z / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [hz])
  calc
    _ = (4 : ℝ) ^ n * (z ^ n * Real.exp (-z / 2)) := by
      rw [show -momentumLength v ^ 2 / 8 = -z / 2 by dsimp [z]; ring]
      rw [show momentumLength v ^ (2 * n) = (4 * z) ^ n by
        rw [pow_mul]; congr 1; dsimp [z]; ring]
      rw [mul_pow]
      ring
    _ ≤ (4 : ℝ) ^ n * ((1 + z) ^ n * Real.exp (-z / 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (by positivity)
    _ ≤ (4 : ℝ) ^ n * (polynomialExpConstant n * Real.exp (-z / 4)) :=
      mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ ≤ (4 : ℝ) ^ n * polynomialExpConstant n := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_of_le_one_right (polynomialExpConstant_pos n).le hexp
    _ ≤ _ := le_max_right _ _

theorem momentum_pow_gaussian_le_split {n : ℕ} (hn : 1 ≤ n) (v : Point d) :
    momentumLength v ^ (2 * n) * Real.exp (-momentumLength v ^ 2 / 8) ≤
      midpointGaussianConstant n *
        (smallDisplacementProfile 1 v + spectrumTailProfile 1 v) := by
  by_cases hv : momentumLength v ≤ 1
  · rw [smallDisplacementProfile, indicator_of_mem hv, spectrumTailProfile,
      indicator_of_notMem (not_lt.mpr hv), add_zero]
    have hz1 : momentumLength v ^ 2 ≤ 1 := by
      nlinarith only [momentumLength_nonneg v, hv]
    have hp : momentumLength v ^ (2 * n) ≤ momentumLength v ^ 2 := by
      rw [pow_mul]
      simpa only [pow_one] using pow_le_pow_of_le_one (sq_nonneg (momentumLength v)) hz1 hn
    have he : Real.exp (-momentumLength v ^ 2 / 8) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg (momentumLength v)])
    exact (mul_le_of_le_one_right (pow_nonneg (momentumLength_nonneg v) _) he).trans
      (hp.trans (le_mul_of_one_le_left (sq_nonneg _) (le_max_left _ _)))
  · have hv' : 1 < momentumLength v := lt_of_not_ge hv
    rw [smallDisplacementProfile, indicator_of_notMem hv, spectrumTailProfile,
      indicator_of_mem hv', zero_add, mul_one]
    exact momentum_pow_gaussian_le_constant n v

theorem integrable_momentum_pow_gaussian (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) (n : ℕ) :
    Integrable (fun v => momentumLength v ^ (2 * n) *
      Real.exp (-momentumLength v ^ 2 / 8)) (indicatorSpectrum Ω hfinite) := by
  let := indicatorSpectrum_isProbability Ω hfinite hpos
  apply (integrable_const (midpointGaussianConstant n)).mono'
  · exact ((continuous_momentumLength.pow (2 * n)).mul
      (((continuous_momentumLength.pow 2).neg.div_const 8).rexp)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (pow_nonneg (momentumLength_nonneg v) _) (Real.exp_pos _).le)]
      exact momentum_pow_gaussian_le_constant n v

def midpointHeatConstant (n : ℕ) : ℝ :=
  midpointGaussianConstant n * (6 + 1 / tailHeatDeficit 1)

theorem midpointHeatConstant_pos (n : ℕ) : 0 < midpointHeatConstant n := by
  unfold midpointHeatConstant
  have hg := midpointGaussianConstant_pos n
  have ht := tailHeatDeficit_pos (by norm_num : (0 : ℝ) < 1)
  positivity

theorem integral_momentum_pow_gaussian_heat_le (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hpos : 0 < volume (Ω : Set (Point d))) {n : ℕ} (hn : 1 ≤ n) :
    (∫ v, momentumLength v ^ (2 * n) * Real.exp (-momentumLength v ^ 2 / 8)
      ∂indicatorSpectrum Ω hfinite) ≤
        midpointHeatConstant n * normalizedHeatLoss Ω hfinite (1 / 4) := by
  have hi := integral_mono (integrable_momentum_pow_gaussian Ω hfinite hpos n)
    (((integrable_smallDisplacementProfile Ω hfinite hpos 1).add
      (integrable_spectrumTailProfile Ω hfinite hpos 1)).const_mul
        (midpointGaussianConstant n)) (momentum_pow_gaussian_le_split hn)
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
    (midpointGaussianConstant_pos n).le)).trans_eq (by
      unfold midpointHeatConstant
      ring)

end HighDimensionalNeumannPolya
