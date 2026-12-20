module

public import HighDimensionalNeumannPolya.ClippedRadialAngularMean
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
Smooth approximation of bounded scalar Lipschitz marks. Positive
normalized convolution preserves the original value bound and Lipschitz
constant and gives an explicit uniform approximation error.
-/

@[expose] public noncomputable section

open MeasureTheory Metric
open scoped NNReal Convolution

namespace HighDimensionalNeumannPolya

theorem smoothBoundedLipschitzApproximation {f : ℝ → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) {b δ : ℝ} (hb : ∀ x, |f x| ≤ b) (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧ LipschitzWith K g ∧
      (∀ x, |g x| ≤ b) ∧ (∀ x, |g x - f x| ≤ K * δ) := by
  let φ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let g : ℝ → ℝ := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have he (x : ℝ) : g x = ∫ t : ℝ, φ.normed volume t * f (x - t) := by
    change (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x = _
    rw [convolution_def]
    rfl
  have hi (x : ℝ) : Integrable (fun t : ℝ => φ.normed volume t * f (x - t)) := by
    apply φ.integrable_normed.mul_bdd
      ((hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun t => by
      change ‖f (x - t)‖ ≤ b
      rw [Real.norm_eq_abs]
      exact hb (x - t)
  have hbound (x : ℝ) : |g x| ≤ b := by
    rw [he]
    have h := norm_integral_le_integral_norm (μ := volume)
      (fun t : ℝ => φ.normed volume t * f (x - t))
    rw [Real.norm_eq_abs] at h
    apply h.trans
    calc
      _ ≤ ∫ t : ℝ, φ.normed volume t * b :=
        integral_mono (hi x).norm (φ.integrable_normed.mul_const b) (fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed t)]
          exact mul_le_mul_of_nonneg_left (hb _) (φ.nonneg_normed t))
      _ = b := by rw [integral_mul_const, φ.integral_normed, one_mul]
  have hlip : LipschitzWith K g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, he, he, ← integral_sub (hi x) (hi y)]
    have h := norm_integral_le_integral_norm (μ := volume)
      (fun t : ℝ => φ.normed volume t * f (x - t) - φ.normed volume t * f (y - t))
    rw [Real.norm_eq_abs] at h
    apply h.trans
    calc
      _ ≤ ∫ t : ℝ, φ.normed volume t * (K * |x - y|) :=
        integral_mono ((hi x).sub (hi y)).norm (φ.integrable_normed.mul_const _) (fun t => by
          simp only [Pi.sub_apply]
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (φ.nonneg_normed t)]
          apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
          simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using
            hf.dist_le_mul (x - t) (y - t))
      _ = K * |x - y| := by rw [integral_mul_const, φ.integral_normed, one_mul]
  refine ⟨g, ?_, hlip, hbound, ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) φ.contDiff_normed
        (hf.continuous.locallyIntegrable (μ := volume))
  · intro x
    have h := φ.dist_normed_convolution_le (μ := volume) hf.continuous.aestronglyMeasurable
      (x₀ := x) (ε := (K : ℝ) * δ) (by
        intro y hy
        exact (hf.dist_le_mul y x).trans
          (mul_le_mul_of_nonneg_left (show dist y x ≤ δ from hy.le) K.coe_nonneg))
    simpa only [Real.dist_eq] using h

end HighDimensionalNeumannPolya
