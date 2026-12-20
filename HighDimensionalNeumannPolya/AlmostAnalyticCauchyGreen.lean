module

public import HighDimensionalNeumannPolya.AlmostAnalyticExtension
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
Cauchy--Green for a smooth density extension times a holomorphic
function on a closed rectangle. The holomorphic factor cancels out of
the anti-holomorphic derivative, and all area integrability is proved
from continuity on that compact rectangle.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Topology ContDiff Interval

namespace HighDimensionalNeumannPolya

theorem continuous_antiHolomorphicDerivative {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) :
    Continuous (antiHolomorphicDerivative φ) :=
  (continuous_const.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).sub
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)

def realProductDerivative (φ L : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  φ z • (fderiv ℂ L z).restrictScalars ℝ + L z • fderiv ℝ φ z

theorem realProductDerivative_cancellation (φ L : ℂ → ℂ) (z : ℂ) :
    Complex.I * realProductDerivative φ L z 1 -
      realProductDerivative φ L z Complex.I = antiHolomorphicDerivative φ z * L z := by
  have hlin : fderiv ℂ L z Complex.I = Complex.I * fderiv ℂ L z 1 := by
    simpa only [smul_eq_mul, mul_one] using (fderiv ℂ L z).map_smul Complex.I 1
  simp only [realProductDerivative, add_apply, smul_apply, smul_eq_mul,
    antiHolomorphicDerivative]
  change Complex.I * (φ z * fderiv ℂ L z 1 + L z * fderiv ℝ φ z 1) -
    (φ z * fderiv ℂ L z Complex.I + L z * fderiv ℝ φ z Complex.I) = _
  rw [hlin]
  ring

theorem integral_boundary_rect_smooth_mul_holomorphic
    {φ L : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (z w : ℂ)
    (hL : ∀ x ∈ ([[z.re, w.re]] ×ℂ [[z.im, w.im]]), DifferentiableAt ℂ L x) :
    (∫ x : ℝ in z.re..w.re, φ (x + z.im * Complex.I) * L (x + z.im * Complex.I)) -
      (∫ x : ℝ in z.re..w.re, φ (x + w.im * Complex.I) * L (x + w.im * Complex.I)) +
      Complex.I * (∫ y : ℝ in z.im..w.im,
        φ (w.re + y * Complex.I) * L (w.re + y * Complex.I)) -
      Complex.I * (∫ y : ℝ in z.im..w.im,
        φ (z.re + y * Complex.I) * L (z.re + y * Complex.I)) =
      ∫ x : ℝ in z.re..w.re, ∫ y : ℝ in z.im..w.im,
        antiHolomorphicDerivative φ (x + y * Complex.I) * L (x + y * Complex.I) := by
  have hLc : ContinuousOn L ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) :=
    fun x hx => (hL x hx).continuousAt.continuousWithinAt
  have harea : IntegrableOn (fun x => antiHolomorphicDerivative φ x * L x)
      ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) :=
    ((continuous_antiHolomorphicDerivative hφ).continuousOn.mul hLc).integrableOn_compact
      (isCompact_uIcc.reProdIm isCompact_uIcc)
  have h := Complex.integral_boundary_rect_of_continuousOn_of_hasFDerivAt_real
    (fun x => φ x * L x) (realProductDerivative φ L) z w
    (hφ.continuous.continuousOn.mul hLc)
    (fun x hx => ((hφ.differentiable (by norm_num) x).hasFDerivAt).mul
      ((hL x (by
        exact ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩)).hasFDerivAt.restrictScalars ℝ))
    (by simpa only [smul_eq_mul, realProductDerivative_cancellation] using harea)
  simpa only [smul_eq_mul, realProductDerivative_cancellation] using h

theorem almostAnalyticExtension_cauchyGreen
    {f : ℝ → ℂ} {χ : ℝ → ℝ} {L : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hχ : ContDiff ℝ ∞ χ)
    (N : ℕ) (U : ℝ) (z w : ℂ)
    (hL : ∀ x ∈ ([[z.re, w.re]] ×ℂ [[z.im, w.im]]), DifferentiableAt ℂ L x) :
    (∫ x : ℝ in z.re..w.re,
      almostAnalyticExtension f χ N U (x + z.im * Complex.I) * L (x + z.im * Complex.I)) -
      (∫ x : ℝ in z.re..w.re,
        almostAnalyticExtension f χ N U (x + w.im * Complex.I) * L (x + w.im * Complex.I)) +
      Complex.I * (∫ y : ℝ in z.im..w.im,
        almostAnalyticExtension f χ N U (w.re + y * Complex.I) * L (w.re + y * Complex.I)) -
      Complex.I * (∫ y : ℝ in z.im..w.im,
        almostAnalyticExtension f χ N U (z.re + y * Complex.I) * L (z.re + y * Complex.I)) =
      ∫ x : ℝ in z.re..w.re, ∫ y : ℝ in z.im..w.im,
        ((χ ((x + y * Complex.I).im / U) : ℂ) *
            (Complex.I * (N.factorial : ℂ)⁻¹ * (Complex.I * (x + y * Complex.I).im) ^ N *
              iteratedDeriv (N + 1) f (x + y * Complex.I).re) -
          ((deriv χ ((x + y * Complex.I).im / U) / U : ℝ) : ℂ) *
            almostAnalyticTaylor f N (x + y * Complex.I)) * L (x + y * Complex.I) := by
  simpa only [almostAnalyticExtension_antiHolomorphicDerivative hf hχ] using
    integral_boundary_rect_smooth_mul_holomorphic
      (almostAnalyticExtension_contDiff hf hχ N U) z w hL

end HighDimensionalNeumannPolya
