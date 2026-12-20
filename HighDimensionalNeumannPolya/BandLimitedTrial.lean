module

public import HighDimensionalNeumannPolya.SmoothTrial
public import HighDimensionalNeumannPolya.Heat
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
Actual band-limited inverse Fourier trial functions and their restrictions
to finite-volume open sets. The frequency variable here uses mathlib's
`2π` Fourier convention. The manuscript's momentum is therefore `2π ξ`.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped FourierTransform ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya.ComplexNeumann

open NeumannProduct (Point)

variable {d : ℕ}

/-- Essential frequency support in a fixed closed ball. -/
def HasFrequencySupport (R : ℝ≥0) (f : FreeL2 d) : Prop :=
  ∀ᵐ ξ ∂volume, (R : ℝ) < ‖ξ‖ → f ξ = 0

theorem frequency_integrable {R : ℝ≥0} {f : FreeL2 d}
    (hf : HasFrequencySupport R f) : Integrable (f : Point d → ℂ) := by
  have hi : IntegrableOn (f : Point d → ℂ) (Metric.closedBall 0 (R : ℝ)) :=
    ((Lp.memLp f).locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall 0 R)
  have he : (Metric.closedBall 0 (R : ℝ)).indicator (f : Point d → ℂ) =ᵐ[volume] f := by
    filter_upwards [hf] with ξ hξ
    by_cases h : ξ ∈ Metric.closedBall 0 (R : ℝ)
    · simp [h]
    · have hn : (R : ℝ) < ‖ξ‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using h
      simp [h, hξ hn]
  exact (integrable_indicator_iff measurableSet_closedBall).mpr hi |>.congr he

theorem frequency_moment_integrable {R : ℝ≥0} {f : FreeL2 d}
    (hf : HasFrequencySupport R f) (n : ℕ) :
    Integrable (fun ξ : Point d => ‖ξ‖ ^ n * ‖f ξ‖) := by
  have hi := (frequency_integrable hf).norm.const_mul ((R : ℝ) ^ n)
  apply hi.mono'
    ((continuous_norm.pow n).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).norm)
  filter_upwards [hf] with ξ hξ
  change |‖ξ‖ ^ n * ‖f ξ‖| ≤ _
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg ξ) n) (norm_nonneg (f ξ)))]
  by_cases h : (R : ℝ) < ‖ξ‖
  · simp [hξ h]
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt h) n) (norm_nonneg _)

theorem contDiff_inverseFourier {R : ℝ≥0} {f : FreeL2 d}
    (hf : HasFrequencySupport R f) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (𝓕⁻ (f : Point d → ℂ)) := by
  have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (𝓕 (f : Point d → ℂ)) :=
    Real.contDiff_fourier (fun n _ => frequency_moment_integrable hf n)
  have he : 𝓕⁻ (f : Point d → ℂ) = (fun x => 𝓕 (f : Point d → ℂ) (-x)) :=
    funext (Real.fourierInv_eq_fourier_neg _)
  rw [he]
  exact h.comp contDiff_id.neg

theorem norm_inverseFourier_le {R : ℝ≥0} {f : FreeL2 d}
    (_hf : HasFrequencySupport R f) (x : Point d) :
    ‖𝓕⁻ (f : Point d → ℂ) x‖ ≤ ∫ ξ, ‖f ξ‖ := by
  rw [Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ _

/-- The bilinear form giving inverse Fourier differentiation. -/
def inverseFourierBilinear (d : ℕ) : Point d →L[ℝ] Point d →L[ℝ] ℝ :=
  -(innerSL ℝ)

theorem hasFDerivAt_inverseFourier {R : ℝ≥0} {f : FreeL2 d}
    (hf : HasFrequencySupport R f) (x : Point d) :
    HasFDerivAt (𝓕⁻ (f : Point d → ℂ))
      (VectorFourier.fourierIntegral Real.fourierChar volume
        (inverseFourierBilinear d).toLinearMap₁₂
        (VectorFourier.fourierSMulRight (inverseFourierBilinear d)
          (f : Point d → ℂ)) x) x := by
  have hm : Integrable (fun ξ : Point d => ‖ξ‖ * ‖f ξ‖) := by
    simpa only [pow_one] using frequency_moment_integrable hf 1
  exact VectorFourier.hasFDerivAt_fourierIntegral (inverseFourierBilinear d)
    (frequency_integrable hf) hm x

def inverseFourierDerivativeBound (f : FreeL2 d) : ℝ :=
  2 * Real.pi * ‖inverseFourierBilinear d‖ * ∫ ξ, ‖ξ‖ * ‖f ξ‖

theorem norm_fderiv_inverseFourier_le {R : ℝ≥0} {f : FreeL2 d}
    (hf : HasFrequencySupport R f) (x : Point d) :
    ‖fderiv ℝ (𝓕⁻ (f : Point d → ℂ)) x‖ ≤ inverseFourierDerivativeBound f := by
  rw [(hasFDerivAt_inverseFourier hf x).fderiv]
  have hm : Integrable (fun ξ : Point d => ‖ξ‖ * ‖f ξ‖) := by
    simpa only [pow_one] using frequency_moment_integrable hf 1
  change ‖∫ ξ, Real.fourierChar (-(inverseFourierBilinear d) ξ x) •
      VectorFourier.fourierSMulRight (inverseFourierBilinear d)
        (f : Point d → ℂ) ξ‖ ≤ _
  calc
    _ ≤ ∫ ξ, (2 * Real.pi * ‖inverseFourierBilinear d‖) * (‖ξ‖ * ‖f ξ‖) := by
      apply norm_integral_le_of_norm_le
        (hm.const_mul (2 * Real.pi * ‖inverseFourierBilinear d‖))
      apply Filter.Eventually.of_forall
      intro ξ
      change ‖((Real.fourierChar (-(inverseFourierBilinear d) ξ x) : Circle) : ℂ) •
        VectorFourier.fourierSMulRight (inverseFourierBilinear d)
          (f : Point d → ℂ) ξ‖ ≤ _
      rw [norm_smul, Circle.norm_coe, one_mul]
      exact (VectorFourier.norm_fourierSMulRight_le
        (inverseFourierBilinear d) (f : Point d → ℂ) ξ).trans_eq (by ring)
    _ = inverseFourierDerivativeBound f := by
      rw [integral_const_mul]
      rfl

theorem norm_coordinateDeriv_inverseFourier_le {R : ℝ≥0} {f : FreeL2 d}
    (hf : HasFrequencySupport R f) (i : Fin d) (x : Point d) :
    ‖coordinateDeriv (𝓕⁻ (f : Point d → ℂ)) i x‖ ≤
      inverseFourierDerivativeBound f := by
  have hn : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  exact ((fderiv ℝ (𝓕⁻ (f : Point d → ℂ)) x).le_opNorm _).trans
    (by rw [hn, mul_one]; exact norm_fderiv_inverseFourier_le hf x)

/-- A genuine inverse Fourier function restricted to the weak Neumann form
domain. All square-integrability conditions follow from finite volume. -/
def frequencyTrial (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) : Sobolev Ω :=
  ofSmooth ((contDiff_inverseFourier hf).of_le (by simp))
    (smooth_memLp_of_bound Ω hfinite (contDiff_inverseFourier hf).continuous
      (∫ ξ, ‖f ξ‖) (norm_inverseFourier_le hf))
    (fun i => smooth_memLp_of_bound Ω hfinite
      (continuous_coordinateDeriv ((contDiff_inverseFourier hf).of_le (by simp)) i)
      (inverseFourierDerivativeBound f) (norm_coordinateDeriv_inverseFourier_le hf i))

theorem frequencyTrial_value_coeFn (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) :
    value Ω (frequencyTrial Ω hfinite f hf) =ᵐ[volume.restrict (Ω : Set (Point d))]
      𝓕⁻ (f : Point d → ℂ) :=
  (smooth_memLp_of_bound Ω hfinite (contDiff_inverseFourier hf).continuous
    (∫ ξ, ‖f ξ‖) (norm_inverseFourier_le hf)).coeFn_toLp

theorem frequencyTrial_gradient_coeFn (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) {R : ℝ≥0}
    (f : FreeL2 d) (hf : HasFrequencySupport R f) (i : Fin d) :
    gradient Ω (frequencyTrial Ω hfinite f hf) i =ᵐ[volume.restrict (Ω : Set (Point d))]
      coordinateDeriv (𝓕⁻ (f : Point d → ℂ)) i :=
  (smooth_memLp_of_bound Ω hfinite
    (continuous_coordinateDeriv ((contDiff_inverseFourier hf).of_le (by simp)) i)
    (inverseFourierDerivativeBound f) (norm_coordinateDeriv_inverseFourier_le hf i)).coeFn_toLp

end HighDimensionalNeumannPolya.ComplexNeumann
