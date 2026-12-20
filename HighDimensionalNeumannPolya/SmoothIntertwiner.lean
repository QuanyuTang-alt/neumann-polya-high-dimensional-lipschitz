module

public import HighDimensionalNeumannPolya.FourierIntertwiner
public import HighDimensionalNeumannPolya.SmoothTestFunctionalCalculus

/-!
Actual smooth functional calculus for tests with compactly supported
derivative. The first Fourier representation requires only `f 0 = 0`;
the test may be constant at infinity. The comparison constant is the
L¹ norm of the angular Fourier transform of the derivative.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff

namespace HighDimensionalNeumannPolya

def smoothFirstFourierWeight {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) : ℝ → ℂ :=
  angularFourierWeight (smoothTestDerivative hf hcomp)

theorem smoothFirstFourierWeight_integrable {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) :
    Integrable (smoothFirstFourierWeight hf hcomp) :=
  angularFourierWeight_integrable _

theorem smoothFirstFourierWeight_continuous {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) :
    Continuous (smoothFirstFourierWeight hf hcomp) :=
  angularFourierWeight_continuous _

theorem smoothFirstFourierWeight_norm_integral {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) :
    (∫ u : ℝ, ‖smoothFirstFourierWeight hf hcomp u‖) =
      (2 * Real.pi)⁻¹ * (∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖) :=
  angularFourierWeight_norm_integral _

theorem scalarFourierFirst_smooth_primitive {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0) (x : ℝ) :
    scalarFourierFirst (smoothFirstFourierWeight hf hcomp) (x : ℂ) = f x := by
  rw [smoothFirstFourierWeight, scalarFourierFirst_angular]
  change (∫ r in (0 : ℝ)..1, deriv f (r * x) * (x : ℂ)) = f x
  rw [scalar_first_integral_of_hasDerivAt
    (fun y => (contDiff_infty_iff_deriv.mp hf).1.differentiableAt.hasDerivAt)
    (contDiff_infty_iff_deriv.mp hf).2.continuous, hf₀, sub_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem operatorFourierFirst_eq_smooth_primitive {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    operatorFourierFirst (smoothFirstFourierWeight hf hcomp) A =
      cfc (fun z : ℂ => f z.re) A := by
  rw [operatorFourierFirst_eq_cfc (smoothFirstFourierWeight_integrable hf hcomp)
    (smoothFirstFourierWeight_continuous hf hcomp) hA]
  apply cfc_congr
  intro z hz
  have he : (z.re : ℂ) = z :=
    Complex.ext (by simp) (by simp [hA.im_eq_zero_of_mem_spectrum hz])
  rw [← he]
  exact scalarFourierFirst_smooth_primitive hf hcomp hf₀ z.re

theorem smoothCfc_intertwiner_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : H →L[ℂ] H) (hC : IsHilbertSchmidt (A * J - J * B)) :
    IsHilbertSchmidt (cfc (fun z : ℂ => f z.re) A * J -
      J * cfc (fun z : ℂ => f z.re) B) ∧
      hilbertSchmidtNorm (cfc (fun z : ℂ => f z.re) A * J -
        J * cfc (fun z : ℂ => f z.re) B) ≤
          ((2 * Real.pi)⁻¹ * (∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖)) *
            hilbertSchmidtNorm (A * J - J * B) := by
  have h := operatorFourierFirst_intertwiner_control
    (smoothFirstFourierWeight_integrable hf hcomp) hA hB J hC
  rwa [operatorFourierFirst_eq_smooth_primitive hf hcomp hf₀ hA,
    operatorFourierFirst_eq_smooth_primitive hf hcomp hf₀ hB,
    smoothFirstFourierWeight_norm_integral] at h

theorem smoothCfc_projection_control {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0)
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (P : H →L[ℂ] H)
    (hC : IsHilbertSchmidt (A * P - P * B))
    (hO : IsHilbertSchmidt (A * (1 - P)))
    (hP : IsHilbertSchmidt (B * P - P * B)) :
    IsHilbertSchmidt (cfc (fun z : ℂ => f z.re) A -
      cfc (fun z : ℂ => f z.re) B * P) ∧
      hilbertSchmidtNorm (cfc (fun z : ℂ => f z.re) A -
        cfc (fun z : ℂ => f z.re) B * P) ≤
          ((2 * Real.pi)⁻¹ * (∫ u : ℝ, ‖angularFourierTransform (deriv f) u‖)) *
            (hilbertSchmidtNorm (A * P - P * B) + hilbertSchmidtNorm (A * (1 - P)) +
              hilbertSchmidtNorm (B * P - P * B)) := by
  have h := operatorFourierFirst_projection_control
    (smoothFirstFourierWeight_integrable hf hcomp) hA hB P hC hO hP
  rwa [operatorFourierFirst_eq_smooth_primitive hf hcomp hf₀ hA,
    operatorFourierFirst_eq_smooth_primitive hf hcomp hf₀ hB,
    smoothFirstFourierWeight_norm_integral] at h

end HighDimensionalNeumannPolya
