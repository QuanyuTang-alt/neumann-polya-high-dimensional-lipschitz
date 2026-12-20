module

public import HighDimensionalNeumannPolya.ScalarTestIdentification

/-!
Fourier identification for smooth tests with compactly supported
derivative. The test itself may be constant and nonzero at infinity,
as in the manuscript. No Fourier-representation hypothesis is assumed.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff

namespace HighDimensionalNeumannPolya

theorem scalar_scaled_hasDerivAt {f g : ℝ → ℂ}
    (hf : ∀ y, HasDerivAt f (g y) y) (x r : ℝ) :
    HasDerivAt (fun s : ℝ => f (s * x)) (g (r * x) * (x : ℂ)) r := by
  convert (hf (r * x)).scomp r ((hasDerivAt_id r).mul_const x) using 1 <;> try rfl
  simp only [mul_one, Complex.real_smul, mul_comm]

theorem scalar_first_integral_of_hasDerivAt {f g : ℝ → ℂ}
    (hf : ∀ y, HasDerivAt f (g y) y) (hg : Continuous g) (x : ℝ) :
    (∫ r in (0 : ℝ)..1, g (r * x) * (x : ℂ)) = f x - f 0 := by
  have hc : Continuous (fun r : ℝ => g (r * x) * (x : ℂ)) :=
    (hg.comp (continuous_id.mul continuous_const)).mul continuous_const
  simpa only [zero_mul, one_mul] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => scalar_scaled_hasDerivAt hf x r) (hc.intervalIntegrable 0 1)

theorem schwartz_weighted_integrand_hasDerivAt (g : SchwartzMap ℝ ℂ) (x r : ℝ) :
    HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ) * (g (s * x) * (x : ℂ)))
      (-(g (r * x) * (x : ℂ)) +
        ((1 - r : ℝ) : ℂ) * (schwartzFirstDerivative g (r * x) * (x : ℂ) ^ 2)) r := by
  have h₁ := ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).ofReal_comp
  have h₂ := (schwartz_scaled_hasDerivAt g x r).mul_const (x : ℂ)
  convert h₁.mul h₂ using 1 <;> try rfl
  simp only [Pi.sub_apply, id_eq, zero_sub, Complex.ofReal_neg, Complex.ofReal_one,
    neg_one_mul]
  ring

theorem scalar_second_integral_of_hasDerivAt {f : ℝ → ℂ}
    (g : SchwartzMap ℝ ℂ) (hf : ∀ y, HasDerivAt f (g y) y) (x : ℝ) :
    (∫ r in (0 : ℝ)..1, ((1 - r : ℝ) : ℂ) •
      (schwartzFirstDerivative g (r * x) * (x : ℂ) ^ 2)) =
      f x - f 0 - g 0 * (x : ℂ) := by
  have hc₁ : Continuous (fun r : ℝ => g (r * x) * (x : ℂ)) :=
    (g.continuous.comp (continuous_id.mul continuous_const)).mul continuous_const
  have hc₂ : Continuous (fun r : ℝ => ((1 - r : ℝ) : ℂ) *
      (schwartzFirstDerivative g (r * x) * (x : ℂ) ^ 2)) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      (((schwartzFirstDerivative g).continuous.comp
        (continuous_id.mul continuous_const)).mul continuous_const)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => schwartz_weighted_integrand_hasDerivAt g x r)
    ((hc₁.neg.add hc₂).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add
      (f := fun r : ℝ => -(g (r * x) * (x : ℂ)))
      (g := fun r : ℝ => ((1 - r : ℝ) : ℂ) *
        (schwartzFirstDerivative g (r * x) * (x : ℂ) ^ 2))
      (hc₁.neg.intervalIntegrable 0 1) (hc₂.intervalIntegrable 0 1),
    intervalIntegral.integral_neg (f := fun r : ℝ => g (r * x) * (x : ℂ)),
    scalar_first_integral_of_hasDerivAt hf g.continuous] at hi
  simp only [sub_self, Complex.ofReal_zero, zero_mul, one_mul, sub_zero,
    Complex.ofReal_one, zero_sub] at hi
  simp only [smul_eq_mul]
  linear_combination hi

def smoothTestDerivative {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) : SchwartzMap ℝ ℂ :=
  hcomp.toSchwartzMap (contDiff_infty_iff_deriv.mp hf).2

def smoothTestFourierWeight {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) : ℝ → ℂ :=
  angularFourierWeight (schwartzFirstDerivative (smoothTestDerivative hf hcomp))

theorem smoothTestFourierWeight_integrable {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) :
    Integrable (smoothTestFourierWeight hf hcomp) :=
  angularFourierWeight_integrable _

theorem smoothTestFourierWeight_continuous {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) :
    Continuous (smoothTestFourierWeight hf hcomp) :=
  angularFourierWeight_continuous _

theorem smoothTestFourierWeight_eq {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) (u : ℝ) :
    smoothTestFourierWeight hf hcomp u =
      (2 * Real.pi)⁻¹ • angularFourierTransform (deriv (deriv f)) u :=
  angularFourierWeight_eq _ u

theorem smoothTestFourierWeight_norm_integral {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) :
    (∫ u : ℝ, ‖smoothTestFourierWeight hf hcomp u‖) =
      (2 * Real.pi)⁻¹ * (∫ u : ℝ, ‖angularFourierTransform (deriv (deriv f)) u‖) :=
  angularFourierWeight_norm_integral _

theorem scalarFourierFirst_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0) (x : ℝ) :
    scalarFourierFirst (smoothTestFourierWeight hf hcomp) (x : ℂ) = deriv f x := by
  rw [smoothTestFourierWeight, scalarFourierFirst_angular,
    schwartz_first_integral]
  change deriv f x - deriv f 0 = deriv f x
  rw [hf', sub_zero]

theorem scalarFourierTest_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0) (x : ℝ) :
    scalarFourierTest (smoothTestFourierWeight hf hcomp) (x : ℂ) = f x := by
  rw [smoothTestFourierWeight, scalarFourierTest_angular,
    scalar_second_integral_of_hasDerivAt (smoothTestDerivative hf hcomp)
      (fun y => (contDiff_infty_iff_deriv.mp hf).1.differentiableAt.hasDerivAt)]
  change f x - f 0 - deriv f 0 * (x : ℂ) = f x
  rw [hf₀, hf', sub_zero, zero_mul, sub_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cfc_scalarFourierTest_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    cfc (scalarFourierTest (smoothTestFourierWeight hf hcomp)) A =
      cfc (fun z : ℂ => f z.re) A := by
  apply cfc_congr
  intro z hz
  have he : (z.re : ℂ) = z :=
    Complex.ext (by simp) (by simp [hA.im_eq_zero_of_mem_spectrum hz])
  rw [← he]
  exact scalarFourierTest_smooth hf hcomp hf₀ hf' z.re

theorem cfc_scalarFourierFirst_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    cfc (scalarFourierFirst (smoothTestFourierWeight hf hcomp)) A =
      cfc (fun z : ℂ => deriv f z.re) A := by
  apply cfc_congr
  intro z hz
  have he : (z.re : ℂ) = z :=
    Complex.ext (by simp) (by simp [hA.im_eq_zero_of_mem_spectrum hz])
  rw [← he]
  exact scalarFourierFirst_smooth hf hcomp hf' z.re

theorem operatorFourierTest_eq_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    operatorFourierTest (smoothTestFourierWeight hf hcomp) A =
      cfc (fun z : ℂ => f z.re) A := by
  rw [operatorFourierTest_eq_cfc (smoothTestFourierWeight_integrable hf hcomp)
    (smoothTestFourierWeight_continuous hf hcomp) hA,
    cfc_scalarFourierTest_smooth hf hcomp hf₀ hf' hA]

theorem operatorFourierFirst_eq_smooth_derivative {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    operatorFourierFirst (smoothTestFourierWeight hf hcomp) A =
      cfc (fun z : ℂ => deriv f z.re) A := by
  rw [operatorFourierFirst_eq_cfc (smoothTestFourierWeight_integrable hf hcomp)
    (smoothTestFourierWeight_continuous hf hcomp) hA,
    cfc_scalarFourierFirst_smooth hf hcomp hf' hA]

end HighDimensionalNeumannPolya
