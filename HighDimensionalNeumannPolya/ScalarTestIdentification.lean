module

public import HighDimensionalNeumannPolya.ScalarFourierInversion

/-!
The first and second Fourier Taylor superpositions are the actual
derivative and test function when both values at zero vanish.
Smooth compactly supported tests are included through mathlib's
canonical Schwartz realization.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped FourierTransform

namespace HighDimensionalNeumannPolya

def schwartzFirstDerivative (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.derivCLM ℂ ℂ f

def schwartzSecondDerivative (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  schwartzFirstDerivative (schwartzFirstDerivative f)

def testFourierWeight (f : SchwartzMap ℝ ℂ) : ℝ → ℂ :=
  angularFourierWeight (schwartzSecondDerivative f)

theorem testFourierWeight_integrable (f : SchwartzMap ℝ ℂ) :
    Integrable (testFourierWeight f) :=
  angularFourierWeight_integrable _

theorem testFourierWeight_continuous (f : SchwartzMap ℝ ℂ) :
    Continuous (testFourierWeight f) :=
  angularFourierWeight_continuous _

theorem schwartz_scaled_hasDerivAt (f : SchwartzMap ℝ ℂ) (x r : ℝ) :
    HasDerivAt (fun s : ℝ => f (s * x))
      (schwartzFirstDerivative f (r * x) * (x : ℂ)) r := by
  convert (f.hasDerivAt (r * x)).scomp r ((hasDerivAt_id r).mul_const x) using 1 <;> try rfl
  simp only [mul_one, Complex.real_smul, schwartzFirstDerivative,
    SchwartzMap.derivCLM_apply, mul_comm]

theorem schwartz_first_integral (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    (∫ r in (0 : ℝ)..1, schwartzFirstDerivative f (r * x) * (x : ℂ)) =
      f x - f 0 := by
  have hc : Continuous (fun r : ℝ => schwartzFirstDerivative f (r * x) * (x : ℂ)) :=
    ((schwartzFirstDerivative f).continuous.comp (continuous_id.mul continuous_const)).mul
      continuous_const
  simpa only [zero_mul, one_mul] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => schwartz_scaled_hasDerivAt f x r) (hc.intervalIntegrable 0 1)

theorem schwartz_second_integrand_hasDerivAt (f : SchwartzMap ℝ ℂ) (x r : ℝ) :
    HasDerivAt (fun s : ℝ =>
      ((1 - s : ℝ) : ℂ) * (schwartzFirstDerivative f (s * x) * (x : ℂ)))
      (-(schwartzFirstDerivative f (r * x) * (x : ℂ)) +
        ((1 - r : ℝ) : ℂ) * (schwartzSecondDerivative f (r * x) * (x : ℂ) ^ 2)) r := by
  have h₁ := ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).ofReal_comp
  have h₂ := (schwartz_scaled_hasDerivAt (schwartzFirstDerivative f) x r).mul_const (x : ℂ)
  convert h₁.mul h₂ using 1 <;> try rfl
  simp only [Pi.sub_apply, id_eq, zero_sub, Complex.ofReal_neg, Complex.ofReal_one,
    neg_one_mul, schwartzSecondDerivative]
  ring

theorem schwartz_second_integral (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    (∫ r in (0 : ℝ)..1, ((1 - r : ℝ) : ℂ) •
      (schwartzSecondDerivative f (r * x) * (x : ℂ) ^ 2)) =
      f x - f 0 - schwartzFirstDerivative f 0 * (x : ℂ) := by
  have hc₁ : Continuous (fun r : ℝ =>
      schwartzFirstDerivative f (r * x) * (x : ℂ)) :=
    ((schwartzFirstDerivative f).continuous.comp
      (continuous_id.mul continuous_const)).mul continuous_const
  have hc₂ : Continuous (fun r : ℝ => ((1 - r : ℝ) : ℂ) *
      (schwartzSecondDerivative f (r * x) * (x : ℂ) ^ 2)) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
      (((schwartzSecondDerivative f).continuous.comp
        (continuous_id.mul continuous_const)).mul continuous_const)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => schwartz_second_integrand_hasDerivAt f x r)
    ((hc₁.neg.add hc₂).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add
      (f := fun r : ℝ => -(schwartzFirstDerivative f (r * x) * (x : ℂ)))
      (g := fun r : ℝ => ((1 - r : ℝ) : ℂ) *
        (schwartzSecondDerivative f (r * x) * (x : ℂ) ^ 2))
      (hc₁.neg.intervalIntegrable 0 1) (hc₂.intervalIntegrable 0 1),
    intervalIntegral.integral_neg (f := fun r : ℝ =>
      schwartzFirstDerivative f (r * x) * (x : ℂ)),
    schwartz_first_integral] at hi
  simp only [sub_self, Complex.ofReal_zero, zero_mul, one_mul, sub_zero,
    Complex.ofReal_one, zero_sub] at hi
  simp only [smul_eq_mul]
  linear_combination hi

theorem scalarFourierFirst_test (f : SchwartzMap ℝ ℂ)
    (hf' : schwartzFirstDerivative f 0 = 0) (x : ℝ) :
    scalarFourierFirst (testFourierWeight f) (x : ℂ) =
      schwartzFirstDerivative f x := by
  rw [testFourierWeight, scalarFourierFirst_angular]
  change (∫ r in (0 : ℝ)..1,
    schwartzFirstDerivative (schwartzFirstDerivative f) (r * x) * (x : ℂ)) = _
  rw [schwartz_first_integral, hf', sub_zero]

theorem scalarFourierTest_test (f : SchwartzMap ℝ ℂ)
    (hf : f 0 = 0) (hf' : schwartzFirstDerivative f 0 = 0) (x : ℝ) :
    scalarFourierTest (testFourierWeight f) (x : ℂ) = f x := by
  rw [testFourierWeight, scalarFourierTest_angular, schwartz_second_integral,
    hf, hf', sub_zero, zero_mul, sub_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem cfc_scalarFourierTest_test (f : SchwartzMap ℝ ℂ)
    (hf : f 0 = 0) (hf' : schwartzFirstDerivative f 0 = 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    cfc (scalarFourierTest (testFourierWeight f)) A =
      cfc (fun z : ℂ => f z.re) A := by
  apply cfc_congr
  intro z hz
  have he : (z.re : ℂ) = z :=
    Complex.ext (by simp) (by simp [hA.im_eq_zero_of_mem_spectrum hz])
  rw [← he]
  exact scalarFourierTest_test f hf hf' z.re

theorem cfc_scalarFourierFirst_test (f : SchwartzMap ℝ ℂ)
    (hf' : schwartzFirstDerivative f 0 = 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    cfc (scalarFourierFirst (testFourierWeight f)) A =
      cfc (fun z : ℂ => schwartzFirstDerivative f z.re) A := by
  apply cfc_congr
  intro z hz
  have he : (z.re : ℂ) = z :=
    Complex.ext (by simp) (by simp [hA.im_eq_zero_of_mem_spectrum hz])
  rw [← he]
  exact scalarFourierFirst_test f hf' z.re

theorem operatorFourierTest_eq_test (f : SchwartzMap ℝ ℂ)
    (hf : f 0 = 0) (hf' : schwartzFirstDerivative f 0 = 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    operatorFourierTest (testFourierWeight f) A = cfc (fun z : ℂ => f z.re) A := by
  rw [operatorFourierTest_eq_cfc (testFourierWeight_integrable f)
    (testFourierWeight_continuous f) hA, cfc_scalarFourierTest_test f hf hf' hA]

theorem operatorFourierFirst_eq_test_derivative (f : SchwartzMap ℝ ℂ)
    (hf' : schwartzFirstDerivative f 0 = 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) :
    operatorFourierFirst (testFourierWeight f) A =
      cfc (fun z : ℂ => schwartzFirstDerivative f z.re) A := by
  rw [operatorFourierFirst_eq_cfc (testFourierWeight_integrable f)
    (testFourierWeight_continuous f) hA, cfc_scalarFourierFirst_test f hf' hA]

end HighDimensionalNeumannPolya
