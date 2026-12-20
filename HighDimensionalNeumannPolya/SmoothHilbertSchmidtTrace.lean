module

public import HighDimensionalNeumannPolya.ActualSmoothTraceExpansion
public import HighDimensionalNeumannPolya.ProjectionCornerTrace
public import HighDimensionalNeumannPolya.SmoothRelativeCornerTrace

/-!
Global trace Taylor expansion on the Hilbert--Schmidt ideal. For a
smooth test vanishing to first order at zero, the entire functional
calculus is trace class. The first variation has the literal cyclic
trace `Tr (f'(A) E)` and the error is quadratic in the intrinsic
Hilbert--Schmidt norm.
-/

@[expose] public noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

theorem smoothHilbertSchmidt_cfc_isTraceClass {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hHS : IsHilbertSchmidt A) :
    IsTraceClass (cfc (fun z : ℂ => f z.re) A) := by
  have h := smoothTest_compressed_difference_isTraceClass hf hcomp hf₀ hf'
    (IsSelfAdjoint.zero (R := H →L[ℂ] H)) hA
    (IsSelfAdjoint.one (R := H →L[ℂ] H))
    (by simpa only [zero_mul] using (isHilbertSchmidt_zero : IsHilbertSchmidt (0 : H →L[ℂ] H)))
    hHS
  simpa only [zero_add, one_mul, mul_one, cfc_apply_zero, Complex.zero_re, hf₀,
    map_zero, sub_zero] using h

theorem smoothHilbertSchmidt_derivativeProduct_isTraceClass {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    {A E : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hHS : IsHilbertSchmidt A) (hE : IsHilbertSchmidt E) :
    IsTraceClass (cfc (fun z : ℂ => deriv f z.re) A * E) := by
  have h := smoothCompressedLinear_isTraceClass hf hcomp hf' hA
    (IsSelfAdjoint.one (R := H →L[ℂ] H))
    (by simpa only [mul_one] using hHS) hE
  simpa only [one_mul, mul_one] using h

theorem smoothHilbertSchmidt_linear_isTraceClass {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    {A E : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hHS : IsHilbertSchmidt A) (hE : IsHilbertSchmidt E) :
    IsTraceClass (operatorFourierLinear (smoothTestFourierWeight hf hcomp) A E) := by
  have h := compressedFourierLinear_isTraceClass
    (smoothTestFourierWeight_integrable hf hcomp) hA
    (IsSelfAdjoint.one (R := H →L[ℂ] H))
    (by simpa only [mul_one] using hHS) hE
  simpa only [one_mul, mul_one] using h

theorem smoothHilbertSchmidt_linear_trace_eq {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f)) (hf' : deriv f 0 = 0)
    {A E : H →L[ℂ] H} (hA : IsSelfAdjoint A)
    (hHS : IsHilbertSchmidt A) (hE : IsHilbertSchmidt E) :
    operatorTrace (operatorFourierLinear (smoothTestFourierWeight hf hcomp) A E) =
      operatorTrace (cfc (fun z : ℂ => deriv f z.re) A * E) := by
  have h := operatorTrace_compressedFourierLinear_error_le
    (smoothTestFourierWeight_integrable hf hcomp) hA
    (IsSelfAdjoint.one (R := H →L[ℂ] H))
    (show (1 : H →L[ℂ] H) * 1 = 1 from one_mul _)
    (by simpa only [mul_one] using hHS) hE
    (by simpa only [mul_one, one_mul, sub_self] using
      (isHilbertSchmidt_zero : IsHilbertSchmidt (0 : H →L[ℂ] H)))
  simp only [one_mul, mul_one, sub_self, hilbertSchmidtNorm, hilbertSchmidtSq_zero,
    ENNReal.toReal_zero, Real.sqrt_zero, mul_zero, zero_mul, zero_div] at h
  have he := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  rwa [operatorFourierFirst_eq_smooth_derivative hf hcomp hf' hA] at he

theorem smoothHilbertSchmidt_trace_taylor_bound {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hcomp : HasCompactSupport (deriv f))
    (hf₀ : f 0 = 0) (hf' : deriv f 0 = 0)
    {A E : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hSAE : IsSelfAdjoint E)
    (hHS : IsHilbertSchmidt A) (hE : IsHilbertSchmidt E) :
    ‖operatorTrace (cfc (fun z : ℂ => f z.re) (A + E)) -
        operatorTrace (cfc (fun z : ℂ => f z.re) A) -
        operatorTrace (cfc (fun z : ℂ => deriv f z.re) A * E)‖ ≤
      smoothTraceFourierConstant f * hilbertSchmidtNorm E ^ 2 / 2 := by
  have hB := smoothHilbertSchmidt_cfc_isTraceClass hf hcomp hf₀ hf' (hA.add hSAE) (hHS.add hE)
  have hAclass := smoothHilbertSchmidt_cfc_isTraceClass hf hcomp hf₀ hf' hA hHS
  have hL := smoothHilbertSchmidt_linear_isTraceClass hf hcomp hA hHS hE
  have hR := smoothTest_remainder_isTraceClass hf hcomp hf₀ hf' hA hSAE hE
  have hn := (norm_operatorTrace_le_traceNorm hR).trans
    (smoothTest_remainder_traceNorm_le hf hcomp hf₀ hf' hA hSAE hE)
  rw [operatorTrace_sub_traceClass (hB.sub hAclass) hL,
    operatorTrace_sub_traceClass hB hAclass,
    smoothHilbertSchmidt_linear_trace_eq hf hcomp hf' hA hHS hE] at hn
  simpa only [smoothTraceFourierConstant, hilbertSchmidtNorm_sq] using hn

end HighDimensionalNeumannPolya
