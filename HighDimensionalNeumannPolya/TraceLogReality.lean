module

public import HighDimensionalNeumannPolya.OriginalSignedLogHolomorphy
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
The resolvent-integral trace logarithm is real at a self-adjoint
operator whenever its entire integration segment consists of units.
This assertion uses the actual nuclear integral and trace functional.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem operatorTrace_im_eq_zero {A : H →L[ℂ] H}
    (htrace : IsTraceClass A) (hA : IsSelfAdjoint A) :
    (operatorTrace A).im = 0 := by
  apply (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
  change star (operatorTrace A) = operatorTrace A
  rw [← operatorTrace_adjoint htrace]
  exact congrArg operatorTrace hA.star_eq

omit [CompleteSpace H] in
theorem logSegmentResolvent_commutes (A : H →L[ℂ] H) (s : ℝ)
    (hu : IsUnit (1 - (s : ℂ) • A)) :
    relativeResolvent ((s : ℂ) • A) * A =
      A * relativeResolvent ((s : ℂ) • A) := by
  apply (Ring.inverse_mul_eq_iff_eq_mul (1 - (s : ℂ) • A)
    A (A * relativeResolvent ((s : ℂ) • A)) hu).mpr
  have hc : (1 - (s : ℂ) • A) * A = A * (1 - (s : ℂ) • A) := by
    simp only [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm]
  rw [← mul_assoc, hc, mul_assoc]
  simp only [relativeResolvent, Ring.mul_inverse_cancel _ hu, mul_one]

theorem logOneSubIntegrand_selfAdjoint (A : TraceOperator H H)
    (hA : IsSelfAdjoint A.operator) (s : ℝ)
    (hu : IsUnit (1 - (s : ℂ) • A.operator)) :
    IsSelfAdjoint (TraceOperator.logOneSubIntegrand A s).operator := by
  have hs : IsSelfAdjoint ((s : ℂ) • A.operator) :=
    (show IsSelfAdjoint (s : ℂ) by simp [isSelfAdjoint_iff]).smul hA
  have hR : IsSelfAdjoint (relativeResolvent ((s : ℂ) • A.operator)) :=
    ((IsSelfAdjoint.one _).sub hs).ringInverse
  exact (hR.commute_iff hA).mp (logSegmentResolvent_commutes A.operator s hu)

namespace TraceOperator

def imaginaryTrace : TraceOperator H H →L[ℝ] ℝ :=
  Complex.imCLM.comp (trace.restrictScalars ℝ)

@[simp] theorem imaginaryTrace_apply (A : TraceOperator H H) :
    imaginaryTrace A = (operatorTrace A.operator).im := rfl

theorem logOneSub_trace_im_eq_zero (A : TraceOperator H H)
    (hA : IsSelfAdjoint A.operator)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator)) :
    (operatorTrace (logOneSub A).operator).im = 0 := by
  change imaginaryTrace (logOneSub A) = 0
  rw [logOneSub, map_neg, ← imaginaryTrace.intervalIntegral_comp_comm
    (logOneSubIntegrand_intervalIntegrable A hu)]
  have hz : (∫ s : ℝ in 0..1, imaginaryTrace (logOneSubIntegrand A s)) = 0 := by
    calc
      _ = ∫ _ : ℝ in 0..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hs' : s ∈ Icc (0 : ℝ) 1 :=
          (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs
        exact operatorTrace_im_eq_zero (logOneSubIntegrand A s).traceClass
          (logOneSubIntegrand_selfAdjoint A hA s (hu s hs'))
      _ = 0 := by simp only [intervalIntegral.integral_zero]
  rw [hz, neg_zero]

theorem spectralLog_trace_im_eq_zero (A : TraceOperator H H)
    (hA : IsSelfAdjoint A.operator) (Λ : ℝ)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1,
      IsUnit (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) • A.operator))) :
    (operatorTrace (spectralLog A Λ).operator).im = 0 := by
  apply logOneSub_trace_im_eq_zero _ _ hu
  exact (show IsSelfAdjoint (Λ⁻¹ : ℂ) by simp [isSelfAdjoint_iff]).smul hA

end TraceOperator

end HighDimensionalNeumannPolya
