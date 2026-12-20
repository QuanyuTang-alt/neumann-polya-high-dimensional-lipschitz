module

public import HighDimensionalNeumannPolya.TraceBilinear
public import HighDimensionalNeumannPolya.WeightedResolventTrace
public import HighDimensionalNeumannPolya.ScalarPrincipalLogIntegral
public import Mathlib.Analysis.Normed.Ring.Units

/-!
The trace-class logarithm of 1-A constructed by integrating its
resolvents along the segment from zero. The scalar version is the
principal logarithm. This module supplies the nuclear integral,
its bounded-operator inclusion, its trace, and its norm bound.
Identification with spectral boundary counts is a separate step.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem resolvent_segment_isUnit_of_positive_resolvents (A : H →L[ℂ] H)
    (hA : ∀ Λ : ℝ, 0 < Λ → IsUnit (1 - (Λ⁻¹ : ℂ) • A)) {s : ℝ} (hs : 0 ≤ s) :
    IsUnit (1 - (s : ℂ) • A) := by
  by_cases hs0 : s = 0
  · simp only [hs0, Complex.ofReal_zero, zero_smul, sub_zero]
    exact isUnit_one
  have h := hA s⁻¹ (inv_pos.mpr (lt_of_le_of_ne hs (Ne.symm hs0)))
  simpa only [Complex.ofReal_inv, inv_inv] using h

theorem continuousOn_resolvent_segment (A : H →L[ℂ] H)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A)) :
    ContinuousOn (fun s : ℝ => relativeResolvent ((s : ℂ) • A)) (Icc 0 1) := by
  have hc : Continuous (fun s : ℝ => 1 - (s : ℂ) • A) :=
    continuous_const.sub (Complex.continuous_ofReal.smul continuous_const)
  intro s hs
  have hi : ContinuousAt Ring.inverse (1 - (s : ℂ) • A) := by
    rcases hA s hs with ⟨u, hu⟩
    rw [← hu]
    exact NormedRing.inverse_continuousAt u
  change ContinuousWithinAt (fun s : ℝ => Ring.inverse (1 - (s : ℂ) • A)) (Icc 0 1) s
  exact ContinuousAt.comp_continuousWithinAt
    (f := fun s : ℝ => 1 - (s : ℂ) • A) (g := Ring.inverse)
    hi hc.continuousAt.continuousWithinAt

namespace TraceOperator

def logOneSubIntegrand (A : TraceOperator H H) (s : ℝ) : TraceOperator H H :=
  fixedCompLeft A (relativeResolvent ((s : ℂ) • A.operator))

def logOneSub (A : TraceOperator H H) : TraceOperator H H :=
  -∫ s : ℝ in 0..1, logOneSubIntegrand A s

@[simp] theorem logOneSubIntegrand_operator (A : TraceOperator H H) (s : ℝ) :
    (logOneSubIntegrand A s).operator =
      relativeResolvent ((s : ℂ) • A.operator) * A.operator := rfl

theorem continuousOn_logOneSubIntegrand (A : TraceOperator H H)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator)) :
    ContinuousOn (logOneSubIntegrand A) (Icc 0 1) :=
  (fixedCompLeft A).continuous.comp_continuousOn
    (continuousOn_resolvent_segment A.operator hA)

theorem logOneSubIntegrand_intervalIntegrable (A : TraceOperator H H)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator)) :
    IntervalIntegrable (logOneSubIntegrand A) volume 0 1 :=
  (continuousOn_logOneSubIntegrand A hA).intervalIntegrable_of_Icc (by norm_num)

theorem logOneSub_operator (A : TraceOperator H H)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator)) :
    (logOneSub A).operator =
      -∫ s : ℝ in 0..1, relativeResolvent ((s : ℂ) • A.operator) * A.operator := by
  rw [logOneSub, operator_neg]
  congr 1
  exact (inclusion.intervalIntegral_comp_comm (logOneSubIntegrand_intervalIntegrable A hA)).symm

theorem trace_logOneSub (A : TraceOperator H H)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator)) :
    operatorTrace (logOneSub A).operator =
      -∫ s : ℝ in 0..1,
        operatorTrace (relativeResolvent ((s : ℂ) • A.operator) * A.operator) := by
  change trace (logOneSub A) = _
  rw [logOneSub, map_neg, ← trace.intervalIntegral_comp_comm
    (logOneSubIntegrand_intervalIntegrable A hA)]
  rfl

theorem norm_logOneSub_le (A : TraceOperator H H) {C : ℝ}
    (hR : ∀ s ∈ Icc (0 : ℝ) 1, ‖relativeResolvent ((s : ℂ) • A.operator)‖ ≤ C) :
    ‖logOneSub A‖ ≤ C * ‖A‖ := by
  rw [logOneSub, norm_neg]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := C * ‖A‖) (f := logOneSubIntegrand A) ?_
  · simpa only [sub_zero, abs_one, mul_one] using h
  intro s hs
  have hs' : s ∈ Icc (0 : ℝ) 1 :=
    ⟨(show 0 < s from ((uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs).1).le,
      ((uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs).2⟩
  change traceNorm
    ((relativeResolvent ((s : ℂ) • A.operator)).comp A.operator) ≤ C * traceNorm A.operator
  exact (traceNorm_comp_left_le A.traceClass _).trans
    (mul_le_mul_of_nonneg_right (hR s hs') ENNReal.toReal_nonneg)

end TraceOperator

end HighDimensionalNeumannPolya
