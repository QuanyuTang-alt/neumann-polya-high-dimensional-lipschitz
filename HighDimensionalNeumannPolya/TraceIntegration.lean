module

public import HighDimensionalNeumannPolya.TraceIdealOperators
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Bochner integration in the nuclear Banach space. The actual bounded
operator integral is trace class, has the nuclear norm bound, and its
trace is the integral of the traces.
-/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace BigOperators
open MeasureTheory

namespace HighDimensionalNeumannPolya.TraceOperator

variable {H K L X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [CompleteSpace H] [CompleteSpace K] [CompleteSpace L]
  [MeasurableSpace X] {μ : Measure X}

omit [CompleteSpace H] in
theorem integrable_operator {A : X → TraceOperator H K} (hA : Integrable A μ) :
    Integrable (fun x => (A x).operator) μ :=
  inclusion.integrable_comp hA

omit [CompleteSpace H] in
theorem operator_integral {A : X → TraceOperator H K} (hA : Integrable A μ) :
    (∫ x, A x ∂μ).operator = ∫ x, (A x).operator ∂μ :=
  (inclusion.integral_comp_comm hA).symm

omit [CompleteSpace H] in
theorem isTraceClass_integral {A : X → TraceOperator H K} (hA : Integrable A μ) :
    IsTraceClass (∫ x, (A x).operator ∂μ) := by
  rw [← operator_integral hA]
  exact (∫ x, A x ∂μ).traceClass

omit [CompleteSpace H] in
theorem traceNorm_integral_le {A : X → TraceOperator H K} (hA : Integrable A μ) :
    traceNorm (∫ x, (A x).operator ∂μ) ≤ ∫ x, traceNorm (A x).operator ∂μ := by
  rw [← operator_integral hA]
  exact norm_integral_le_integral_norm A

theorem trace_integral {A : X → TraceOperator H H} (hA : Integrable A μ) :
    operatorTrace (∫ x, (A x).operator ∂μ) = ∫ x, operatorTrace (A x).operator ∂μ := by
  rw [← operator_integral hA]
  exact (trace.integral_comp_comm hA).symm

omit [CompleteSpace H] in
theorem compLeft_integral {A : X → TraceOperator H K} (hA : Integrable A μ)
    (B : K →L[ℂ] L) :
    compLeft B (∫ x, A x ∂μ) = ∫ x, compLeft B (A x) ∂μ :=
  ((compLeft B).integral_comp_comm hA).symm

theorem compRight_integral {A : X → TraceOperator H K} (hA : Integrable A μ)
    (B : L →L[ℂ] H) :
    compRight B (∫ x, A x ∂μ) = ∫ x, compRight B (A x) ∂μ :=
  ((compRight B).integral_comp_comm hA).symm

end HighDimensionalNeumannPolya.TraceOperator
