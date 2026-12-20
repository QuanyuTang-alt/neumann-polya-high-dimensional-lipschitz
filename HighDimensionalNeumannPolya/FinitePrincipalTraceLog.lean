module

public import HighDimensionalNeumannPolya.FinitePrimaryTrace
public import HighDimensionalNeumannPolya.PrincipalTraceLogEigenvector
public import HighDimensionalNeumannPolya.TraceLogReality
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
The actual nuclear logarithm in finite dimension has a principal-log
trace formula with maximal generalized eigenspace dimensions.
The formula applies to nonnormal operators and retains all Jordan
multiplicities. Positive resolvent units justify the scalar branch.
-/

@[expose] public noncomputable section

open Module Module.End MeasureTheory Set
open scoped Classical

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem finiteEigenvalue_noPositiveRealValue (A : H →L[ℂ] H)
    (hA : ∀ Λ : ℝ, 0 < Λ → IsUnit (1 - (Λ⁻¹ : ℂ) • A))
    (μ : Module.End.Eigenvalues A.toLinearMap) :
    NoPositiveRealValue μ.val := by
  obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector μ.property
  exact eigenvector_noPositiveRealValue_of_positive_resolvents A μ.val v
    hv.2 (Module.End.HasEigenvector.apply_eq_smul hv) hA

theorem finite_relativeResolvent_trace (A : H →L[ℂ] H) (s : ℝ)
    (hu : IsUnit (1 - (s : ℂ) • A))
    (hd : ∀ μ : Module.End.Eigenvalues A.toLinearMap, 1 - (s : ℂ) * μ.val ≠ 0) :
    operatorTrace (relativeResolvent ((s : ℂ) • A) * A) =
      ∑ μ : Module.End.Eigenvalues A.toLinearMap,
        (finrank ℂ (Module.End.maxGenEigenspace A.toLinearMap μ.val) : ℂ) *
          (μ.val * (1 - (s : ℂ) * μ.val)⁻¹) := by
  rw [operatorTrace_eq_linearMap_trace, ContinuousLinearMap.toLinearMap_mul]
  have hc : Commute A.toLinearMap
      (relativeResolvent ((s : ℂ) • A)).toLinearMap := by
    change (A * relativeResolvent ((s : ℂ) • A)).toLinearMap =
      (relativeResolvent ((s : ℂ) • A) * A).toLinearMap
    exact congrArg ContinuousLinearMap.toLinearMap (logSegmentResolvent_commutes A s hu).symm
  have hr : (relativeResolvent ((s : ℂ) • A)).toLinearMap *
      (1 - (s : ℂ) • A.toLinearMap) = 1 := by
    change (Ring.inverse (1 - (s : ℂ) • A) * (1 - (s : ℂ) • A)).toLinearMap = _
    rw [Ring.inverse_mul_cancel _ hu]
    rfl
  rw [finite_trace_resolvent A.toLinearMap
    (relativeResolvent ((s : ℂ) • A)).toLinearMap (s : ℂ) hc hr hd]
  apply Finset.sum_congr rfl
  intro μ _
  simp only [div_eq_mul_inv]
  ring

namespace TraceOperator

theorem finite_trace_logOneSub (A : TraceOperator H H)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator))
    (hμ : ∀ μ : Module.End.Eigenvalues A.operator.toLinearMap, NoPositiveRealValue μ.val) :
    operatorTrace (logOneSub A).operator =
      ∑ μ : Module.End.Eigenvalues A.operator.toLinearMap,
        (finrank ℂ (Module.End.maxGenEigenspace A.operator.toLinearMap μ.val) : ℂ) *
          Complex.log (1 - μ.val) := by
  rw [trace_logOneSub A hA]
  have he (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :=
    finite_relativeResolvent_trace A.operator s (hA s hs)
      (fun μ => Complex.slitPlane_ne_zero (one_sub_scalar_mem_slitPlane (hμ μ) hs.1))
  calc
    _ = -(∫ s : ℝ in 0..1, ∑ μ : Module.End.Eigenvalues A.operator.toLinearMap,
        (finrank ℂ (Module.End.maxGenEigenspace A.operator.toLinearMap μ.val) : ℂ) *
          (μ.val * (1 - (s : ℂ) * μ.val)⁻¹)) := by
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      exact he s ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs)
    _ = ∑ μ : Module.End.Eigenvalues A.operator.toLinearMap,
        (finrank ℂ (Module.End.maxGenEigenspace A.operator.toLinearMap μ.val) : ℂ) *
          Complex.log (1 - μ.val) := by
      rw [intervalIntegral.integral_finsetSum
        (fun μ _ => (scalarPrincipalLog_resolvent_integrable (hμ μ)).const_mul _),
        ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro μ _
      rw [intervalIntegral.integral_const_mul, ← mul_neg,
        ← scalarPrincipalLog_eq_resolvent_integral (hμ μ)]

theorem finite_trace_logOneSub_of_positive_resolvents (A : TraceOperator H H)
    (hA : ∀ Λ : ℝ, 0 < Λ → IsUnit (1 - (Λ⁻¹ : ℂ) • A.operator)) :
    operatorTrace (logOneSub A).operator =
      ∑ μ : Module.End.Eigenvalues A.operator.toLinearMap,
        (finrank ℂ (Module.End.maxGenEigenspace A.operator.toLinearMap μ.val) : ℂ) *
          Complex.log (1 - μ.val) :=
  finite_trace_logOneSub A
    (fun _ hs => resolvent_segment_isUnit_of_positive_resolvents A.operator hA hs.1)
    (finiteEigenvalue_noPositiveRealValue A.operator hA)

theorem finite_trace_spectralLog_of_positive_resolvents (A : TraceOperator H H) (Λ : ℝ)
    (hA : ∀ r : ℝ, 0 < r →
      IsUnit (1 - (r⁻¹ : ℂ) • (((Λ⁻¹ : ℂ) • A).operator))) :
    operatorTrace (spectralLog A Λ).operator =
      ∑ μ : Module.End.Eigenvalues (((Λ⁻¹ : ℂ) • A).operator.toLinearMap),
        (finrank ℂ (Module.End.maxGenEigenspace
          (((Λ⁻¹ : ℂ) • A).operator.toLinearMap) μ.val) : ℂ) *
          Complex.log (1 - μ.val) :=
  finite_trace_logOneSub_of_positive_resolvents ((Λ⁻¹ : ℂ) • A) hA

end TraceOperator

end HighDimensionalNeumannPolya
