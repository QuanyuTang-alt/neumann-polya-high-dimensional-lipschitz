module

public import HighDimensionalNeumannPolya.FiniteCommonSignTraceLogVariation

/-!
The actual finite matrix inclusion in nuclear norm is a continuous
complex linear map. Its norm bound follows from the finite rank-one
expansion, and hence every analytic matrix family is nuclear analytic.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

def finiteMatrixTraceOperatorLinear : (H →L[ℂ] H) →ₗ[ℂ] TraceOperator H H where
  toFun := finiteMatrixTraceOperator
  map_add' A B := by
    apply TraceOperator.ext
    rfl
  map_smul' c A := by
    apply TraceOperator.ext
    rfl

theorem finiteMatrixTraceOperator_eq_sum_rankOne (A : H →L[ℂ] H) :
    finiteMatrixTraceOperator A =
      ∑ i, TraceOperator.rankOne (A (stdOrthonormalBasis ℂ H i))
        (stdOrthonormalBasis ℂ H i) := by
  apply TraceOperator.ext
  change A = TraceOperator.inclusion (∑ i, TraceOperator.rankOne
    (A (stdOrthonormalBasis ℂ H i)) (stdOrthonormalBasis ℂ H i))
  rw [map_sum]
  simpa only [TraceOperator.inclusion_apply, TraceOperator.rankOne_operator] using
    finiteOperator_eq_sum_rankOne (stdOrthonormalBasis ℂ H) A

theorem norm_finiteMatrixTraceOperator_le (A : H →L[ℂ] H) :
    ‖finiteMatrixTraceOperator A‖ ≤ (Module.finrank ℂ H : ℝ) * ‖A‖ := by
  rw [finiteMatrixTraceOperator_eq_sum_rankOne]
  calc
    _ ≤ ∑ i, ‖TraceOperator.rankOne (A (stdOrthonormalBasis ℂ H i))
        (stdOrthonormalBasis ℂ H i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℂ H), ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [TraceOperator.norm_rankOne, OrthonormalBasis.norm_eq_one, mul_one]
      simpa only [OrthonormalBasis.norm_eq_one, mul_one] using
        A.le_opNorm (stdOrthonormalBasis ℂ H i)
    _ = _ := by simp

def finiteMatrixTraceOperatorContinuous : (H →L[ℂ] H) →L[ℂ] TraceOperator H H :=
  finiteMatrixTraceOperatorLinear.mkContinuous (Module.finrank ℂ H)
    norm_finiteMatrixTraceOperator_le

@[simp] theorem finiteMatrixTraceOperatorContinuous_apply (A : H →L[ℂ] H) :
    finiteMatrixTraceOperatorContinuous A = finiteMatrixTraceOperator A := rfl

theorem analyticAt_finiteMatrixTraceOperator {A : ℂ → H →L[ℂ] H} {z : ℂ}
    (hA : AnalyticAt ℂ A z) :
    AnalyticAt ℂ (fun w => finiteMatrixTraceOperator (A w)) z := by
  simpa only [Function.comp_def, finiteMatrixTraceOperatorContinuous_apply] using
    ((finiteMatrixTraceOperatorContinuous (H := H)).analyticAt (A z)).comp hA

end HighDimensionalNeumannPolya
