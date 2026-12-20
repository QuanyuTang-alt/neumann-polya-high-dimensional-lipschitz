module

public import HighDimensionalNeumannPolya.TraceRankOne
public import HighDimensionalNeumannPolya.ProjectionTransport
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
The nuclear trace agrees with the ordinary matrix trace in finite
dimension. A finite projection corner has exactly the trace of its
actual compression to the projection range. No normality is assumed.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Module

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace H] [CompleteSpace K]

omit [CompleteSpace H] [CompleteSpace K] in
theorem finiteOperator_eq_sum_rankOne {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (A : H →L[ℂ] K) :
    A = ∑ i, InnerProductSpace.rankOne ℂ (A (b i)) (b i) := by
  ext v
  have h := congrArg A (b.sum_repr' v)
  simpa only [map_sum, map_smul, sum_apply, InnerProductSpace.rankOne_apply] using h.symm

omit [CompleteSpace H] in
theorem isTraceClass_of_finiteDimensional_domain [FiniteDimensional ℂ H]
    (A : H →L[ℂ] K) : IsTraceClass A := by
  rw [finiteOperator_eq_sum_rankOne (stdOrthonormalBasis ℂ H) A]
  exact IsTraceClass.finset_sum _ _ fun i _ => isTraceClass_rankOne _ _

theorem isTraceClass_of_finiteDimensional_target [FiniteDimensional ℂ K]
    (A : H →L[ℂ] K) : IsTraceClass A := by
  simpa only [ContinuousLinearMap.adjoint_adjoint] using
    (isTraceClass_of_finiteDimensional_domain A.adjoint).adjoint

theorem operatorTrace_eq_finite_diagonal {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) (A : H →L[ℂ] H) :
    operatorTrace A = ∑ i, ⟪b i, A (b i)⟫_ℂ := by
  let T : TraceOperator H H := ∑ i, TraceOperator.rankOne (A (b i)) (b i)
  have hT : T.operator = A := by
    change TraceOperator.inclusion (∑ i, TraceOperator.rankOne (A (b i)) (b i)) = A
    rw [map_sum]
    simpa only [TraceOperator.inclusion_apply, TraceOperator.rankOne_operator] using
      (finiteOperator_eq_sum_rankOne b A).symm
  calc
    operatorTrace A = operatorTrace T.operator := congrArg operatorTrace hT.symm
    _ = _ := by
      change TraceOperator.trace T = _
      simp only [T, map_sum, TraceOperator.trace_rankOne]

theorem operatorTrace_eq_linearMap_trace [FiniteDimensional ℂ H]
    (A : H →L[ℂ] H) :
    operatorTrace A = LinearMap.trace ℂ H A.toLinearMap := by
  let b := stdOrthonormalBasis ℂ H
  rw [operatorTrace_eq_finite_diagonal b A,
    LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe]

theorem operatorTrace_eq_matrix_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ H) [FiniteDimensional ℂ H] (A : H →L[ℂ] H) :
    operatorTrace A = (LinearMap.toMatrix b b A.toLinearMap).trace := by
  rw [operatorTrace_eq_linearMap_trace, LinearMap.trace_eq_matrix_trace ℂ b]

theorem operatorTrace_projectionCorner (P A : H →L[ℂ] H) [FiniteDimensional ℂ P.range] :
    operatorTrace (P * A) = operatorTrace (fixedProjectionCompression P A) := by
  let V : H →L[ℂ] P.range :=
    (P.codRestrict P.range (fun v => ⟨v, rfl⟩)).comp A
  have hV := isTraceClass_of_finiteDimensional_target V
  have h := operatorTrace_cyclic hV P.range.subtypeL
  exact h

end HighDimensionalNeumannPolya
