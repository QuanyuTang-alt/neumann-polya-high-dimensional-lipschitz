module

public import HighDimensionalNeumannPolya.TraceCompleteness

/-!
Bounded composition maps on the nuclear Banach space. Their estimates
use the actual operator norm of the bounded factor and the nuclear
norm of the trace-class factor.
-/

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  [CompleteSpace H] [CompleteSpace K] [CompleteSpace L]

omit [CompleteSpace H] in
theorem traceNorm_comp_left_le {A : H →L[ℂ] K} (hA : IsTraceClass A) (B : K →L[ℂ] L) :
    traceNorm (B.comp A) ≤ ‖B‖ * traceNorm A := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.nuclearNorm_lt_top.ne)
    (nuclearNorm_comp_left_le hA B)
  simpa only [traceNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] using h

theorem traceNorm_comp_right_le {A : H →L[ℂ] K} (hA : IsTraceClass A) (B : L →L[ℂ] H) :
    traceNorm (A.comp B) ≤ ‖B‖ * traceNorm A := by
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.nuclearNorm_lt_top.ne)
    (nuclearNorm_comp_right_le hA B)
  simpa only [traceNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] using h

namespace TraceOperator

def compLeft (B : K →L[ℂ] L) : TraceOperator H K →L[ℂ] TraceOperator H L := by
  refine LinearMap.mkContinuous
    { toFun A := ⟨B.comp A.operator, A.traceClass.comp_left B⟩
      map_add' A A' := ext (by simp only [operator_add, ContinuousLinearMap.comp_add])
      map_smul' z A := ext (by
        change B.comp (z • A.operator) = z • B.comp A.operator
        exact ContinuousLinearMap.comp_smul B z A.operator) }
    ‖B‖ ?_
  intro A
  change traceNorm (B.comp A.operator) ≤ ‖B‖ * traceNorm A.operator
  exact traceNorm_comp_left_le A.traceClass B

omit [CompleteSpace H] in
@[simp] theorem compLeft_operator (B : K →L[ℂ] L) (A : TraceOperator H K) :
    (compLeft B A).operator = B.comp A.operator := rfl

def compRight (B : L →L[ℂ] H) : TraceOperator H K →L[ℂ] TraceOperator L K := by
  refine LinearMap.mkContinuous
    { toFun A := ⟨A.operator.comp B, A.traceClass.comp_right B⟩
      map_add' A A' := ext (by simp only [operator_add, ContinuousLinearMap.add_comp])
      map_smul' z A := ext (by
        change (z • A.operator).comp B = z • A.operator.comp B
        exact ContinuousLinearMap.smul_comp z A.operator B) }
    ‖B‖ ?_
  intro A
  change traceNorm (A.operator.comp B) ≤ ‖B‖ * traceNorm A.operator
  exact traceNorm_comp_right_le A.traceClass B

@[simp] theorem compRight_operator (B : L →L[ℂ] H) (A : TraceOperator H K) :
    (compRight B A).operator = A.operator.comp B := rfl

def fixedCompLeft (A : TraceOperator H K) :
    (K →L[ℂ] L) →L[ℂ] TraceOperator H L := by
  refine LinearMap.mkContinuous
    { toFun B := compLeft B A
      map_add' B B' := ext (by simp only [compLeft_operator, operator_add, ContinuousLinearMap.add_comp])
      map_smul' z B := ext (by
        simp only [compLeft_operator, operator_smul, ContinuousLinearMap.smul_comp, RingHom.id_apply]) }
    ‖A‖ ?_
  intro B
  change traceNorm (B.comp A.operator) ≤ ‖A‖ * ‖B‖
  exact (traceNorm_comp_left_le A.traceClass B).trans_eq (mul_comm _ _)

omit [CompleteSpace H] in
@[simp] theorem fixedCompLeft_operator (A : TraceOperator H K) (B : K →L[ℂ] L) :
    (fixedCompLeft A B).operator = B.comp A.operator := rfl

def fixedCompRight (A : TraceOperator H K) :
    (L →L[ℂ] H) →L[ℂ] TraceOperator L K := by
  refine LinearMap.mkContinuous
    { toFun B := compRight B A
      map_add' B B' := ext (by simp only [compRight_operator, operator_add, ContinuousLinearMap.comp_add])
      map_smul' z B := ext (by
        simp only [compRight_operator, operator_smul, ContinuousLinearMap.comp_smul, RingHom.id_apply]) }
    ‖A‖ ?_
  intro B
  change traceNorm (A.operator.comp B) ≤ ‖A‖ * ‖B‖
  exact (traceNorm_comp_right_le A.traceClass B).trans_eq (mul_comm _ _)

@[simp] theorem fixedCompRight_operator (A : TraceOperator H K) (B : L →L[ℂ] H) :
    (fixedCompRight A B).operator = A.operator.comp B := rfl

end TraceOperator

end HighDimensionalNeumannPolya
