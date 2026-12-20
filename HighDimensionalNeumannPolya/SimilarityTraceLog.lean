module

public import HighDimensionalNeumannPolya.FiniteProjectionLog

/-!
The actual nuclear logarithm is invariant under bounded similarity.
Together with the idempotent transport, this identifies a moving
finite projection corner with a logarithm on the fixed base range.
-/

@[expose] public noncomputable section

open Set MeasureTheory

namespace HighDimensionalNeumannPolya

section Ring

variable {R : Type*} [Ring R]

def unitConjugate (U A : R) : R := Ring.inverse U * A * U

theorem unitConjugate_one (U : R) (hu : IsUnit U) :
    unitConjugate U 1 = 1 := by
  rw [unitConjugate, mul_one, Ring.inverse_mul_cancel _ hu]

theorem unitConjugate_mul (U A B : R) (hu : IsUnit U) :
    unitConjugate U A * unitConjugate U B = unitConjugate U (A * B) := by
  unfold unitConjugate
  calc
    _ = Ring.inverse U * A * (U * Ring.inverse U) * B * U := by simp only [mul_assoc]
    _ = _ := by rw [Ring.mul_inverse_cancel _ hu]; simp only [mul_one, mul_assoc]

theorem one_sub_unitConjugate (U A : R) (hu : IsUnit U) :
    1 - unitConjugate U A = unitConjugate U (1 - A) := by
  rw [unitConjugate, unitConjugate, mul_sub, mul_one, sub_mul,
    Ring.inverse_mul_cancel _ hu]

theorem unitConjugate_isUnit (U A : R) (hu : IsUnit U) (hA : IsUnit A) :
    IsUnit (unitConjugate U A) := by
  have hv : IsUnit (Ring.inverse U) := by
    rw [Ring.inverse_of_isUnit hu]
    exact Units.isUnit _
  exact (hv.mul hA).mul hu

theorem inverse_unitConjugate (U A : R) (hu : IsUnit U) (hA : IsUnit A) :
    Ring.inverse (unitConjugate U A) = unitConjugate U (Ring.inverse A) := by
  rw [← mul_one (Ring.inverse (unitConjugate U A))]
  apply (Ring.inverse_mul_eq_iff_eq_mul (unitConjugate U A) 1
    (unitConjugate U (Ring.inverse A)) (unitConjugate_isUnit U A hu hA)).mpr
  rw [unitConjugate_mul U A (Ring.inverse A) hu, Ring.mul_inverse_cancel _ hA,
    unitConjugate_one U hu]

theorem relativeResolvent_unitConjugate (U A : R) (hu : IsUnit U) (hA : IsUnit (1 - A)) :
    relativeResolvent (unitConjugate U A) = unitConjugate U (relativeResolvent A) := by
  rw [relativeResolvent, one_sub_unitConjugate U A hu, inverse_unitConjugate U _ hu hA]
  rfl

end Ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem unitConjugate_smul (U A : H →L[ℂ] H) (z : ℂ) :
    unitConjugate U (z • A) = z • unitConjugate U A := by
  simp only [unitConjugate, mul_smul_comm, smul_mul_assoc]

namespace TraceOperator

def conjugation (U : H →L[ℂ] H) : TraceOperator H H →L[ℂ] TraceOperator H H :=
  (compRight U).comp (compLeft (Ring.inverse U))

@[simp] theorem conjugation_operator (U : H →L[ℂ] H) (A : TraceOperator H H) :
    (conjugation U A).operator = unitConjugate U A.operator := rfl

theorem conjugation_log_segment (U : H →L[ℂ] H) (hu : IsUnit U) (A : TraceOperator H H)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator)) :
    ∀ s ∈ Icc (0 : ℝ) 1,
      IsUnit (1 - (s : ℂ) • (conjugation U A).operator) := by
  intro s hs
  rw [conjugation_operator, ← unitConjugate_smul, one_sub_unitConjugate U _ hu]
  exact unitConjugate_isUnit U _ hu (hA s hs)

theorem conjugation_logOneSubIntegrand (U : H →L[ℂ] H) (hu : IsUnit U)
    (A : TraceOperator H H) (s : ℝ) (hA : IsUnit (1 - (s : ℂ) • A.operator)) :
    conjugation U (logOneSubIntegrand A s) = logOneSubIntegrand (conjugation U A) s := by
  apply ext
  simp only [conjugation_operator, logOneSubIntegrand_operator]
  rw [← unitConjugate_smul, relativeResolvent_unitConjugate U _ hu hA,
    unitConjugate_mul U _ A.operator hu]

theorem conjugation_logOneSub (U : H →L[ℂ] H) (hu : IsUnit U) (A : TraceOperator H H)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator)) :
    conjugation U (logOneSub A) = logOneSub (conjugation U A) := by
  simp only [logOneSub, map_neg]
  rw [← (conjugation U).intervalIntegral_comp_comm (logOneSubIntegrand_intervalIntegrable A hA)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  exact conjugation_logOneSubIntegrand U hu A s
    (hA s ((uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs))

theorem conjugation_spectralLog (U : H →L[ℂ] H) (hu : IsUnit U)
    (A : TraceOperator H H) (Λ : ℝ)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) • A.operator))) :
    conjugation U (spectralLog A Λ) = spectralLog (conjugation U A) Λ := by
  simpa only [spectralLog, map_smul] using conjugation_logOneSub U hu ((Λ⁻¹ : ℂ) • A) hA

theorem trace_conjugation (U : H →L[ℂ] H) (hu : IsUnit U) (A : TraceOperator H H) :
    operatorTrace (conjugation U A).operator = operatorTrace A.operator := by
  have h := operatorTrace_cyclic (A.traceClass.comp_right U) (Ring.inverse U)
  change operatorTrace (Ring.inverse U * (A.operator * U)) =
    operatorTrace ((A.operator * U) * Ring.inverse U) at h
  simpa only [conjugation_operator, unitConjugate, mul_assoc,
    Ring.mul_inverse_cancel _ hu, mul_one] using h

theorem trace_projectionTransport_corner (P Q : H →L[ℂ] H)
    (hP : P * P = P) (hQ : Q * Q = Q)
    (hu : IsUnit (projectionTransport P Q)) (A : TraceOperator H H) :
    operatorTrace (compLeft P (conjugation (projectionTransport P Q) A)).operator =
      operatorTrace (compLeft Q A).operator := by
  have h := trace_conjugation (projectionTransport P Q) hu (compLeft Q A)
  have he : conjugation (projectionTransport P Q) (compLeft Q A) =
      compLeft P (conjugation (projectionTransport P Q) A) := by
    apply ext
    change Ring.inverse (projectionTransport P Q) * (Q * A.operator) * projectionTransport P Q =
      P * (Ring.inverse (projectionTransport P Q) * A.operator * projectionTransport P Q)
    rw [← mul_assoc, inverse_projectionTransport_intertwines P Q hP hQ hu]
    simp only [mul_assoc]
  rwa [he] at h

end TraceOperator

end HighDimensionalNeumannPolya
