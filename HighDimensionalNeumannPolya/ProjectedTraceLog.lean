module

public import HighDimensionalNeumannPolya.LocalComplementaryLog

/-!
An idempotent commuting with the operator splits its actual nuclear
resolvent-integral logarithm. The complementary logarithm equals the
complementary projection of the full logarithm. The remaining trace
is the trace of an operator supported in the finite projection range.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace HighDimensionalNeumannPolya

variable {R : Type*} [Ring R]

theorem relativeResolvent_projection_intertwining (A Q : R)
    (hQ : Q * Q = Q) (hc : A * Q = Q * A)
    (hA : IsUnit (1 - A)) (hC : IsUnit (1 - Q * A)) :
    relativeResolvent (Q * A) * Q = Q * relativeResolvent A := by
  have hQAQ : Q * A * Q = Q * A := by
    rw [mul_assoc, hc, ← mul_assoc, hQ]
  have he : (1 - Q * A) * Q = Q * (1 - A) := by
    rw [sub_mul, one_mul, hQAQ, mul_sub, mul_one]
  apply (Ring.inverse_mul_eq_iff_eq_mul (1 - Q * A)
    Q (Q * relativeResolvent A) hC).mpr
  rw [← mul_assoc, he, mul_assoc]
  simp only [relativeResolvent, Ring.mul_inverse_cancel _ hA, mul_one]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace TraceOperator

theorem logOneSubIntegrand_compLeft_projection (A : TraceOperator H H)
    (Q : H →L[ℂ] H) (hQ : Q * Q = Q) (hc : A.operator * Q = Q * A.operator)
    (s : ℝ) (hA : IsUnit (1 - (s : ℂ) • A.operator))
    (hC : IsUnit (1 - (s : ℂ) • (compLeft Q A).operator)) :
    logOneSubIntegrand (compLeft Q A) s = compLeft Q (logOneSubIntegrand A s) := by
  have hcs : ((s : ℂ) • A.operator) * Q = Q * ((s : ℂ) • A.operator) := by
    rw [smul_mul_assoc, hc, mul_smul_comm]
  have hC' : IsUnit (1 - Q * ((s : ℂ) • A.operator)) := by
    change IsUnit (1 - (s : ℂ) • (Q * A.operator)) at hC
    simpa only [mul_smul_comm] using hC
  have hi := relativeResolvent_projection_intertwining
    ((s : ℂ) • A.operator) Q hQ hcs hA hC'
  apply ext
  change relativeResolvent ((s : ℂ) • (Q * A.operator)) * (Q * A.operator) =
    Q * (relativeResolvent ((s : ℂ) • A.operator) * A.operator)
  rw [← mul_smul_comm, ← mul_assoc, hi, mul_assoc]

theorem logOneSub_compLeft_projection (A : TraceOperator H H)
    (Q : H →L[ℂ] H) (hQ : Q * Q = Q) (hc : A.operator * Q = Q * A.operator)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • A.operator))
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • (compLeft Q A).operator)) :
    logOneSub (compLeft Q A) = compLeft Q (logOneSub A) := by
  simp only [logOneSub, map_neg]
  rw [← (compLeft Q).intervalIntegral_comp_comm (logOneSubIntegrand_intervalIntegrable A hA)]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc (0 : ℝ) 1 :=
    (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)) ▸ hs
  exact logOneSubIntegrand_compLeft_projection A Q hQ hc s (hA s hs') (hC s hs')

theorem spectralLog_compLeft_projection (A : TraceOperator H H)
    (Q : H →L[ℂ] H) (hQ : Q * Q = Q) (hc : A.operator * Q = Q * A.operator) (Λ : ℝ)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) • A.operator)))
    (hC : ∀ s ∈ Icc (0 : ℝ) 1,
      IsUnit (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) • (compLeft Q A).operator))) :
    spectralLog (compLeft Q A) Λ = compLeft Q (spectralLog A Λ) := by
  have hcs : (((Λ⁻¹ : ℂ) • A).operator) * Q = Q * (((Λ⁻¹ : ℂ) • A).operator) := by
    simp only [operator_smul, smul_mul_assoc, mul_smul_comm, hc]
  have hC' : ∀ s ∈ Icc (0 : ℝ) 1,
      IsUnit (1 - (s : ℂ) • (compLeft Q ((Λ⁻¹ : ℂ) • A)).operator) := by
    simpa only [compLeft_operator, operator_smul, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.smul_comp] using hC
  simpa only [spectralLog, map_smul] using
    logOneSub_compLeft_projection ((Λ⁻¹ : ℂ) • A) Q hQ hcs hA hC'

theorem compLeft_complement (A : TraceOperator H H) (P : H →L[ℂ] H) :
    compLeft (1 - P) A = A - compLeft P A := by
  apply ext
  change (1 - P) * A.operator = A.operator - P * A.operator
  rw [sub_mul, one_mul]

theorem spectralLog_trace_split (A : TraceOperator H H) (P : H →L[ℂ] H)
    (hP : P * P = P) (hc : A.operator * P = P * A.operator) (Λ : ℝ)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) • ((Λ⁻¹ : ℂ) • A.operator)))
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (1 - (s : ℂ) •
      ((Λ⁻¹ : ℂ) • (compLeft (1 - P) A).operator))) :
    operatorTrace (spectralLog A Λ).operator =
      operatorTrace (compLeft P (spectralLog A Λ)).operator +
      operatorTrace (spectralLog (compLeft (1 - P) A) Λ).operator := by
  have hQ : (1 - P) * (1 - P) = 1 - P := by noncomm_ring [hP]
  have hcomm : A.operator * (1 - P) = (1 - P) * A.operator := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hc]
  rw [spectralLog_compLeft_projection A (1 - P) hQ hcomm Λ hA hC,
    compLeft_complement]
  change trace (spectralLog A Λ) =
    trace (compLeft P (spectralLog A Λ)) + trace (spectralLog A Λ - compLeft P (spectralLog A Λ))
  rw [map_sub]
  abel

theorem projectedSpectralLog_range_le (A : TraceOperator H H)
    (P : H →L[ℂ] H) (Λ : ℝ) :
    (compLeft P (spectralLog A Λ)).operator.range ≤ P.range := by
  rintro v ⟨u, hu⟩
  exact ⟨(spectralLog A Λ).operator u, hu⟩

theorem projectedSpectralLog_finiteRange (A : TraceOperator H H)
    (P : H →L[ℂ] H) [FiniteDimensional ℂ P.range] (Λ : ℝ) :
    FiniteDimensional ℂ (compLeft P (spectralLog A Λ)).operator.range :=
  Submodule.finiteDimensional_of_le (projectedSpectralLog_range_le A P Λ)

end TraceOperator

end HighDimensionalNeumannPolya
