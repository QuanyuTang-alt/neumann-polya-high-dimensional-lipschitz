module

public import HighDimensionalNeumannPolya.OperatorNormTriangles
public import HighDimensionalNeumannPolya.FiniteNuclearTrace

/-! Trace-ideal inequalities with all finite-dimensional side
conditions discharged. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya
variable {H K J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]

omit [CompleteSpace H] [CompleteSpace K] [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] in
theorem traceNorm_nonneg (A : H →L[ℂ] K) : 0 ≤ traceNorm A := ENNReal.toReal_nonneg

omit [CompleteSpace H] [FiniteDimensional ℂ K] in
theorem finiteTrace_add (A B : H →L[ℂ] K) : traceNorm (A+B) ≤ traceNorm A + traceNorm B :=
  traceNorm_add_le (isTraceClass_of_finiteDimensional_domain A)
    (isTraceClass_of_finiteDimensional_domain B)

omit [CompleteSpace H] [FiniteDimensional ℂ K] in
theorem finiteTrace_sub (A B : H →L[ℂ] K) : traceNorm (A-B) ≤ traceNorm A + traceNorm B := by
  rw [sub_eq_add_neg]
  exact (finiteTrace_add A (-B)).trans_eq
    (congrArg _ (traceNorm_neg (isTraceClass_of_finiteDimensional_domain B)))

omit [CompleteSpace H] [FiniteDimensional ℂ K] in
theorem traceNorm_finiteSum {ι : Type} (s : Finset ι) (A : ι → H →L[ℂ] K) :
    traceNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, traceNorm (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (finiteTrace_add _ _).trans (add_le_add_right ih _)

omit [CompleteSpace H] [FiniteDimensional ℂ K] [FiniteDimensional ℂ J] in
theorem finiteTrace_left (A : H →L[ℂ] K) (B : K →L[ℂ] J) :
    traceNorm (B.comp A) ≤ ‖B‖ * traceNorm A :=
  traceNorm_comp_left_le (isTraceClass_of_finiteDimensional_domain A) B

omit [FiniteDimensional ℂ K] [FiniteDimensional ℂ J] in
theorem finiteTrace_right (A : H →L[ℂ] K) (B : J →L[ℂ] H) :
    traceNorm (A.comp B) ≤ ‖B‖ * traceNorm A :=
  traceNorm_comp_right_le (isTraceClass_of_finiteDimensional_domain A) B

omit [FiniteDimensional ℂ K] in
theorem finiteTrace_contract (A : H →L[ℂ] K) {B : K →L[ℂ] J} {C : J →L[ℂ] H}
    (hb : ‖B‖ ≤ 1) (hc : ‖C‖ ≤ 1) :
    traceNorm (B.comp (A.comp C)) ≤ traceNorm A :=
  (finiteTrace_left _ B).trans ((mul_le_of_le_one_left (traceNorm_nonneg _) hb).trans
    ((finiteTrace_right _ C).trans (mul_le_of_le_one_left (traceNorm_nonneg _) hc)))

end HighDimensionalNeumannPolya
