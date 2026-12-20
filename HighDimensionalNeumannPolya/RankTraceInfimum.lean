module

public import HighDimensionalNeumannPolya.RectangularRank

/-! The variational form of the capped singular trace on rectangular
blocks. The estimates only need the infimum, so no SVD choices are
required to be measurable in the external variables. -/

@[expose] public noncomputable section
open Module Set
namespace HighDimensionalNeumannPolya

variable {H K V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def capNorm (A : H →L[ℂ] K) : ℝ := ⨅ R : H →L[ℂ] K, realRank R + traceNorm (A-R)

theorem capNorm_nonneg (A : H →L[ℂ] K) : 0 ≤ capNorm A :=
  le_ciInf fun _ => add_nonneg (realRank_nonneg _) ENNReal.toReal_nonneg

theorem capNorm_le (A R : H →L[ℂ] K) : capNorm A ≤ realRank R + traceNorm (A-R) := by
  apply ciInf_le
  exact ⟨0, by rintro _ ⟨B,rfl⟩; exact add_nonneg (realRank_nonneg _) ENNReal.toReal_nonneg⟩

theorem capNorm_le_traceNorm (A : H →L[ℂ] K) : capNorm A ≤ traceNorm A := by
  simpa only [realRank_zero, zero_add, sub_zero] using capNorm_le A 0

theorem capNorm_le_rank (A : H →L[ℂ] K) : capNorm A ≤ realRank A := by
  simpa only [sub_self, traceNorm_zero, add_zero] using capNorm_le A A

@[simp] theorem capNorm_zero : capNorm (0 : H →L[ℂ] K) = 0 :=
  le_antisymm ((capNorm_le_rank _).trans_eq realRank_zero) (capNorm_nonneg _)

theorem capNorm_le_error (A B : H →L[ℂ] K) :
    capNorm A ≤ realRank (A-B) + traceNorm B := by
  simpa only [sub_sub_cancel] using capNorm_le A (A-B)

theorem capNorm_lower {A : H →L[ℂ] K} {u : ℝ}
    (h : ∀ R : H →L[ℂ] K, u ≤ realRank R + traceNorm (A-R)) : u ≤ capNorm A :=
  le_ciInf h

theorem capNorm_mul_lower {A : H →L[ℂ] K} {u a : ℝ} (ha : 0 < a)
    (h : ∀ R : H →L[ℂ] K, u ≤ a * (realRank R + traceNorm (A-R))) :
    u ≤ a * capNorm A := by
  rw [mul_comm, ← div_le_iff₀ ha]
  apply capNorm_lower
  intro R
  rw [div_le_iff₀ ha, mul_comm]
  exact h R

variable [CompleteSpace H] [CompleteSpace K] [CompleteSpace V]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K] [FiniteDimensional ℂ V]

omit [CompleteSpace H] in
theorem capNorm_add_le (A B : H →L[ℂ] K) : capNorm (A+B) ≤ capNorm A + capNorm B := by
  rw [← sub_le_iff_le_add]
  apply capNorm_lower
  intro R
  rw [sub_le_iff_le_add, add_comm _ (capNorm B), ← sub_le_iff_le_add]
  apply capNorm_lower
  intro S
  have h := capNorm_le (A+B) (R+S)
  rw [show A+B-(R+S) = (A-R)+(B-S) by abel] at h
  have ht := traceNorm_add_le (isTraceClass_of_finiteDimensional_domain (A-R))
    (isTraceClass_of_finiteDimensional_domain (B-S))
  linarith only [h, realRank_add_le R S, ht]

omit [CompleteSpace H] in
theorem capNorm_sum_le {ι : Type*} (s : Finset ι) (A : ι → H →L[ℂ] K) :
    capNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, capNorm (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (capNorm_add_le _ _).trans (add_le_add le_rfl ih)

omit [CompleteSpace H] [FiniteDimensional ℂ V] in
theorem capNorm_comp_left (A : H →L[ℂ] K) (B : K →L[ℂ] V) {M : ℝ}
    (hM : 1 ≤ M) (hB : ‖B‖ ≤ M) : capNorm (B.comp A) ≤ M * capNorm A := by
  apply capNorm_mul_lower (zero_lt_one.trans_le hM)
  intro R
  apply (capNorm_le _ (B.comp R)).trans
  rw [← ContinuousLinearMap.comp_sub, mul_add]
  exact add_le_add ((realRank_comp_le_right B R).trans
    (le_mul_of_one_le_left (realRank_nonneg _) hM))
    ((traceNorm_comp_left_le (isTraceClass_of_finiteDimensional_domain (A-R)) B).trans
      (mul_le_mul_of_nonneg_right hB ENNReal.toReal_nonneg))

omit [FiniteDimensional ℂ H] in
theorem capNorm_comp_right (A : K →L[ℂ] V) (B : H →L[ℂ] K) {M : ℝ}
    (hM : 1 ≤ M) (hB : ‖B‖ ≤ M) : capNorm (A.comp B) ≤ M * capNorm A := by
  apply capNorm_mul_lower (zero_lt_one.trans_le hM)
  intro R
  apply (capNorm_le _ (R.comp B)).trans
  rw [← ContinuousLinearMap.sub_comp, mul_add]
  exact add_le_add ((realRank_comp_le_left R B).trans
    (le_mul_of_one_le_left (realRank_nonneg _) hM))
    ((traceNorm_comp_right_le (isTraceClass_of_finiteDimensional_domain (A-R)) B).trans
      (mul_le_mul_of_nonneg_right hB ENNReal.toReal_nonneg))

end HighDimensionalNeumannPolya
