module

public import HighDimensionalNeumannPolya.RankTraceInfimum
public import HighDimensionalNeumannPolya.RankTraceBounds

/-! Norm continuity, dimension bound and recovery of a nuclear bound on
an operator-norm ball, directly from the rank infimum. -/

@[expose] public noncomputable section
open Module Set MeasureTheory
open scoped NNReal
namespace HighDimensionalNeumannPolya

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

omit [CompleteSpace H] [CompleteSpace K] [FiniteDimensional ℂ H] in
theorem realRank_le_dim (A : H →L[ℂ] K) : realRank A ≤ (finrank ℂ K : ℝ) :=
  Nat.cast_le.mpr (Submodule.finrank_le _)

omit [CompleteSpace H] [CompleteSpace K] [FiniteDimensional ℂ H] in
theorem capNorm_le_dim (A : H →L[ℂ] K) : capNorm A ≤ (finrank ℂ K : ℝ) :=
  (capNorm_le_rank A).trans (realRank_le_dim A)

theorem capNorm_le_op (A : H →L[ℂ] K) :
    capNorm A ≤ (finrank ℂ K : ℝ) * ‖A‖ :=
  (capNorm_le_traceNorm _).trans ((traceNorm_rank_op _).trans
    (mul_le_mul_of_nonneg_right (realRank_le_dim _) (norm_nonneg _)))

theorem capNorm_lipschitz :
    LipschitzWith (finrank ℂ K : ℝ≥0) (capNorm : (H →L[ℂ] K) → ℝ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro A B
  rw [Real.dist_eq, NNReal.coe_natCast, abs_sub_le_iff]
  constructor
  · have h := capNorm_add_le (A-B) B
    rw [sub_add_cancel] at h
    rw [dist_eq_norm, sub_le_iff_le_add]
    exact h.trans (add_le_add (capNorm_le_op _) le_rfl)
  · have h := capNorm_add_le (B-A) A
    rw [sub_add_cancel] at h
    rw [dist_comm, dist_eq_norm, sub_le_iff_le_add]
    exact h.trans (add_le_add (capNorm_le_op _) le_rfl)

theorem capNorm_continuous : Continuous (capNorm : (H →L[ℂ] K) → ℝ) :=
  capNorm_lipschitz.continuous

theorem traceNorm_le_capNorm (A : H →L[ℂ] K) {M : ℝ} (hM : 1 ≤ M) (hA : ‖A‖ ≤ M) :
    traceNorm A ≤ M * capNorm A := by
  apply capNorm_mul_lower (zero_lt_one.trans_le hM)
  intro R
  let S := R.range
  let P := S.starProjection
  have hp : ‖P‖ ≤ 1 := S.starProjection_norm_le
  have hq : ‖1-P‖ ≤ 1 := by
    rw [show 1-P = Sᗮ.starProjection from ?_]
    · exact Sᗮ.starProjection_norm_le
    ext x
    simp [P, Submodule.starProjection_orthogonal_val]
  have hr : realRank P ≤ realRank R := by
    apply Nat.cast_le.mpr
    exact Submodule.finrank_mono (by rintro _ ⟨v,rfl⟩; exact S.starProjection_apply_mem v)
  have he : P.comp A + (1-P).comp (A-R) = A := by
    ext x
    have hrx : P (R x) = R x := S.starProjection_eq_self_iff.mpr ⟨x,rfl⟩
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      sub_apply, one_apply_eq_self, map_sub, hrx]
    abel
  conv_lhs => rw [← he]
  rw [mul_add]
  apply (traceNorm_add_le (isTraceClass_of_finiteDimensional_domain _)
    (isTraceClass_of_finiteDimensional_domain _)).trans
  apply add_le_add
  · rw [mul_comm]
    exact (traceNorm_rank_op _).trans (mul_le_mul ((realRank_comp_le_left _ _).trans hr)
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_left (norm_nonneg A) hp).trans hA)) (norm_nonneg _) (realRank_nonneg _))
  · exact (traceNorm_comp_left_le (isTraceClass_of_finiteDimensional_domain _) _).trans
      (mul_le_mul_of_nonneg_right (hq.trans hM) ENNReal.toReal_nonneg)

end HighDimensionalNeumannPolya
