module

public import HighDimensionalNeumannPolya.CapNormEstimates

/-! High and low projection estimates for rectangular matrices. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya

variable {K J : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]

omit [CompleteSpace K] [CompleteSpace J] in
theorem realRank_double_cut (Y : J →L[ℂ] K) (P : K →L[ℂ] K) (Q : J →L[ℂ] J) :
    realRank (Y - (1-P).comp (Y.comp (1-Q))) ≤ realRank P + realRank Q := by
  have h : Y - (1-P).comp (Y.comp (1-Q)) =
      P.comp (Y.comp (1-Q)) + Y.comp Q := by
    ext x
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply,
      one_apply_eq_self, map_sub]
    abel
  rw [h]
  exact (realRank_add_le _ _).trans (add_le_add (realRank_comp_le_left _ _)
    (realRank_comp_le_right _ _))

omit [FiniteDimensional ℂ K] in
theorem finiteHS_sandwich (Y : J →L[ℂ] K) (P : K →L[ℂ] K) (Q : J →L[ℂ] J) :
    hilbertSchmidtNorm (P.comp (Y.comp Q)) ≤ ‖P‖ * (‖Q‖ * hilbertSchmidtNorm Y) := by
  exact (hilbertSchmidtNorm_comp_left_le
    (isHilbertSchmidt_of_finiteDimensional_domain _) _).trans
      (mul_le_mul_of_nonneg_left (hilbertSchmidtNorm_comp_right_le
        (isHilbertSchmidt_of_finiteDimensional_domain _) _) (norm_nonneg _))

omit [FiniteDimensional ℂ K] in
theorem finiteHS_sandwich_contraction (Y : J →L[ℂ] K) {P : K →L[ℂ] K} {Q : J →L[ℂ] J}
    (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) :
    hilbertSchmidtNorm (P.comp (Y.comp Q)) ≤ hilbertSchmidtNorm Y :=
  (finiteHS_sandwich Y P Q).trans ((mul_le_of_le_one_left
    (mul_nonneg (norm_nonneg _) (hilbertSchmidtNorm_nonneg _)) hP).trans
      (mul_le_of_le_one_left (hilbertSchmidtNorm_nonneg _) hQ))

omit [CompleteSpace K] [CompleteSpace J] in
theorem capNorm_high_projection (Y : J →L[ℂ] K) (P : K →L[ℂ] K) (Q : J →L[ℂ] J) :
    capNorm Y ≤ realRank P + realRank Q + traceNorm ((1-P).comp (Y.comp (1-Q))) :=
  (capNorm_le_error _ _).trans (add_le_add (realRank_double_cut Y P Q) le_rfl)

theorem traceNorm_low_projection (Y : J →L[ℂ] K) (P : K →L[ℂ] K) (Q : J →L[ℂ] J)
    (hP : ‖1-P‖ ≤ 1) (hQ : ‖1-Q‖ ≤ 1) {t : ℝ} (ht : 0 < t) :
    traceNorm Y ≤ (realRank P + realRank Q) * t ^ 2 +
      4 * hilbertSchmidtNorm Y ^ 2 * t⁻¹ ^ 2 +
        traceNorm ((1-P).comp (Y.comp (1-Q))) := by
  let Z := (1-P).comp (Y.comp (1-Q))
  have hz : hilbertSchmidtNorm Z ≤ hilbertSchmidtNorm Y :=
    finiteHS_sandwich_contraction Y hP hQ
  have hs : hilbertSchmidtNorm (Y-Z) ≤ 2 * hilbertSchmidtNorm Y := by
    exact (hilbertSchmidtNorm_sub_le (isHilbertSchmidt_of_finiteDimensional_domain _)
      (isHilbertSchmidt_of_finiteDimensional_domain _)).trans
      (by rw [two_mul]; exact add_le_add le_rfl hz)
  have h := traceNorm_add_le (isTraceClass_of_finiteDimensional_domain (Y-Z))
    (isTraceClass_of_finiteDimensional_domain Z)
  rw [sub_add_cancel] at h
  refine h.trans (add_le_add ((traceNorm_rank_weight _ ht).trans
    (add_le_add (mul_le_mul_of_nonneg_right (realRank_double_cut _ _ _) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))) le_rfl)
  exact (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hs 2).trans_eq (by ring)

end HighDimensionalNeumannPolya
