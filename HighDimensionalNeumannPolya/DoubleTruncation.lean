module

public import HighDimensionalNeumannPolya.ProductTruncation

/-! Two spectral cuts suffice for the pair estimate. At the first scale
we pay rank and bound the middle in Hilbert--Schmidt norm. At the second
scale the low-low piece has small trace norm, while the other two pieces
use rank times the square of the lower scale. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya

variable {K J : Type}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]
  {L : K →L[ℂ] K} {M : J →L[ℂ] J}

theorem low_low_link_trace (hL : IsSelfAdjoint L) (hM : IsSelfAdjoint M)
    {U : J →L[ℂ] K} (hu : ‖U‖ ≤ 1) (T : ℝ) {t : ℝ} (ht : 0 < t) :
    traceNorm ((1-finiteSpectralTailProjection L hL t).comp
      (((finiteSpectralTruncation L hL T).comp
        (U.comp (finiteSpectralTruncation M hM T))).comp
          (1-finiteSpectralTailProjection M hM t))) ≤
      4 * t^2 * (stripTrace L t⁻¹ + stripTrace M t⁻¹) := by
  let V := (1-finiteSpectralTailProjection L hL T).comp
    (U.comp (1-finiteSpectralTailProjection M hM T))
  let X := finiteSpectralTruncation L hL t
  let Y := finiteSpectralTruncation M hM t
  have hv : ‖V‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (truncated_low_projection_norm L hL T)).trans ?_)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg U) (truncated_low_projection_norm M hM T)).trans hu)
  have he : (1-finiteSpectralTailProjection L hL t).comp
      (((finiteSpectralTruncation L hL T).comp
        (U.comp (finiteSpectralTruncation M hM T))).comp
          (1-finiteSpectralTailProjection M hM t)) = X.comp (V.comp Y) := by
    dsimp only [X,Y,V]
    rw [← truncated_left_projection L hL t, ← truncated_left_projection M hM T]
    simp only [finiteSpectralTruncation, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc]
  rw [he]
  have hy := (hilbertSchmidtNorm_comp_left_le (isHilbertSchmidt_of_finiteDimensional_domain Y)
    V).trans (mul_le_of_le_one_left (hilbertSchmidtNorm_nonneg _) hv)
  have hx : hilbertSchmidtNorm X^2 ≤ 4 * t^2 * stripTrace L t⁻¹ := truncated_hs_le hL ht
  have hy' : hilbertSchmidtNorm Y^2 ≤ 4 * t^2 * stripTrace M t⁻¹ := truncated_hs_le hM ht
  refine (traceNorm_comp_hilbert X _).trans
    ((mul_le_mul_of_nonneg_left hy (hilbertSchmidtNorm_nonneg _)).trans ?_)
  nlinarith only [hx, hy', sq_nonneg (hilbertSchmidtNorm X - hilbertSchmidtNorm Y),
    sq_nonneg (hilbertSchmidtNorm X + hilbertSchmidtNorm Y)]

theorem capNorm_double_truncation (hL : IsSelfAdjoint L) (hM : IsSelfAdjoint M)
    {U : J →L[ℂ] K} (hu : ‖U‖ ≤ 1) {T t : ℝ} (hT : 0 < T) (ht : 0 < t) :
    capNorm (L.comp (U.comp M)) ≤
      2 * (stripTrace L T⁻¹ + stripTrace M T⁻¹) +
      6 * t^2 * (stripTrace L t⁻¹ + stripTrace M t⁻¹) +
      64 * T^4 * t⁻¹^2 * stripPair L M U T⁻¹ := by
  let Y := (finiteSpectralTruncation L hL T).comp (U.comp (finiteSpectralTruncation M hM T))
  let P := finiteSpectralTailProjection L hL t
  let Q := finiteSpectralTailProjection M hM t
  have hy : hilbertSchmidtNorm Y ^ 2 ≤ 16 * T ^ 4 * stripPair L M U T⁻¹ :=
    truncated_pair_hs_le hL hM U hT
  have hp : realRank P ≤ 2 * stripTrace L t⁻¹ :=
    finiteSpectralTailProjection_rank_le_twice_positiveTrace hL ht
  have hq : realRank Q ≤ 2 * stripTrace M t⁻¹ :=
    finiteSpectralTailProjection_rank_le_twice_positiveTrace hM ht
  have hlow : traceNorm ((1-P).comp (Y.comp (1-Q))) ≤
      4 * t^2 * (stripTrace L t⁻¹ + stripTrace M t⁻¹) := low_low_link_trace hL hM hu T ht
  have hb := (traceNorm_low_projection Y P Q (truncated_low_projection_norm _ _ _)
    (truncated_low_projection_norm _ _ _) ht).trans (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_right (add_le_add hp hq) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 4))
        (sq_nonneg _))) hlow)
  exact (capNorm_truncated_link hL hM U hT).trans ((add_le_add le_rfl hb).trans_eq (by ring))

end HighDimensionalNeumannPolya
