module

public import HighDimensionalNeumannPolya.RectangularRank

/-! Trace norm from rank and the operator or Hilbert--Schmidt norm. -/

@[expose] public noncomputable section
open Module
namespace HighDimensionalNeumannPolya

variable {H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [FiniteDimensional ℂ H] [FiniteDimensional ℂ K]

omit [FiniteDimensional ℂ K] in
theorem finiteHS_dim_le (A : H →L[ℂ] K) :
    hilbertSchmidtNorm A ≤ Real.sqrt (finrank ℂ H) * ‖A‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  let b := stdOrthonormalBasis ℂ H
  rw [finiteHS_sq_sum A b, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _i : Fin (finrank ℂ H), ‖A‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [b.norm_eq_one, mul_one] using A.le_opNorm (b i)
    _ = _ := by simp

theorem finiteHS_subtype (S : Submodule ℂ K) :
    hilbertSchmidtNorm S.subtypeL = Real.sqrt (finrank ℂ S) := by
  refine (sq_eq_sq₀ (hilbertSchmidtNorm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [finiteHS_sq_sum _ (stdOrthonormalBasis ℂ S), Real.sq_sqrt (Nat.cast_nonneg _)]
  have h (i : Fin (finrank ℂ S)) : ‖S.subtypeL ((stdOrthonormalBasis ℂ S) i)‖ = 1 :=
    (stdOrthonormalBasis ℂ S).norm_eq_one i
  simp only [h, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]

theorem traceNorm_rank_hs (A : H →L[ℂ] K) :
    traceNorm A ≤ Real.sqrt (realRank A) * hilbertSchmidtNorm A := by
  let S := A.range
  let U := S.subtypeL
  have hn : ‖U.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact U.opNorm_le_bound zero_le_one (fun _ => by simp [U])
  have he : U.comp (U.adjoint.comp A) = A := by
    ext v
    simp only [U, S.adjoint_subtypeL, ContinuousLinearMap.comp_apply]
    exact S.starProjection_eq_self_iff.mpr ⟨v,rfl⟩
  calc
    _ = traceNorm (U.comp (U.adjoint.comp A)) := congrArg traceNorm he.symm
    _ ≤ hilbertSchmidtNorm U * hilbertSchmidtNorm (U.adjoint.comp A) :=
      traceNorm_comp_hilbert _ _
    _ ≤ hilbertSchmidtNorm U * hilbertSchmidtNorm A :=
      mul_le_mul_of_nonneg_left
        ((hilbertSchmidtNorm_comp_left_le (isHilbertSchmidt_of_finiteDimensional_domain A)
          U.adjoint).trans (mul_le_of_le_one_left (hilbertSchmidtNorm_nonneg A) hn))
        (hilbertSchmidtNorm_nonneg _)
    _ = _ := by rw [show U = _ from rfl, finiteHS_subtype]; rfl

omit [FiniteDimensional ℂ K] in
theorem finiteHS_rank_le (A : H →L[ℂ] K) :
    hilbertSchmidtNorm A ≤ Real.sqrt (realRank A) * ‖A‖ := by
  let S := A.range
  let U := S.subtypeL
  have he : U.comp (U.adjoint.comp A) = A := by
    ext v
    simp only [U, S.adjoint_subtypeL, ContinuousLinearMap.comp_apply]
    exact S.starProjection_eq_self_iff.mpr ⟨v,rfl⟩
  have hn : ‖U‖ ≤ 1 := U.opNorm_le_bound zero_le_one (fun _ => by simp [U])
  calc
    _ = hilbertSchmidtNorm (U.comp (U.adjoint.comp A)) := congrArg hilbertSchmidtNorm he.symm
    _ ≤ hilbertSchmidtNorm (U.adjoint.comp A) :=
      (hilbertSchmidtNorm_comp_left_le (isHilbertSchmidt_of_finiteDimensional_domain _)
        U).trans (mul_le_of_le_one_left (hilbertSchmidtNorm_nonneg _) hn)
    _ = hilbertSchmidtNorm (A.adjoint.comp U) := by
      rw [← hilbertSchmidtNorm_adjoint (U.adjoint.comp A),
        ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    _ ≤ Real.sqrt (realRank A) * ‖A.adjoint.comp U‖ := finiteHS_dim_le _
    _ ≤ _ := mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hn).trans_eq
        (ContinuousLinearMap.adjoint.norm_map A))) (Real.sqrt_nonneg _)

theorem traceNorm_rank_op (A : H →L[ℂ] K) : traceNorm A ≤ realRank A * ‖A‖ := by
  refine (traceNorm_rank_hs A).trans
    ((mul_le_mul_of_nonneg_left (finiteHS_rank_le A) (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [← mul_assoc, Real.mul_self_sqrt (realRank_nonneg _)]

theorem traceNorm_rank_weight (A : H →L[ℂ] K) {t : ℝ} (ht : 0 < t) :
    traceNorm A ≤ realRank A * t ^ 2 + hilbertSchmidtNorm A ^ 2 * t⁻¹ ^ 2 := by
  refine (traceNorm_rank_hs A).trans ?_
  have he : Real.sqrt (realRank A) * hilbertSchmidtNorm A =
      (Real.sqrt (realRank A) * t) * (hilbertSchmidtNorm A * t⁻¹) := by field_simp
  rw [he, ← mul_pow, ← Real.sq_sqrt (realRank_nonneg A), Real.sqrt_sq
    (Real.sqrt_nonneg _), ← mul_pow]
  nlinarith [sq_nonneg (Real.sqrt (realRank A)*t - hilbertSchmidtNorm A*t⁻¹)]

end HighDimensionalNeumannPolya
