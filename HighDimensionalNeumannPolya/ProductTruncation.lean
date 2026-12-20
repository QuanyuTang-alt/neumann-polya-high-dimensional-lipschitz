module

public import HighDimensionalNeumannPolya.TruncatedDamping
public import HighDimensionalNeumannPolya.CapProjectionEstimate

/-! Truncating the endpoints of a link by spectral projections. -/

@[expose] public noncomputable section
namespace HighDimensionalNeumannPolya

variable {K J : Type}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup J] [InnerProductSpace ℂ J] [CompleteSpace J]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ J]
  {L : K →L[ℂ] K} {M : J →L[ℂ] J}

theorem truncated_hs_le (hL : IsSelfAdjoint L) {T : ℝ} (hT : 0 < T) :
    hilbertSchmidtNorm (finiteSpectralTruncation L hL T) ^ 2 ≤
      4 * T ^ 2 * stripTrace L T⁻¹ := by
  obtain ⟨F, hf, he⟩ := truncated_left_damping hL hT
  rw [he, stripTrace_hs hL (by positivity)]
  have hb := (hilbertSchmidtNorm_comp_left_le
    (isHilbertSchmidt_of_finiteDimensional_domain (signedDampedResolvent L T⁻¹ 1)) F).trans
    (mul_le_mul_of_nonneg_right hf (hilbertSchmidtNorm_nonneg _))
  exact (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hb 2).trans_eq (by ring)

theorem truncated_pair_hs_le (hL : IsSelfAdjoint L) (hM : IsSelfAdjoint M)
    (U : J →L[ℂ] K) {T : ℝ} (hT : 0 < T) :
    hilbertSchmidtNorm ((finiteSpectralTruncation L hL T).comp
      (U.comp (finiteSpectralTruncation M hM T))) ^ 2 ≤
      16 * T ^ 4 * stripPair L M U T⁻¹ := by
  obtain ⟨F, hf, he⟩ := truncated_left_damping hL hT
  obtain ⟨G, hg, he'⟩ := truncated_left_damping hM hT
  have he'' := congrArg ContinuousLinearMap.adjoint he'
  rw [(finiteSpectralTruncation_isSelfAdjoint _ _ _).adjoint_eq,
    ContinuousLinearMap.adjoint_comp] at he''
  let Y := (signedDampedResolvent L T⁻¹ 1).comp (U.comp (signedDampedResolvent M T⁻¹ 1).adjoint)
  have hY : (finiteSpectralTruncation L hL T).comp
      (U.comp (finiteSpectralTruncation M hM T)) = F.comp (Y.comp G.adjoint) := by
    simp only [he,he'',Y,ContinuousLinearMap.comp_assoc]
  rw [stripPair_hs hL hM U (by positivity), hY]
  have hg' : ‖G.adjoint‖ ≤ 2*T := by rwa [ContinuousLinearMap.adjoint.norm_map]
  have hb := (finiteHS_sandwich Y F G.adjoint).trans
    (mul_le_mul hf (mul_le_mul_of_nonneg_right hg' (hilbertSchmidtNorm_nonneg _))
      (mul_nonneg (norm_nonneg _) (hilbertSchmidtNorm_nonneg _)) (by positivity))
  change _ ≤ 16 * T ^ 4 * hilbertSchmidtNorm Y ^ 2
  exact (pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hb 2).trans_eq (by ring)

theorem truncated_left_projection (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (T : ℝ) :
    (1 - finiteSpectralTailProjection L hL T).comp L = finiteSpectralTruncation L hL T := by
  rw [← ContinuousLinearMap.mul_def, sub_mul, one_mul, finiteSpectralTruncation, mul_sub,
    mul_one, finiteSpectralTruncation_commutes]

theorem capNorm_truncated_link (hL : IsSelfAdjoint L) (hM : IsSelfAdjoint M)
    (U : J →L[ℂ] K) {T : ℝ} (hT : 0 < T) :
    capNorm (L.comp (U.comp M)) ≤
      2 * stripTrace L T⁻¹ + 2 * stripTrace M T⁻¹ +
      traceNorm ((finiteSpectralTruncation L hL T).comp
        (U.comp (finiteSpectralTruncation M hM T))) := by
  apply (capNorm_high_projection _ (finiteSpectralTailProjection L hL T)
    (finiteSpectralTailProjection M hM T)).trans
  refine add_le_add (add_le_add (finiteSpectralTailProjection_rank_le_twice_positiveTrace hL hT)
    (finiteSpectralTailProjection_rank_le_twice_positiveTrace hM hT)) ?_
  rw [← truncated_left_projection L hL T]
  simp only [ContinuousLinearMap.comp_assoc, finiteSpectralTruncation, ContinuousLinearMap.mul_def]
  exact le_rfl

end HighDimensionalNeumannPolya
