module

public import HighDimensionalNeumannPolya.FiniteSpectralTailProjection

/-!
The actual spectral truncation is `L (1 - P)` with `P` the orthogonal
projection onto eigenvectors with absolute eigenvalue greater than `T`.
It keeps precisely the complementary eigenvalues and has norm at most `T`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [FiniteDimensional ℂ K]

theorem finiteSpectralTailProjection_apply_eigenvector
    (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (T : ℝ)
    (i : Fin (Module.finrank ℂ K)) :
    finiteSpectralTailProjection L hL T (hL.isSymmetric.eigenvectorBasis rfl i) =
      if T < |finiteSelfAdjointEigenvalues L hL i| then
        hL.isSymmetric.eigenvectorBasis rfl i else 0 := by
  classical
  let b := hL.isSymmetric.eigenvectorBasis rfl
  let S := finiteSpectralTailSubspace L hL T
  change S.starProjection (b i) = if T < |finiteSelfAdjointEigenvalues L hL i| then b i else 0
  by_cases hi : T < |finiteSelfAdjointEigenvalues L hL i|
  · rw [ite_eq_left hi]
    apply S.starProjection_eq_self_iff.mpr
    exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  · rw [ite_eq_right hi]
    apply S.starProjection_apply_eq_zero_iff.mpr
    apply (S.mem_orthogonal' (b i)).mpr
    have hspan : S ≤ (innerSL ℂ (b i)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change ⟪b i, b j.val⟫_ℂ = 0
      exact b.inner_eq_zero (fun hij => hi (hij ▸ j.prop))
    intro w hw
    exact hspan hw

def finiteSpectralTruncation (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (T : ℝ) :
    K →L[ℂ] K :=
  L * (1 - finiteSpectralTailProjection L hL T)

def finiteTruncatedEigenvalue (L : K →L[ℂ] K) (hL : IsSelfAdjoint L)
    (T : ℝ) (i : Fin (Module.finrank ℂ K)) : ℝ :=
  if T < |finiteSelfAdjointEigenvalues L hL i| then 0 else
    finiteSelfAdjointEigenvalues L hL i

theorem finiteSpectralTruncation_apply_eigenvector
    (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (T : ℝ)
    (i : Fin (Module.finrank ℂ K)) :
    finiteSpectralTruncation L hL T (hL.isSymmetric.eigenvectorBasis rfl i) =
      (finiteTruncatedEigenvalue L hL T i : ℂ) • hL.isSymmetric.eigenvectorBasis rfl i := by
  classical
  simp only [finiteSpectralTruncation, mul_apply_eq_comp, sub_apply, one_apply_eq_self,
    finiteSpectralTailProjection_apply_eigenvector, finiteTruncatedEigenvalue]
  split_ifs
  · simp
  · rw [sub_zero]
    exact hL.isSymmetric.apply_eigenvectorBasis rfl i

theorem finiteTruncatedEigenvalue_abs_le
    (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) {T : ℝ} (hT : 0 ≤ T)
    (i : Fin (Module.finrank ℂ K)) :
    |finiteTruncatedEigenvalue L hL T i| ≤ T := by
  classical
  unfold finiteTruncatedEigenvalue
  split_ifs with hi
  · simpa using hT
  · exact le_of_not_gt hi

theorem finiteSpectralTruncation_repr_apply
    (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (T : ℝ) (x : K)
    (i : Fin (Module.finrank ℂ K)) :
    (hL.isSymmetric.eigenvectorBasis rfl).repr (finiteSpectralTruncation L hL T x) i =
      (finiteTruncatedEigenvalue L hL T i : ℂ) *
        (hL.isSymmetric.eigenvectorBasis rfl).repr x i := by
  let b := hL.isSymmetric.eigenvectorBasis rfl
  have hx : finiteSpectralTruncation L hL T x =
      ∑ j, ((finiteTruncatedEigenvalue L hL T j : ℂ) * b.repr x j) • b j := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j _
    change b.repr x j • finiteSpectralTruncation L hL T
      (hL.isSymmetric.eigenvectorBasis rfl j) = _
    rw [finiteSpectralTruncation_apply_eigenvector, smul_smul]
    rw [mul_comm]
  rw [hx, b.repr_apply_apply]
  exact b.orthonormal.inner_right_fintype _ i

theorem finiteSpectralTruncation_norm_le
    (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) {T : ℝ} (hT : 0 ≤ T) :
    ‖finiteSpectralTruncation L hL T‖ ≤ T := by
  let b := hL.isSymmetric.eigenvectorBasis rfl
  apply (finiteSpectralTruncation L hL T).opNorm_le_bound hT
  intro x
  have hsq : ‖finiteSpectralTruncation L hL T x‖ ^ 2 ≤ T ^ 2 * ‖x‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← b.repr_apply_apply, finiteSpectralTruncation_repr_apply, norm_mul,
      mul_pow, Complex.norm_real, Real.norm_eq_abs, b.repr_apply_apply]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (finiteTruncatedEigenvalue_abs_le L hL hT i) 2)
      (sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hT (norm_nonneg x))).mp
  simpa only [mul_pow] using hsq

theorem finiteSpectralTruncation_commutes
    (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (T : ℝ) :
    L * finiteSpectralTailProjection L hL T =
      finiteSpectralTailProjection L hL T * L := by
  let b := hL.isSymmetric.eigenvectorBasis rfl
  apply ContinuousLinearMap.ext
  intro x
  conv_lhs => rw [← b.sum_repr x]
  conv_rhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, mul_apply_eq_comp]
  apply Finset.sum_congr rfl
  intro i _
  have hLi : L (b i) = (finiteSelfAdjointEigenvalues L hL i : ℂ) • b i :=
    hL.isSymmetric.apply_eigenvectorBasis rfl i
  have hPi := finiteSpectralTailProjection_apply_eigenvector L hL T i
  change finiteSpectralTailProjection L hL T (b i) =
    (if T < |finiteSelfAdjointEigenvalues L hL i| then b i else 0) at hPi
  rw [hLi, map_smul, hPi]
  split_ifs
  · rw [hLi]
  · simp

theorem finiteSpectralTruncation_isSelfAdjoint
    (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (T : ℝ) :
    IsSelfAdjoint (finiteSpectralTruncation L hL T) := by
  change star (L * (1 - finiteSpectralTailProjection L hL T)) =
    L * (1 - finiteSpectralTailProjection L hL T)
  rw [star_mul, star_sub, star_one, hL.star_eq,
    (finiteSpectralTailProjection_isSelfAdjoint L hL T).star_eq, sub_mul, mul_sub,
    one_mul, mul_one, finiteSpectralTruncation_commutes]

theorem finiteSpectralTruncation_error_rank_le
    (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) (T : ℝ) :
    Module.finrank ℂ (L - finiteSpectralTruncation L hL T).range ≤
      finiteAbsoluteSpectralCount L hL T := by
  have he : L - finiteSpectralTruncation L hL T =
      L.comp (finiteSpectralTailProjection L hL T) := by
    simp only [finiteSpectralTruncation, mul_sub, mul_one]
    abel
  rw [he]
  calc
    _ ≤ Module.finrank ℂ (finiteSpectralTailProjection L hL T).range :=
      by
        change Module.finrank ℂ
          (LinearMap.range (L.toLinearMap.comp
            (finiteSpectralTailProjection L hL T).toLinearMap)) ≤ _
        rw [LinearMap.range_comp]
        exact Submodule.finrank_map_le _ _
    _ = _ := by rw [finiteSpectralTailProjection_range, finiteSpectralTailSubspace_finrank]

end HighDimensionalNeumannPolya
