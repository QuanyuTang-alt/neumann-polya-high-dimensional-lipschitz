module

public import HighDimensionalNeumannPolya.FiniteCompressedSpectralTail
public import HighDimensionalNeumannPolya.NonpositiveSpectralEigenvectors
public import HighDimensionalNeumannPolya.FiniteNegativeCountOrder

/-!
Actual finite positive and negative spectral dimensions equal the
cardinality of the corresponding eigenvectors in any orthonormal
eigenbasis. The strict absolute tail is the negative count of
`T² - L²`, so its definition does not depend on a measurable choice
of eigenvectors.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {K ι : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [FiniteDimensional ℂ K] [Fintype ι]

omit [FiniteDimensional ℂ K] in
theorem positiveSpectralProjection_apply_eigenvector
    (A : K →L[ℂ] K) (hA : IsSelfAdjoint A) {ν : ℝ} {v : K}
    (hv : A v = (ν : ℂ) • v) :
    (positiveSpectralSubspace A).starProjection v = if 0 < ν then v else 0 := by
  classical
  by_cases hν : 0 < ν
  · rw [ite_eq_left hν]
    exact (positiveSpectralSubspace A).starProjection_eq_self_iff.mpr
      (positiveSpectralSubspace_eigenvector_mem A hA hν hv)
  · rw [ite_eq_right hν]
    exact (positiveSpectralSubspace A).starProjection_apply_eq_zero_iff.mpr
      (positiveSpectralSubspace_eigenvector_orthogonal A hA (le_of_not_gt hν) hv)

omit [FiniteDimensional ℂ K] in
theorem positiveSpectralSubspace_eq_span_eigenbasis
    (A : K →L[ℂ] K) (hA : IsSelfAdjoint A)
    (b : OrthonormalBasis ι ℂ K) (ν : ι → ℝ)
    (hb : ∀ i, A (b i) = (ν i : ℂ) • b i) :
    positiveSpectralSubspace A = Submodule.span ℂ
      (Set.range fun i : {i : ι // 0 < ν i} => b i.val) := by
  classical
  let S := Submodule.span ℂ (Set.range fun i : {i : ι // 0 < ν i} => b i.val)
  apply le_antisymm
  · intro x hx
    have he : (positiveSpectralSubspace A).starProjection x = x :=
      (positiveSpectralSubspace A).starProjection_eq_self_iff.mpr hx
    rw [← he, ← b.sum_repr x, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul, positiveSpectralProjection_apply_eigenvector A hA (hb i)]
    split_ifs with hi
    · exact S.smul_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · simp
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact positiveSpectralSubspace_eigenvector_mem A hA i.prop (hb i.val)

omit [FiniteDimensional ℂ K] in
theorem positiveSpectralSubspace_finrank_eq_eigenbasis_card
    (A : K →L[ℂ] K) (hA : IsSelfAdjoint A)
    (b : OrthonormalBasis ι ℂ K) (ν : ι → ℝ)
    (hb : ∀ i, A (b i) = (ν i : ℂ) • b i) :
    Module.finrank ℂ (positiveSpectralSubspace A) =
      (Finset.univ.filter fun i => 0 < ν i).card := by
  classical
  rw [positiveSpectralSubspace_eq_span_eigenbasis A hA b ν hb]
  have hi : LinearIndependent ℂ (fun i : {i : ι // 0 < ν i} => b i.val) := by
    simpa only [Function.comp_def, OrthonormalBasis.coe_toBasis] using
      b.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [finrank_span_eq_card hi]
  simp [Fintype.card_subtype]

omit [FiniteDimensional ℂ K] in
theorem finiteMatrixNegativeCount_eq_eigenbasis_card
    (A : K →L[ℂ] K) (hA : IsSelfAdjoint A)
    (b : OrthonormalBasis ι ℂ K) (ν : ι → ℝ)
    (hb : ∀ i, A (b i) = (ν i : ℂ) • b i) :
    finiteMatrixNegativeCount A = (Finset.univ.filter fun i => ν i < 0).card := by
  unfold finiteMatrixNegativeCount
  have he := positiveSpectralSubspace_finrank_eq_eigenbasis_card (-A) hA.neg b
    (fun i => -ν i) (fun i => by simp only [neg_apply, hb i, Complex.ofReal_neg,
      neg_smul])
  simpa only [neg_pos] using he

theorem finiteAbsoluteSpectralCount_eq_negativeCount_square
    (L : K →L[ℂ] K) (hL : IsSelfAdjoint L) {T : ℝ} (hT : 0 ≤ T) :
    finiteAbsoluteSpectralCount L hL T =
      finiteMatrixNegativeCount ((T ^ 2 : ℂ) • 1 - L * L) := by
  classical
  let b := hL.isSymmetric.eigenvectorBasis rfl
  let ν := finiteSelfAdjointEigenvalues L hL
  have hA : IsSelfAdjoint ((T ^ 2 : ℂ) • (1 : K →L[ℂ] K) - L * L) := by
    exact ((show IsSelfAdjoint (T ^ 2 : ℂ) by simp [isSelfAdjoint_iff]).smul
      (IsSelfAdjoint.one _)).sub (by simpa only [pow_two] using hL.pow 2)
  have hb : ∀ i, ((T ^ 2 : ℂ) • (1 : K →L[ℂ] K) - L * L) (b i) =
      ((T ^ 2 - ν i ^ 2 : ℝ) : ℂ) • b i := by
    intro i
    have hi : L (b i) = (ν i : ℂ) • b i :=
      hL.isSymmetric.apply_eigenvectorBasis rfl i
    simp only [sub_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp,
      hi, map_smul, smul_smul, Complex.ofReal_sub, pow_two]
    module
  rw [finiteMatrixNegativeCount_eq_eigenbasis_card _ hA b _ hb]
  unfold finiteAbsoluteSpectralCount
  congr 1
  apply Finset.filter_congr
  intro i _
  change T < |ν i| ↔ T ^ 2 - ν i ^ 2 < 0
  rw [sub_neg]
  simpa only [sq_abs] using (sq_lt_sq₀ hT (abs_nonneg (ν i))).symm

end HighDimensionalNeumannPolya
