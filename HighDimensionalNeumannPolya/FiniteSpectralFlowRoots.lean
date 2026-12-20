module

public import HighDimensionalNeumannPolya.FiniteSpectralFlow
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
The singular-time sum embeds injectively in the actual characteristic
roots of `J L`. Every corresponding real eigenvalue is at least one.
The inertia change is therefore bounded by the algebraic square sum.
No normality of `J L` is asserted or assumed.
-/

@[expose] public noncomputable section

open Set Module
open scoped BigOperators

namespace HighDimensionalNeumannPolya

variable {K ι : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [FiniteDimensional ℂ K] [Fintype ι] [DecidableEq ι]

def finiteAlgebraicSquareSum (A : K →L[ℂ] K) : ℝ :=
  ∑ z ∈ A.toLinearMap.charpoly.roots.toFinset,
    (A.toLinearMap.charpoly.rootMultiplicity z : ℝ) * ‖z‖ ^ 2

omit [CompleteSpace K] in
theorem finiteAlgebraicSquareSum_nonneg (A : K →L[ℂ] K) :
    0 ≤ finiteAlgebraicSquareSum A := by
  apply Finset.sum_nonneg
  intro z _
  exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem finiteInvolution_singular_inverse_mem_roots
    (b : Basis ι ℂ K) (J L : K →L[ℂ] K) (hJ2 : J * J = 1) {t : ℝ}
    (ht : t ∈ finiteAffineSingularTimes b J L (⟨⟨J, J, hJ2, hJ2⟩, rfl⟩)) :
    (t⁻¹ : ℂ) ∈ (J * L).toLinearMap.charpoly.roots := by
  have hm := (mem_finiteAffineSingularTimes b J L _ t).mp ht
  apply (Polynomial.mem_roots ((J * L).toLinearMap.charpoly_monic.ne_zero)).mpr
  apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp
  exact involution_affine_singular_hasEigenvalue J L hJ2 hm.2.1.ne' hm.1

theorem finiteInvolution_algebraicMultiplicity_sum_le_squareSum
    (b : Basis ι ℂ K) (J L : K →L[ℂ] K) (hJ2 : J * J = 1) :
    (∑ t ∈ finiteAffineSingularTimes b J L (⟨⟨J, J, hJ2, hJ2⟩, rfl⟩),
        ((J * L).toLinearMap.charpoly.rootMultiplicity (t⁻¹ : ℂ) : ℝ)) ≤
      finiteAlgebraicSquareSum (J * L) := by
  classical
  let S := finiteAffineSingularTimes b J L (⟨⟨J, J, hJ2, hJ2⟩, rfl⟩)
  let f : ℝ → ℂ := fun t => (t⁻¹ : ℂ)
  let w : ℂ → ℝ := fun z =>
    ((J * L).toLinearMap.charpoly.rootMultiplicity z : ℝ) * ‖z‖ ^ 2
  have hfi : Set.InjOn f S := by
    intro u _ v _ huv
    apply Complex.ofReal_injective
    apply inv_injective
    exact huv
  have hsub : S.image f ⊆ (J * L).toLinearMap.charpoly.roots.toFinset := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr (finiteInvolution_singular_inverse_mem_roots b J L hJ2 ht)
  calc
    _ ≤ ∑ t ∈ S, w (f t) := by
      apply Finset.sum_le_sum
      intro t ht
      have hm := (mem_finiteAffineSingularTimes b J L _ t).mp ht
      have hn : 1 ≤ ‖f t‖ := by
        simpa only [f, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hm.2.1] using (one_le_inv₀ hm.2.1).mpr hm.2.2
      have hn2 : 1 ≤ ‖f t‖ ^ 2 := by nlinarith
      exact (mul_one _).symm.trans_le
        (mul_le_mul_of_nonneg_left hn2 (Nat.cast_nonneg _))
    _ = ∑ z ∈ S.image f, w z := (Finset.sum_image hfi).symm
    _ ≤ ∑ z ∈ (J * L).toLinearMap.charpoly.roots.toFinset, w z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro z _ _
      exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    _ = finiteAlgebraicSquareSum (J * L) := rfl

theorem finiteInvolution_inertia_difference_le_algebraicSquareSum
    (inclusive : Bool) (b : Basis ι ℂ K) (J L : K →L[ℂ] K)
    (hJ : IsSelfAdjoint J) (hL : IsSelfAdjoint L) (hJ2 : J * J = 1) :
    |(finiteMatrixNegativeCountWithInclusion inclusive (J - L) : ℝ) -
        finiteMatrixNegativeCount J| ≤ finiteAlgebraicSquareSum (J * L) :=
  (finiteInvolution_inertia_difference_le_algebraicMultiplicity_sum
    inclusive b J L hJ hL hJ2).trans
      (finiteInvolution_algebraicMultiplicity_sum_le_squareSum b J L hJ2)

end HighDimensionalNeumannPolya
