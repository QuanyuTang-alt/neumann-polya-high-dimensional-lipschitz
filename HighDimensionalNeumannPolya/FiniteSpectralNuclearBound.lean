module

public import HighDimensionalNeumannPolya.FiniteSpectralFlowRoots
public import HighDimensionalNeumannPolya.FiniteSquareDiagonalBasis
public import HighDimensionalNeumannPolya.FiniteNuclearDiagonal

/-!
For every finite complex operator, including nonnormal operators,
the algebraic square sum is bounded by the nuclear norm of its square.
Consequently the actual involution inertia change has this bound.
-/

@[expose] public noncomputable section

open Module Polynomial
open scoped InnerProductSpace BigOperators

namespace HighDimensionalNeumannPolya

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [FiniteDimensional ℂ K]

omit [CompleteSpace K] in
theorem finiteAlgebraicSquareSum_eq_roots_sum (A : K →L[ℂ] K) :
    finiteAlgebraicSquareSum A =
      (A.toLinearMap.charpoly.roots.map (fun z => ‖z‖ ^ 2)).sum := by
  classical
  rw [finiteAlgebraicSquareSum, Finset.sum_multiset_map_count]
  simp only [Polynomial.count_roots, nsmul_eq_mul]

theorem finiteAlgebraicSquareSum_le_traceNorm_square (A : K →L[ℂ] K) :
    finiteAlgebraicSquareSum A ≤ traceNorm (A ^ 2) := by
  obtain ⟨n, b, ν, hcp, hd⟩ := finite_exists_square_diagonal_basis A
  have hr : A.toLinearMap.charpoly.roots = Finset.univ.val.map ν := by
    rw [hcp]
    change (Finset.univ.val.map ((fun z : ℂ => X - C z) ∘ ν)).prod.roots = _
    rw [← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]
  calc
    _ = ∑ i, ‖ν i‖ ^ 2 := by
      rw [finiteAlgebraicSquareSum_eq_roots_sum, hr, Multiset.map_map]
      rfl
    _ = ∑ i, ‖⟪b i, (A ^ 2) (b i)⟫_ℂ‖ := by simp only [hd, norm_pow]
    _ ≤ _ := sum_norm_orthonormal_diagonal_le_traceNorm (A ^ 2)
      (isTraceClass_of_finiteDimensional_domain _) b b.orthonormal

theorem finiteInvolution_inertia_difference_le_traceNorm_square
    (inclusive : Bool) (J L : K →L[ℂ] K)
    (hJ : IsSelfAdjoint J) (hL : IsSelfAdjoint L) (hJ2 : J * J = 1) :
    |(finiteMatrixNegativeCountWithInclusion inclusive (J - L) : ℝ) -
        finiteMatrixNegativeCount J| ≤ traceNorm ((J * L) ^ 2) :=
  (finiteInvolution_inertia_difference_le_algebraicSquareSum inclusive
    (stdOrthonormalBasis ℂ K).toBasis J L hJ hL hJ2).trans
      (finiteAlgebraicSquareSum_le_traceNorm_square (J * L))

end HighDimensionalNeumannPolya
