module

public import HighDimensionalNeumannPolya.FiniteCompressedTruncationCount

/-!
The finite negative spectral count decreases under arbitrary
compression and is invariant under an invertible congruence.
The proof uses the actual orthogonal projection to the negative
subspace and the adjoint quadratic form identity.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {K V : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ K] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem finiteMatrixNegativeCount_adjointCompression_le
    (A : K →L[ℂ] K) (hA : IsSelfAdjoint A) (R : V →L[ℂ] K) :
    finiteMatrixNegativeCount (R.adjoint.comp (A.comp R)) ≤
      finiteMatrixNegativeCount A := by
  let B := R.adjoint.comp (A.comp R)
  let S := positiveSpectralSubspace (-B)
  let U := positiveSpectralSubspace (-A)
  let F := (U.orthogonalProjectionOnto.comp R).domRestrict S
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have hP : U.orthogonalProjectionOnto (R u) = 0 := hu
    have ho : R u ∈ Uᗮ := U.orthogonalProjectionOnto_eq_zero_iff.mp hP
    by_contra hn
    have hp := isPositive_positiveSpectralSubspace (-B)
      (adjointCompression_isSelfAdjoint A hA R).neg u hn
    have hnp := nonpos_on_positiveSpectralSubspace_orthogonal (-A) hA.neg ho
    change 0 < (⟪(u : V), -R.adjoint (A (R u))⟫_ℂ).re at hp
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
      ← inner_neg_right] at hp
    exact (not_lt_of_ge hnp) hp
  exact LinearMap.finrank_le_finrank_of_injective hinj

theorem finiteMatrixNegativeCount_invertible_congruence
    (A : K →L[ℂ] K) (hA : IsSelfAdjoint A) (R : K →L[ℂ] K) (hR : IsUnit R) :
    finiteMatrixNegativeCount (R.adjoint * A * R) = finiteMatrixNegativeCount A := by
  have he : R.adjoint * A * R = R.adjoint.comp (A.comp R) := by
    ext x
    rfl
  rw [he]
  apply le_antisymm (finiteMatrixNegativeCount_adjointCompression_le A hA R)
  have hb := finiteMatrixNegativeCount_adjointCompression_le (R.adjoint.comp (A.comp R))
    (adjointCompression_isSelfAdjoint A hA R) (Ring.inverse R)
  have hi : (Ring.inverse R).adjoint.comp
      ((R.adjoint.comp (A.comp R)).comp (Ring.inverse R)) = A := by
    have h₁ : (Ring.inverse R).adjoint * R.adjoint = 1 := by
      change star (Ring.inverse R) * star R = 1
      rw [← star_mul, Ring.mul_inverse_cancel R hR, star_one]
    have h₂ := Ring.mul_inverse_cancel R hR
    change (Ring.inverse R).adjoint * (R.adjoint * A * R) * Ring.inverse R = A
    calc
      _ = ((Ring.inverse R).adjoint * R.adjoint) * A * (R * Ring.inverse R) := by
        simp only [mul_assoc]
      _ = A := by rw [h₁, h₂, one_mul, mul_one]
  rw [hi] at hb
  exact hb

end HighDimensionalNeumannPolya
