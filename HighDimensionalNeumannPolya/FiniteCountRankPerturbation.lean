module

public import HighDimensionalNeumannPolya.FiniteSpectralCountMeasurability

/-!
A finite rank perturbation changes the actual strict negative count
by at most its rank. The proof embeds the perturbed negative subspace
into the old negative subspace plus the range of the perturbation,
using the actual orthogonal projection and quadratic forms.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [FiniteDimensional ℂ K]

theorem finiteMatrixNegativeCount_le_add_rank_difference
    (A B : K →L[ℂ] K) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    finiteMatrixNegativeCount B ≤
      finiteMatrixNegativeCount A + Module.finrank ℂ (B - A).range := by
  let S := positiveSpectralSubspace (-B)
  let R := positiveSpectralSubspace (-A)
  let Y := B - A
  let F : S →ₗ[ℂ] R × Y.range :=
    (R.orthogonalProjectionOnto.domRestrict S).toLinearMap.prod
      (Y.toLinearMap.rangeRestrict.domRestrict S)
  have hinj : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro u hu
    have hP : R.orthogonalProjectionOnto (u : K) = 0 := congrArg Prod.fst hu
    have hY : Y (u : K) = 0 := congrArg (fun z : R × Y.range => (z.2 : K)) hu
    have hBA : B (u : K) = A (u : K) :=
      sub_eq_zero.mp (by simpa only [Y, sub_apply] using hY)
    have ho : (u : K) ∈ Rᗮ := R.orthogonalProjectionOnto_eq_zero_iff.mp hP
    by_contra hn
    have hp := isPositive_positiveSpectralSubspace (-B) hB.neg u hn
    have hnp := nonpos_on_positiveSpectralSubspace_orthogonal (-A) hA.neg ho
    change 0 < (⟪(u : K), -B (u : K)⟫_ℂ).re at hp
    rw [hBA] at hp
    exact (not_lt_of_ge hnp) hp
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_prod, S, R, Y, finiteMatrixNegativeCount] using hd

theorem finiteMatrixNegativeCount_abs_difference_le_rank
    (A B : K →L[ℂ] K) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    |(finiteMatrixNegativeCount B : ℝ) - finiteMatrixNegativeCount A| ≤
      (Module.finrank ℂ (B - A).range : ℝ) := by
  have h₁ := finiteMatrixNegativeCount_le_add_rank_difference A B hA hB
  have h₂ := finiteMatrixNegativeCount_le_add_rank_difference B A hB hA
  have hr : (A - B).range = (B - A).range := by
    rw [← neg_sub B A]
    exact LinearMap.range_neg _
  rw [hr] at h₂
  have h₁r : (finiteMatrixNegativeCount B : ℝ) ≤
      finiteMatrixNegativeCount A + (Module.finrank ℂ (B - A).range : ℝ) := by
    exact_mod_cast h₁
  have h₂r : (finiteMatrixNegativeCount A : ℝ) ≤
      finiteMatrixNegativeCount B + (Module.finrank ℂ (B - A).range : ℝ) := by
    exact_mod_cast h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end HighDimensionalNeumannPolya
