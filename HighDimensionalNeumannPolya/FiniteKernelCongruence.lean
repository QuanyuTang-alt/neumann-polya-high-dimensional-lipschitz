module

public import HighDimensionalNeumannPolya.FiniteInvolutionSubspace
public import HighDimensionalNeumannPolya.FiniteCommonSignInclusiveCountAverage

/-!
Invertible congruence preserves the actual nullity, as well as the
negative inertia. An inclusive negative count is exactly the strict
count plus that nullity.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K]

omit [CompleteSpace K] in
theorem continuousLinearMap_injective_of_isUnit
    (R : K →L[ℂ] K) (hR : IsUnit R) : Function.Injective R :=
  LinearMap.ker_eq_bot.mp (continuousLinearMap_ker_eq_bot_of_isUnit R hR)

theorem positiveSpectralSubspace_disjoint_ker
    (A : K →L[ℂ] K) (hA : IsSelfAdjoint A) :
    Disjoint (positiveSpectralSubspace A) A.ker := by
  apply Submodule.disjoint_def.mpr
  intro v hv hk
  by_contra hn
  have hp := isPositive_positiveSpectralSubspace A hA ⟨v, hv⟩
    (by intro h; exact hn (congrArg Subtype.val h))
  change A v = 0 at hk
  simp only [hk, inner_zero_right, Complex.zero_re, lt_self_iff_false] at hp

variable [FiniteDimensional ℂ K]

theorem finiteMatrixNegativeCountWithInclusion_eq
    (inclusive : Bool) (A : K →L[ℂ] K) (hA : IsSelfAdjoint A) :
    finiteMatrixNegativeCountWithInclusion inclusive A =
      finiteMatrixNegativeCount A + if inclusive then Module.finrank ℂ A.ker else 0 := by
  cases inclusive
  · simp only [finiteMatrixNegativeCountWithInclusion, boundaryCountSubspace,
      Bool.false_eq_true, ite_false, add_zero]
    rfl
  · change Module.finrank ℂ
      ((positiveSpectralSubspace (-A) ⊔ (-A).ker) : Submodule ℂ K) =
      Module.finrank ℂ (positiveSpectralSubspace (-A)) + Module.finrank ℂ A.ker
    have he := Submodule.finrank_sup_add_finrank_inf_eq
      (positiveSpectralSubspace (-A)) (-A).ker
    rw [(positiveSpectralSubspace_disjoint_ker (-A) hA.neg).eq_bot, finrank_bot,
      add_zero] at he
    have hk : (-A).ker = A.ker := by
      ext v
      change -A v = 0 ↔ A v = 0
      exact neg_eq_zero
    exact he.trans (congrArg
      (fun S : Submodule ℂ K =>
        Module.finrank ℂ (positiveSpectralSubspace (-A)) + Module.finrank ℂ S) hk)

theorem finiteKernelDimension_congruence_le
    (A R : K →L[ℂ] K) (hR : IsUnit R) :
    Module.finrank ℂ (R.adjoint.comp (A.comp R)).ker ≤ Module.finrank ℂ A.ker := by
  let B := R.adjoint.comp (A.comp R)
  have hRi := continuousLinearMap_injective_of_isUnit R hR
  have hRai : Function.Injective R.adjoint :=
    continuousLinearMap_injective_of_isUnit R.adjoint (by
      change IsUnit (star R)
      exact hR.star)
  let F : B.ker →ₗ[ℂ] A.ker :=
    (R.toLinearMap.domRestrict B.ker).codRestrict A.ker (by
      intro v
      change A (R v) = 0
      apply hRai
      have hv : R.adjoint (A (R v)) = 0 := v.property
      simpa only [map_zero] using hv)
  have hi : Function.Injective F := by
    intro v w hvw
    apply Subtype.ext
    apply hRi
    exact congrArg (fun x : A.ker => (x : K)) hvw
  exact LinearMap.finrank_le_finrank_of_injective hi

theorem finiteKernelDimension_invertible_congruence
    (A R : K →L[ℂ] K) (hR : IsUnit R) :
    Module.finrank ℂ (R.adjoint * A * R).ker = Module.finrank ℂ A.ker := by
  have he : R.adjoint * A * R = R.adjoint.comp (A.comp R) := by
    ext v
    rfl
  rw [he]
  apply le_antisymm (finiteKernelDimension_congruence_le A R hR)
  have hRi : IsUnit (Ring.inverse R) := by
    obtain ⟨u, rfl⟩ := hR
    rw [Ring.inverse_unit]
    exact (u⁻¹).isUnit
  have hb := finiteKernelDimension_congruence_le
    (R.adjoint.comp (A.comp R)) (Ring.inverse R) hRi
  have hi : (Ring.inverse R).adjoint.comp
      ((R.adjoint.comp (A.comp R)).comp (Ring.inverse R)) = A := by
    have h₁ : (Ring.inverse R).adjoint * R.adjoint = 1 := by
      change star (Ring.inverse R) * star R = 1
      rw [← star_mul, Ring.mul_inverse_cancel R hR, star_one]
    change (Ring.inverse R).adjoint * (R.adjoint * A * R) * Ring.inverse R = A
    calc
      _ = ((Ring.inverse R).adjoint * R.adjoint) * A * (R * Ring.inverse R) := by
        simp only [mul_assoc]
      _ = A := by rw [h₁, Ring.mul_inverse_cancel R hR, one_mul, mul_one]
  rw [hi] at hb
  exact hb

theorem finiteMatrixNegativeCountWithInclusion_invertible_congruence
    (inclusive : Bool) (A R : K →L[ℂ] K) (hA : IsSelfAdjoint A) (hR : IsUnit R) :
    finiteMatrixNegativeCountWithInclusion inclusive (R.adjoint * A * R) =
      finiteMatrixNegativeCountWithInclusion inclusive A := by
  have hB : IsSelfAdjoint (R.adjoint * A * R) :=
    adjointCompression_isSelfAdjoint A hA R
  rw [finiteMatrixNegativeCountWithInclusion_eq inclusive _ hB,
    finiteMatrixNegativeCountWithInclusion_eq inclusive A hA,
    finiteMatrixNegativeCount_invertible_congruence A hA R hR,
    finiteKernelDimension_invertible_congruence A R hR]

end HighDimensionalNeumannPolya
