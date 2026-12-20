module

public import HighDimensionalNeumannPolya.PositiveTrace
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
The modulus and polar factor of an actual bounded operator between
complex Hilbert spaces. The polar factor is constructed by extending
the isometry from the range of the modulus to its closure and then
composing with orthogonal projection.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace H] [CompleteSpace K]

def operatorModulus (A : H →L[ℂ] K) : H →L[ℂ] H := CFC.sqrt (A.adjoint.comp A)

theorem operatorModulus_nonneg (A : H →L[ℂ] K) : 0 ≤ operatorModulus A :=
  CFC.sqrt_nonneg _

theorem operatorModulus_selfAdjoint (A : H →L[ℂ] K) : IsSelfAdjoint (operatorModulus A) :=
  (operatorModulus_nonneg A).isSelfAdjoint

theorem operatorModulus_apply_norm (A : H →L[ℂ] K) (x : H) :
    ‖operatorModulus A x‖ = ‖A x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖CFC.sqrt (A.adjoint.comp A) x‖ ^ 2 = ‖A x‖ ^ 2
  rw [← nonnegative_diagonal_eq_sqrt_norm_sq _ (by
    exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.isPositive_adjoint_comp_self A))]
  exact adjoint_comp_self_diagonal A x

def modulusSupport (A : H →L[ℂ] K) : Submodule ℂ H :=
  (operatorModulus A).range.topologicalClosure

instance (A : H →L[ℂ] K) : CompleteSpace (modulusSupport A) :=
  (operatorModulus A).range.isClosed_topologicalClosure.isComplete.completeSpace_coe

def modulusToSupport (A : H →L[ℂ] K) : H →L[ℂ] modulusSupport A :=
  (operatorModulus A).codRestrict (modulusSupport A)
    (fun x => (operatorModulus A).range.le_topologicalClosure
      (LinearMap.mem_range_self _ x))

theorem modulusToSupport_denseRange (A : H →L[ℂ] K) : DenseRange (modulusToSupport A) := by
  change Dense (Set.range (modulusToSupport A))
  rw [Subtype.dense_iff]
  have he : Subtype.val '' Set.range (modulusToSupport A) = Set.range (operatorModulus A) := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨modulusToSupport A z, ⟨z, rfl⟩, rfl⟩
  intro x hx
  change x ∈ closure (Set.range (operatorModulus A)) at hx
  exact (congrArg closure he).symm ▸ hx

theorem modulusToSupport_norm (A : H →L[ℂ] K) (x : H) :
    ‖modulusToSupport A x‖ = ‖A x‖ := operatorModulus_apply_norm A x

def polarIsometry (A : H →L[ℂ] K) : modulusSupport A →ₗᵢ[ℂ] K :=
  A.toLinearMap.extendOfIsometry (modulusToSupport_denseRange A)
    (fun x => (modulusToSupport_norm A x).symm)

theorem polarIsometry_modulusToSupport (A : H →L[ℂ] K) (x : H) :
    polarIsometry A (modulusToSupport A x) = A x :=
  LinearMap.extendOfIsometry_eq _ _ _ x

def polarFactor (A : H →L[ℂ] K) : H →L[ℂ] K :=
  (polarIsometry A).toContinuousLinearMap.comp (modulusSupport A).orthogonalProjectionOnto

theorem polarFactor_modulus (A : H →L[ℂ] K) :
    (polarFactor A).comp (operatorModulus A) = A := by
  ext x
  change polarIsometry A ((modulusSupport A).orthogonalProjectionOnto
    (modulusToSupport A x : H)) = A x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact polarIsometry_modulusToSupport A x

theorem polarFactor_norm_le (A : H →L[ℂ] K) : ‖polarFactor A‖ ≤ 1 := by
  apply (polarFactor A).opNorm_le_bound zero_le_one
  intro x
  change ‖polarIsometry A ((modulusSupport A).orthogonalProjectionOnto x)‖ ≤ 1 * ‖x‖
  rw [LinearIsometry.norm_map, one_mul]
  exact Submodule.norm_orthogonalProjectionOnto_apply_le _ x

theorem polarFactor_adjoint_comp (A : H →L[ℂ] K) :
    (polarFactor A).adjoint.comp A = operatorModulus A := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  change ⟪polarIsometry A ((modulusSupport A).orthogonalProjectionOnto y),
    A x⟫_ℂ = ⟪y, operatorModulus A x⟫_ℂ
  rw [← polarIsometry_modulusToSupport A x]
  rw [LinearIsometry.inner_map_map]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (modulusToSupport A x) y

end HighDimensionalNeumannPolya
