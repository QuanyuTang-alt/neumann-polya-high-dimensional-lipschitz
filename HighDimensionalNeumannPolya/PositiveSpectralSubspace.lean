module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.ENat.Basic

/-!
The strict positive spectral subspace of a bounded self-adjoint operator.
It is the closure of the range of its continuous positive part. This
construction and its index characterization do not require compactness,
an eigenbasis, or a discrete spectrum.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace

namespace HighDimensionalNeumannPolya

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Dimension with all infinite cardinal dimensions mapped to infinity. -/
def extendedDimension (S : Submodule ℂ H) : ℕ∞ := (Module.rank ℂ S).toENat

/-- Strict positivity of the real quadratic form of a bounded operator. -/
def IsOperatorPositiveSubspace (A : H →L[ℂ] H) (S : Submodule ℂ H) : Prop :=
  ∀ u : S, u ≠ 0 → 0 < (⟪(u : H), A u⟫_ℂ).re

/-- The finite-dimensional variational positive index, possibly infinite. -/
def operatorPositiveIndex (A : H →L[ℂ] H) : ℕ∞ :=
  sSup {n | ∃ S : Submodule ℂ H, FiniteDimensional ℂ S ∧
    n = (Module.finrank ℂ S : ℕ∞) ∧ IsOperatorPositiveSubspace A S}

/-- The strict positive spectral subspace, defined by continuous calculus. -/
def positiveSpectralSubspace (A : H →L[ℂ] H) : Submodule ℂ H :=
  A⁺.range.topologicalClosure

instance (A : H →L[ℂ] H) : CompleteSpace (positiveSpectralSubspace A) :=
  A⁺.range.isClosed_topologicalClosure.isComplete.completeSpace_coe

theorem positiveSpectralSubspace_orthogonal (A : H →L[ℂ] H) :
    (positiveSpectralSubspace A)ᗮ = A⁺.ker := by
  rw [positiveSpectralSubspace, Submodule.orthogonal_closure,
    ContinuousLinearMap.orthogonal_range]
  rw [(ContinuousLinearMap.nonneg_iff_isPositive.mp
    (CFC.posPart_nonneg A)).isSymmetric.clm_adjoint_eq]

theorem negPart_eq_zero_on_positiveSpectralSubspace (A : H →L[ℂ] H)
    {u : H} (hu : u ∈ positiveSpectralSubspace A) : A⁻ u = 0 := by
  have h : A⁺.range ≤ A⁻.ker := by
    rintro _ ⟨v, rfl⟩
    change A⁻ (A⁺ v) = 0
    exact congrArg (fun T : H →L[ℂ] H => T v) (CFC.negPart_mul_posPart A)
  exact A⁺.range.topologicalClosure_minimal h A⁻.isClosed_ker hu

theorem positive_operator_inner_eq_zero_iff (B : H →L[ℂ] H) (hB : 0 ≤ B) (u : H) :
    (⟪u, B u⟫_ℂ).re = 0 ↔ B u = 0 := by
  have hR := (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (CFC.sqrt_nonneg B)).isSymmetric
  have hid : ⟪u, B u⟫_ℂ = ⟪CFC.sqrt B u, CFC.sqrt B u⟫_ℂ := by
    have hv : B u = CFC.sqrt B (CFC.sqrt B u) :=
      congrArg (fun T : H →L[ℂ] H => T u) (CFC.sqrt_mul_sqrt_self B hB).symm
    rw [hv]
    exact (hR u (CFC.sqrt B u)).symm
  constructor
  · intro h
    rw [hid] at h
    have hz : CFC.sqrt B u = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      apply Complex.ext
      · exact h
      · exact inner_self_im (𝕜 := ℂ) (CFC.sqrt B u)
    rw [← CFC.sqrt_mul_sqrt_self B hB]
    change CFC.sqrt B (CFC.sqrt B u) = 0
    rw [hz, map_zero]
  · intro h
    simp [h]

theorem isPositive_positiveSpectralSubspace (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) :
    IsOperatorPositiveSubspace A (positiveSpectralSubspace A) := by
  intro u hu
  have hn := negPart_eq_zero_on_positiveSpectralSubspace A u.property
  have hform : ⟪(u : H), A u⟫_ℂ = ⟪(u : H), A⁺ u⟫_ℂ := by
    have hv : A (u : H) = A⁺ u - A⁻ u :=
      congrArg (fun T : H →L[ℂ] H => T (u : H)) (CFC.posPart_sub_negPart A hA).symm
    rw [hv, hn, sub_zero]
  rw [hform]
  have hB : A⁺.IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.posPart_nonneg A)
  refine lt_of_le_of_ne (hB.re_inner_nonneg_right u) ?_
  intro h
  have hz : A⁺ (u : H) = 0 :=
    (positive_operator_inner_eq_zero_iff A⁺ (CFC.posPart_nonneg A) u).mp h.symm
  have ho : (u : H) ∈ (positiveSpectralSubspace A)ᗮ := by
    rw [positiveSpectralSubspace_orthogonal]
    exact hz
  have hu0 : (u : H) = 0 :=
    (inner_self_eq_zero (𝕜 := ℂ)).mp
      ((Submodule.mem_orthogonal _ _).mp ho u u.property)
  exact hu (Subtype.ext hu0)

theorem nonpos_on_positiveSpectralSubspace_orthogonal (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) {u : H} (hu : u ∈ (positiveSpectralSubspace A)ᗮ) :
    (⟪u, A u⟫_ℂ).re ≤ 0 := by
  have hz : A⁺ u = 0 := by
    rw [positiveSpectralSubspace_orthogonal] at hu
    exact hu
  rw [← CFC.posPart_sub_negPart A hA]
  change (⟪u, A⁺ u - A⁻ u⟫_ℂ).re ≤ 0
  rw [hz, zero_sub, inner_neg_right, Complex.neg_re]
  exact neg_nonpos.mpr ((ContinuousLinearMap.nonneg_iff_isPositive.mp
    (CFC.negPart_nonneg A)).re_inner_nonneg_right u)

/-- Projection to the positive spectral subspace is injective on every
strictly positive subspace, with no finite-dimensional assumption. -/
theorem positive_projection_injective (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (S : Submodule ℂ H) (hS : IsOperatorPositiveSubspace A S) :
    Function.Injective ((positiveSpectralSubspace A).orthogonalProjectionOnto.domRestrict S) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  by_contra hn
  have ho : (u : H) ∈ (positiveSpectralSubspace A)ᗮ :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hu
  exact (not_lt_of_ge (nonpos_on_positiveSpectralSubspace_orthogonal A hA ho)) (hS u hn)

theorem positive_index_le_spectral_dimension (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) :
    operatorPositiveIndex A ≤ extendedDimension (positiveSpectralSubspace A) := by
  apply sSup_le
  rintro n ⟨S, hfin, rfl, hS⟩
  let : FiniteDimensional ℂ S := hfin
  have hr := LinearMap.rank_le_of_injective
    ((positiveSpectralSubspace A).orthogonalProjectionOnto.domRestrict S).toLinearMap
    (positive_projection_injective A hA S hS)
  change (Module.finrank ℂ S : ℕ∞) ≤ Cardinal.toENat _
  rw [Cardinal.natCast_le_toENat, Module.finrank_eq_rank]
  exact hr

/-- Every finite dimension below the spectral dimension is attained by
an actual positive subspace, also when the spectral dimension is infinite. -/
theorem exists_positive_subspace_of_le_spectral_dimension
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) {n : ℕ}
    (hn : (n : ℕ∞) ≤ extendedDimension (positiveSpectralSubspace A)) :
    ∃ S : Submodule ℂ H, FiniteDimensional ℂ S ∧
      Module.finrank ℂ S = n ∧ IsOperatorPositiveSubspace A S := by
  have hr : (n : Cardinal) ≤ Module.rank ℂ (positiveSpectralSubspace A) :=
    Cardinal.natCast_le_toENat.mp hn
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hr
  let w : Fin n → H := fun i => (v i : H)
  have hw : LinearIndependent ℂ w :=
    hv.map' (positiveSpectralSubspace A).subtype
      (LinearMap.ker_eq_bot.mpr (positiveSpectralSubspace A).subtype_injective)
  let S := Submodule.span ℂ (Set.range w)
  have hfin : FiniteDimensional ℂ S :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  have hdim : Module.finrank ℂ S = n := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hw
  have hle : S ≤ positiveSpectralSubspace A :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (v i).property)
  refine ⟨S, hfin, hdim, fun u hu => ?_⟩
  exact isPositive_positiveSpectralSubspace A hA ⟨u.val, hle u.property⟩
    (by
      intro hz
      exact hu (Subtype.ext
        (congrArg (fun v : positiveSpectralSubspace A => (v : H)) hz)))

/-- Exact equality of the finite-dimensional form index and the dimension
of the strict positive spectral subspace. -/
theorem operatorPositiveIndex_eq_spectral_dimension
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    operatorPositiveIndex A = extendedDimension (positiveSpectralSubspace A) := by
  apply le_antisymm (positive_index_le_spectral_dimension A hA)
  apply ENat.forall_natCast_le_iff_le.mp
  intro n hn
  obtain ⟨S, hfin, hdim, hS⟩ :=
    exists_positive_subspace_of_le_spectral_dimension A hA hn
  apply le_sSup
  exact ⟨S, hfin, by rw [hdim], hS⟩

end HighDimensionalNeumannPolya
