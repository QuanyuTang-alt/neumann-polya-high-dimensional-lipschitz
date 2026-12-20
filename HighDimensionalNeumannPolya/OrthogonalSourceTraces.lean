module

public import HighDimensionalNeumannPolya.OrthogonalDomainGeometry
public import HighDimensionalNeumannPolya.ScalarCoefficientContexts

/-!
Orthogonal covariance of the actual position and damped kernels and of
literal scalar source words. Genuine relative traces are invariant
under simultaneous rotation of the domain and every coefficient.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {β : Type*} {d : ℕ}

theorem orthogonalDomain_inverse (A : Point d ≃ₗᵢ[ℝ] Point d) (Ω : Opens (Point d)) :
    orthogonalDomain A (orthogonalDomain A.symm Ω) = Ω := by
  apply SetLike.coe_injective
  ext x
  change A.symm (A x) ∈ (Ω : Set (Point d)) ↔ x ∈ (Ω : Set (Point d))
  rw [A.symm_apply_apply]

theorem orthogonalPullback_positionProjection (A : Point d ≃ₗᵢ[ℝ] Point d)
    (Ω : Opens (Point d)) :
    orthogonalPullback A * positionProjection Ω =
      positionProjection (orthogonalDomain A Ω) * orthogonalPullback A := by
  have hm : (positionSymbol Ω).orthogonalPullback A =
      positionSymbol (orthogonalDomain A Ω) := by
    rfl
  have h := orthogonalPullback_fourierConjugateSymbol A (positionSymbol Ω)
  rw [hm] at h
  exact h

theorem orthogonalPullback_dampedPositionOperator (A : Point d ≃ₗᵢ[ℝ] Point d)
    (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ) :
    orthogonalPullback A * dampedPositionOperator Ω τ hτ =
      dampedPositionOperator (orthogonalDomain A Ω) τ hτ * orthogonalPullback A := by
  have hm : ((dampedPositionSymbol Ω τ hτ).orthogonalPullback A).operator volume =
      (dampedPositionSymbol (orthogonalDomain A Ω) τ hτ).operator volume := by
    apply BoundedSymbol.operator_eq_of_symbol_eq
    intro x
    exact (dampedPositionFunction_orthogonalDomain A Ω τ x).symm
  have h := orthogonalPullback_fourierConjugateSymbol A (dampedPositionSymbol Ω τ hτ)
  have he : fourierConjugateSymbol ((dampedPositionSymbol Ω τ hτ).orthogonalPullback A) =
      dampedPositionOperator (orthogonalDomain A Ω) τ hτ := by
    unfold dampedPositionOperator fourierConjugateSymbol
    rw [hm]
  rw [he] at h
  exact h

theorem orthogonalPullback_radialKernel (A : Point d ≃ₗᵢ[ℝ] Point d)
    (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ) (k : RadialKernelKind) :
    orthogonalPullback A * k.operator Ω τ hτ =
      k.operator (orthogonalDomain A Ω) τ hτ * orthogonalPullback A := by
  cases k with
  | position => exact orthogonalPullback_positionProjection A Ω
  | damped => exact orthogonalPullback_dampedPositionOperator A Ω τ hτ

theorem scalarSourceWordOperator_orthogonal_covariance (A : Point d ≃ₗᵢ[ℝ] Point d)
    (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ) (xs : List β)
    (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind) :
    orthogonalPullback A * scalarSourceWordOperator Ω τ hτ xs f k =
      scalarSourceWordOperator (orthogonalDomain A Ω) τ hτ xs
        (fun x => (f x).orthogonalPullback A) k * orthogonalPullback A := by
  induction xs with
  | nil => simp only [scalarSourceWordOperator, List.map_nil, List.prod_nil, mul_one, one_mul]
  | cons x xs ih =>
    have hletter : orthogonalPullback A * ((f x).operator volume * (k x).operator Ω τ hτ) =
        ((f x).orthogonalPullback A).operator volume *
          (k x).operator (orthogonalDomain A Ω) τ hτ * orthogonalPullback A := by
      rw [← mul_assoc, orthogonalPullback_multiplier, mul_assoc,
        orthogonalPullback_radialKernel, ← mul_assoc]
    change orthogonalPullback A * (((f x).operator volume * (k x).operator Ω τ hτ) *
      scalarSourceWordOperator Ω τ hτ xs f k) = _
    rw [← mul_assoc, hletter]
    rw [mul_assoc (((f x).orthogonalPullback A).operator volume *
      (k x).operator (orthogonalDomain A Ω) τ hτ), ih]
    simp only [scalarSourceWordOperator, List.map_cons, List.prod_cons, mul_assoc]

theorem operatorTrace_orthogonal_conjugate (A : Point d ≃ₗᵢ[ℝ] Point d)
    (X : FreeL2 d →L[ℂ] FreeL2 d) (hX : IsTraceClass X) :
    IsTraceClass (orthogonalPullback A * X * orthogonalPullback A.symm) ∧
      operatorTrace (orthogonalPullback A * X * orthogonalPullback A.symm) = operatorTrace X := by
  refine ⟨(hX.comp_left _).comp_right _, ?_⟩
  have h := operatorTrace_cyclic (hX.comp_right (orthogonalPullback A.symm)) (orthogonalPullback A)
  simpa only [← ContinuousLinearMap.mul_def, mul_assoc, orthogonalPullback_inverse_mul,
    mul_one] using h

theorem scalarSourceRelativeTrace_orthogonal_invariant (A : Point d ≃ₗᵢ[ℝ] Point d)
    (Ω : Opens (Point d)) (τ : ℝ≥0) (hτ : 0 < τ) (xs : List β)
    (f : β → BoundedSymbol (Point d)) (k : β → RadialKernelKind)
    (ht : IsTraceClass (scalarSourceWordOperator Ω τ hτ xs f k)) :
    scalarSourceRelativeTrace (orthogonalDomain A Ω) τ hτ xs
      (fun x => (f x).orthogonalPullback A) k = scalarSourceRelativeTrace Ω τ hτ xs f k := by
  have he : scalarSourceWordOperator (orthogonalDomain A Ω) τ hτ xs
      (fun x => (f x).orthogonalPullback A) k =
      orthogonalPullback A * scalarSourceWordOperator Ω τ hτ xs f k * orthogonalPullback A.symm := by
    rw [scalarSourceWordOperator_orthogonal_covariance, mul_assoc,
      orthogonalPullback_mul_inverse, mul_one]
  have hi :
      (∫ ξ, scalarSourceFreeValue xs (fun x => (f x).orthogonalPullback A) ξ) =
      ∫ ξ, scalarSourceFreeValue xs f ξ := by
    change (∫ ξ, scalarSourceFreeValue xs f (A ξ)) = _
    exact A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding
      (scalarSourceFreeValue xs f)
  unfold scalarSourceRelativeTrace
  rw [he, (operatorTrace_orthogonal_conjugate A _ ht).2, orthogonalDomain_domainVolume, hi]

end HighDimensionalNeumannPolya
