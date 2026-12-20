module

public import HighDimensionalNeumannPolya.OrthogonalSourceTraces
public import HighDimensionalNeumannPolya.OriginalPolynomialGaussianError
public import HighDimensionalNeumannPolya.OriginalPolynomialWordIdentification

/-!
The actual orthogonal L² pullback is an isometric equivalence, and its
conjugation commutes with continuous functional calculus. The original
relative trace is invariant under simultaneous domain, operator and
symbol rotation. A literal three-weight numerator has the same covariance.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def orthogonalPullbackEquiv (A : Point d ≃ₗᵢ[ℝ] Point d) : FreeL2 d ≃ₗᵢ[ℂ] FreeL2 d where
  toFun := orthogonalPullback A
  invFun := orthogonalPullback A.symm
  left_inv f := by
    have h := congrArg (fun X : FreeL2 d →L[ℂ] FreeL2 d => X f) (orthogonalPullback_inverse_mul A)
    exact h
  right_inv f := by
    have h := congrArg (fun X : FreeL2 d →L[ℂ] FreeL2 d => X f) (orthogonalPullback_mul_inverse A)
    exact h
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := norm_orthogonalPullback A

theorem orthogonalPullbackEquiv_conjugate (A : Point d ≃ₗᵢ[ℝ] Point d)
    (X : FreeL2 d →L[ℂ] FreeL2 d) :
    (orthogonalPullbackEquiv A).conjStarAlgEquiv X =
      orthogonalPullback A * X * orthogonalPullback A.symm := by
  apply ContinuousLinearMap.ext
  intro f
  rfl

theorem continuous_orthogonalConjugate (A : Point d ≃ₗᵢ[ℝ] Point d) :
    Continuous ((orthogonalPullbackEquiv A).conjStarAlgEquiv) := by
  have he : ((orthogonalPullbackEquiv A).conjStarAlgEquiv :
      (FreeL2 d →L[ℂ] FreeL2 d) → (FreeL2 d →L[ℂ] FreeL2 d)) =
      fun X => orthogonalPullback A * X * orthogonalPullback A.symm := by
    funext X
    exact orthogonalPullbackEquiv_conjugate A X
  rw [he]
  exact (continuous_const.mul continuous_id).mul continuous_const

theorem cfc_orthogonal_conjugate (A : Point d ≃ₗᵢ[ℝ] Point d)
    (X : FreeL2 d →L[ℂ] FreeL2 d) (hX : IsSelfAdjoint X)
    {f : ℂ → ℂ} (hf : Continuous f) :
    cfc f (orthogonalPullback A * X * orthogonalPullback A.symm) =
      orthogonalPullback A * cfc f X * orthogonalPullback A.symm := by
  have h := StarAlgHomClass.map_cfc ((orthogonalPullbackEquiv A).conjStarAlgEquiv) f X
    hf.continuousOn (continuous_orthogonalConjugate A) hX.isStarNormal
    (IsSelfAdjoint.map ((orthogonalPullbackEquiv A).conjStarAlgEquiv) hX).isStarNormal
  simpa only [orthogonalPullbackEquiv_conjugate] using h.symm

theorem originalTestRelativeTrace_orthogonal_invariant
    (A : Point d ≃ₗᵢ[ℝ] Point d) (Ω : Opens (Point d))
    (X : FreeL2 d →L[ℂ] FreeL2 d) (hX : IsSelfAdjoint X) (b : Point d → ℝ)
    {f : ℝ → ℝ} (hf : Continuous f) (κ : ℝ)
    (ht : IsTraceClass (cfc (fun z : ℂ => (rescaledRealTest f κ z.re : ℂ)) X)) :
    originalTestRelativeTrace (orthogonalDomain A Ω)
      (orthogonalPullback A * X * orthogonalPullback A.symm) (fun ξ => b (A ξ)) f κ =
        originalTestRelativeTrace Ω X b f κ := by
  have hc : Continuous (fun z : ℂ => (rescaledRealTest f κ z.re : ℂ)) :=
    Complex.continuous_ofReal.comp (hf.comp (Complex.continuous_re.div_const _))
  have hi : (∫ ξ : Point d, (rescaledRealTest f κ (b (A ξ)) : ℂ)) =
      ∫ ξ : Point d, (rescaledRealTest f κ (b ξ) : ℂ) :=
    A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding
      (fun ξ : Point d => (rescaledRealTest f κ (b ξ) : ℂ))
  unfold originalTestRelativeTrace
  rw [cfc_orthogonal_conjugate A X hX hc, (operatorTrace_orthogonal_conjugate A _ ht).2,
    orthogonalDomain_domainVolume, hi]

def orthogonalThreeWeightNumerator (Ω : Opens (Point d)) (A : Point d ≃ₗᵢ[ℝ] Point d)
    (τ : ℝ≥0) (hτ : 0 < τ) (u v k : BoundedSymbol (Point d)) :
    FreeL2 d →L[ℂ] FreeL2 d :=
  let U := (u.orthogonalPullback A).operator volume
  let V := (v.orthogonalPullback A).operator volume
  let K := (k.orthogonalPullback A).operator volume
  threeWeightNumerator (positionProjection Ω) U V K (U * dampedPositionOperator Ω τ hτ * U)

theorem orthogonalThreeWeightNumerator_covariance (Ω : Opens (Point d))
    (A : Point d ≃ₗᵢ[ℝ] Point d) (τ : ℝ≥0) (hτ : 0 < τ)
    (u v k : BoundedSymbol (Point d)) :
    orthogonalThreeWeightNumerator (orthogonalDomain A Ω) A τ hτ u v k =
      orthogonalPullback A *
        threeWeightNumerator (positionProjection Ω) (u.operator volume)
          (v.operator volume) (k.operator volume)
          (u.operator volume * dampedPositionOperator Ω τ hτ * u.operator volume) *
        orthogonalPullback A.symm := by
  let φ := (orthogonalPullbackEquiv A).conjStarAlgEquiv
  have hm (m : BoundedSymbol (Point d)) :
      φ (m.operator volume) = (m.orthogonalPullback A).operator volume := by
    rw [orthogonalPullbackEquiv_conjugate, orthogonalPullback_multiplier, mul_assoc,
      orthogonalPullback_mul_inverse, mul_one]
  have hp : φ (positionProjection Ω) = positionProjection (orthogonalDomain A Ω) := by
    rw [orthogonalPullbackEquiv_conjugate, orthogonalPullback_positionProjection, mul_assoc,
      orthogonalPullback_mul_inverse, mul_one]
  have hs : φ (dampedPositionOperator Ω τ hτ) =
      dampedPositionOperator (orthogonalDomain A Ω) τ hτ := by
    rw [orthogonalPullbackEquiv_conjugate, orthogonalPullback_dampedPositionOperator, mul_assoc,
      orthogonalPullback_mul_inverse, mul_one]
  rw [← orthogonalPullbackEquiv_conjugate]
  change orthogonalThreeWeightNumerator (orthogonalDomain A Ω) A τ hτ u v k = φ _
  simp only [orthogonalThreeWeightNumerator, threeWeightNumerator, map_add, map_sub, map_mul,
    hm, hp, hs]

end HighDimensionalNeumannPolya
