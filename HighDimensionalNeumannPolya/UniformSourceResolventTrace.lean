module

public import HighDimensionalNeumannPolya.UniformResolventErrorAlgebra

/-!
An actual relative-resolvent trace estimate, including trace class and
the classical scalar integral, with a uniform polynomial error bound.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

structure SourceRelativeResolventTraceEstimate
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t : ℝ}
    (a x h v : SupportedComplexSourceFactor ε t d) (Λ error : ℝ) : Prop where
  traceClass : IsTraceClass
    (relativeResolvent ((Λ⁻¹ : ℂ) • sourceThreeWeightNumerator Ω hτ a x h) -
      1 - positionProjection Ω * v.symbol.operator volume * positionProjection Ω)
  trace_identity : operatorTrace
      (relativeResolvent ((Λ⁻¹ : ℂ) • sourceThreeWeightNumerator Ω hτ a x h) -
        1 - positionProjection Ω * v.symbol.operator volume * positionProjection Ω) =
    operatorTrace
      (relativeResolvent ((Λ⁻¹ : ℂ) • sourceThreeWeightNumerator Ω hτ a x h) - 1) -
        (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ, v.factor.value (physicalMomentum ξ)
  trace_bound : ‖operatorTrace
      (relativeResolvent ((Λ⁻¹ : ℂ) • sourceThreeWeightNumerator Ω hτ a x h) -
        1 - positionProjection Ω * v.symbol.operator volume * positionProjection Ω)‖ ≤ error

set_option maxHeartbeats 800000 in
theorem sourceFiniteProductEstimates_uniform_resolvent_trace_error
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t Λ Λ₀ Q K M u : ℝ}
    (a x h f v : SupportedComplexSourceFactor ε t d)
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hM : 0 ≤ M) (hu : 0 < u) (hu1 : u ≤ 1) (n : ℕ)
    (hmass : 0 ≤ relativeHeatMass Ω hfinite)
    (he : SourceFiniteProductEstimates Ω hfinite hτ a x h f v
      (Q * (1 + M) ^ 10 * u⁻¹ ^ 10 * Real.exp (-sourceColumnWordRate ε * (n : ℝ))))
    (hTunit : IsUnit (1 - (Λ⁻¹ : ℂ) • sourceThreeWeightNumerator Ω hτ a x h))
    (hνunit : IsUnit (1 - (Λ⁻¹ : ℂ) • threeWeightReference (a.symbol.operator volume)
      (x.symbol.operator volume) (h.symbol.operator volume)))
    (hG : relativeResolvent ((Λ⁻¹ : ℂ) • threeWeightReference (a.symbol.operator volume)
      (x.symbol.operator volume) (h.symbol.operator volume)) = 1 + v.symbol.operator volume)
    (hF : IsUnit (1 + f.symbol.operator volume))
    (hweighted : ‖Ring.inverse (1 + f.symbol.operator volume) *
      relativeResolvent ((Λ⁻¹ : ℂ) • sourceThreeWeightNumerator Ω hτ a x h) *
        Ring.inverse (1 + f.symbol.operator volume)‖ ≤ K * u⁻¹) :
    SourceRelativeResolventTraceEstimate Ω hfinite hτ a x h v Λ
      (Λ⁻¹ * uniformSignedResolventErrorConstant Q K Λ₀ *
        (1 + M) ^ 20 * u⁻¹ ^ 21 * Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
          relativeHeatMass Ω hfinite) := by
  have hΛpos : 0 < Λ := hΛ₀.trans_le hΛ
  have hnorm : ‖(Λ⁻¹ : ℂ)‖ = Λ⁻¹ := by
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΛpos]
  obtain ⟨hTC, htr, hbound⟩ := sourceFiniteProductEstimates_resolvent_trace_error
    Ω hfinite hτ a x h f v (mul_nonneg hK (inv_nonneg.mpr hu.le)) hmass he
    (Λ⁻¹ : ℂ) hTunit hνunit hG hF hweighted
  refine ⟨hTC, htr, hbound.trans ?_⟩
  rw [hnorm]
  have hp := uniform_signed_resolvent_error_algebra hQ hK
    (inv_nonneg.mpr hΛpos.le) (inv_le_inv₀ hΛpos hΛ₀ |>.mpr hΛ)
    (by linarith : 1 ≤ 1 + M) (inverse_boundary_parameter_ge_one hu hu1)
    (Real.exp_pos _).le (sourceColumnWord_exp_le_one ε n)
  exact (mul_le_mul_of_nonneg_right hp hmass).trans_eq (by
    unfold uniformSignedResolventErrorConstant
    rfl)

end HighDimensionalNeumannPolya
