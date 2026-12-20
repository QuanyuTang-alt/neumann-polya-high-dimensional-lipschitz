module

public import HighDimensionalNeumannPolya.FiniteSourceSharedResolvent
public import HighDimensionalNeumannPolya.UniformResolventErrorAlgebra

/-!
The common resolvent trace error of a finite source sum has a uniform
polynomial bound. The cardinality loss is at most quadratic.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace NNReal ENNReal

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

theorem uniformSignedResolventErrorConstant_cardinality_le {Q K Λ₀ h : ℝ}
    (hQ : 0 ≤ Q) (hK : 0 ≤ K) (hΛ₀ : 0 < Λ₀) (hh : 0 ≤ h) :
    uniformSignedResolventErrorConstant (h * Q) K Λ₀ ≤
      (1 + h) ^ 2 * uniformSignedResolventErrorConstant Q K Λ₀ := by
  have hlin : h ≤ (1 + h) ^ 2 := by nlinarith
  have hquad : h ^ 2 ≤ (1 + h) ^ 2 := by nlinarith
  have hcoef : 0 ≤ 2 * Λ₀⁻¹ * K * Q ^ 2 := by positivity
  have h₁ := mul_le_mul_of_nonneg_right hlin hQ
  have h₂ := mul_le_mul_of_nonneg_right hquad hcoef
  unfold uniformSignedResolventErrorConstant
  nlinarith only [h₁, h₂]

variable {d : ℕ} {ι : Type*}

set_option maxHeartbeats 1000000 in
theorem finiteSourceShared_uniform_weighted_trace_error
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    {τ : ℝ≥0} (hτ : 0 < τ) {ε : ℝ≥0} {t Λ Λ₀ Q K M u : ℝ}
    (s : Finset ι) (a x : ι → SupportedComplexSourceFactor ε t d)
    (h f v : SupportedComplexSourceFactor ε t d)
    (hΛ₀ : 0 < Λ₀) (hΛ : Λ₀ ≤ Λ) (hQ : 0 ≤ Q) (hK : 0 ≤ K)
    (hM : 0 ≤ M) (hu : 0 < u) (hu1 : u ≤ 1) (n : ℕ)
    (hmass : 0 ≤ relativeHeatMass Ω hfinite)
    (he : ∀ m ∈ s, SourceFiniteProductEstimates Ω hfinite hτ (a m) (x m) h f v
      (Q * (1 + M) ^ 10 * u⁻¹ ^ 10 * Real.exp (-sourceColumnWordRate ε * (n : ℝ))))
    (hT : IsUnit (1 - (Λ⁻¹ : ℂ) • ∑ m ∈ s, sourceThreeWeightNumerator Ω hτ (a m) (x m) h))
    (hν : IsUnit (1 - (Λ⁻¹ : ℂ) • ∑ m ∈ s, threeWeightReference
      ((a m).symbol.operator volume) ((x m).symbol.operator volume) (h.symbol.operator volume)))
    (hG : relativeResolvent ((Λ⁻¹ : ℂ) • ∑ m ∈ s, threeWeightReference
      ((a m).symbol.operator volume) ((x m).symbol.operator volume) (h.symbol.operator volume)) =
        1 + v.symbol.operator volume)
    (hF : IsUnit (1 + f.symbol.operator volume))
    (hR : ‖Ring.inverse (1 + f.symbol.operator volume) *
      relativeResolvent ((Λ⁻¹ : ℂ) • ∑ m ∈ s, sourceThreeWeightNumerator Ω hτ (a m) (x m) h) *
        Ring.inverse (1 + f.symbol.operator volume)‖ ≤ K * u⁻¹) :
    let R := relativeResolvent
      ((Λ⁻¹ : ℂ) • ∑ m ∈ s, sourceThreeWeightNumerator Ω hτ (a m) (x m) h)
    let P := positionProjection Ω
    IsTraceClass (R - 1 - P * v.symbol.operator volume * P) ∧
      operatorTrace (R - 1 - P * v.symbol.operator volume * P) =
        operatorTrace (R - 1) - (domainVolume (Ω : Set (Point d)) : ℂ) *
          ∫ ξ, v.factor.value (physicalMomentum ξ) ∧
      ‖operatorTrace (R - 1 - P * v.symbol.operator volume * P)‖ ≤
        Λ⁻¹ * uniformSignedResolventErrorConstant Q K Λ₀ * (1 + (s.card : ℝ)) ^ 2 *
          (1 + M) ^ 20 * u⁻¹ ^ 21 * Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
            relativeHeatMass Ω hfinite := by
  have hΛpos := hΛ₀.trans_le hΛ
  have hnorm : ‖(Λ⁻¹ : ℂ)‖ = Λ⁻¹ := by
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΛpos]
  obtain ⟨hTC, htr, hb⟩ := finiteSourceShared_weighted_trace_error Ω hfinite hτ s a x h f v
    (by positivity) (mul_nonneg hK (inv_nonneg.mpr hu.le)) hmass he (Λ⁻¹ : ℂ)
      hT hν hG hF hR
  refine ⟨hTC, htr, hb.trans ?_⟩
  rw [hnorm]
  have hp := uniform_signed_resolvent_error_algebra
    (mul_nonneg (Nat.cast_nonneg s.card) hQ) hK
    (inv_nonneg.mpr hΛpos.le) (inv_le_inv₀ hΛpos hΛ₀ |>.mpr hΛ)
    (by linarith : 1 ≤ 1 + M) (inverse_boundary_parameter_ge_one hu hu1)
    (Real.exp_pos _).le (sourceColumnWord_exp_le_one ε n)
  have hscale := uniformSignedResolventErrorConstant_cardinality_le hQ hK hΛ₀
    (Nat.cast_nonneg s.card)
  have hpoly :
      (Λ⁻¹ * (s.card * (Q * (1 + M) ^ 10 * u⁻¹ ^ 10 *
        Real.exp (-sourceColumnWordRate ε * (n : ℝ)))) +
        2 * Λ⁻¹ ^ 2 * (K * u⁻¹) * (s.card * (Q * (1 + M) ^ 10 * u⁻¹ ^ 10 *
          Real.exp (-sourceColumnWordRate ε * (n : ℝ)))) ^ 2) ≤
        Λ⁻¹ * uniformSignedResolventErrorConstant (s.card * Q) K Λ₀ *
          (1 + M) ^ 20 * u⁻¹ ^ 21 * Real.exp (-sourceColumnWordRate ε * (n : ℝ)) := by
    dsimp only at hp
    simpa only [uniformSignedResolventErrorConstant, mul_assoc] using hp
  calc
    _ ≤ Λ⁻¹ * uniformSignedResolventErrorConstant (s.card * Q) K Λ₀ *
        (1 + M) ^ 20 * u⁻¹ ^ 21 * Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
          relativeHeatMass Ω hfinite := mul_le_mul_of_nonneg_right hpoly hmass
    _ ≤ Λ⁻¹ * ((1 + (s.card : ℝ)) ^ 2 * uniformSignedResolventErrorConstant Q K Λ₀) *
        (1 + M) ^ 20 * u⁻¹ ^ 21 * Real.exp (-sourceColumnWordRate ε * (n : ℝ)) *
          relativeHeatMass Ω hfinite := by gcongr
    _ = _ := by ring

end HighDimensionalNeumannPolya
