module

public import HighDimensionalNeumannPolya.L2Rotations
public import HighDimensionalNeumannPolya.WholeSpaceHeat

/-!
Orthogonal preimages preserve actual domain volume, position and heat
indicators, and the manuscript's relative heat mass. Gaussian invariance
and L² Fourier covariance are proved for the genuine Euclidean measures.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform ProbabilityTheory
open scoped NNReal ENNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)
open ComplexNeumann

variable {d : ℕ}

def orthogonalDomain (A : Point d ≃ₗᵢ[ℝ] Point d) (Ω : Opens (Point d)) :
    Opens (Point d) := ⟨A ⁻¹' (Ω : Set (Point d)), Ω.isOpen.preimage A.continuous⟩

theorem orthogonalDomain_volume (A : Point d ≃ₗᵢ[ℝ] Point d) (Ω : Opens (Point d)) :
    volume (orthogonalDomain A Ω : Set (Point d)) = volume (Ω : Set (Point d)) :=
  A.measurePreserving.measure_preimage_emb A.toHomeomorph.measurableEmbedding _

theorem orthogonalDomain_domainVolume (A : Point d ≃ₗᵢ[ℝ] Point d) (Ω : Opens (Point d)) :
    domainVolume (orthogonalDomain A Ω : Set (Point d)) = domainVolume (Ω : Set (Point d)) := by
  unfold domainVolume
  rw [orthogonalDomain_volume]

theorem positionIndicator_orthogonalDomain (A : Point d ≃ₗᵢ[ℝ] Point d)
    (Ω : Opens (Point d)) (x : Point d) :
    positionIndicator (orthogonalDomain A Ω) x = positionIndicator Ω (A x) := by
  by_cases hx : A x ∈ (Ω : Set (Point d)) <;> simp [positionIndicator, orthogonalDomain, hx]

theorem orthogonalDomain_domainIndicator (A : Point d ≃ₗᵢ[ℝ] Point d)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hrot : volume (orthogonalDomain A Ω : Set (Point d)) < ∞) :
    domainIndicator (orthogonalDomain A Ω) hrot = orthogonalPullback A (domainIndicator Ω hfinite) := by
  apply Lp.ext
  have h := A.measurePreserving.quasiMeasurePreserving.ae_eq_comp (domainIndicator_coeFn Ω hfinite)
  filter_upwards [domainIndicator_coeFn (orthogonalDomain A Ω) hrot,
    orthogonalPullback_coeFn A (domainIndicator Ω hfinite), h] with x hx hy hz
  simp only [Function.comp_apply] at hz
  rw [hx, hy, hz]
  by_cases hx : A x ∈ (Ω : Set (Point d)) <;> simp [realIndicator, orthogonalDomain, hx]

theorem orthogonal_stdGaussian_measurePreserving (A : Point d ≃ₗᵢ[ℝ] Point d) :
    MeasurePreserving A (stdGaussian (Point d)) (stdGaussian (Point d)) :=
  ⟨A.continuous.measurable, stdGaussian_map A⟩

theorem heatPositionIndicator_orthogonalDomain (A : Point d ≃ₗᵢ[ℝ] Point d)
    (Ω : Opens (Point d)) (s : ℝ≥0) (x : Point d) :
    heatPositionIndicator (orthogonalDomain A Ω) s x = heatPositionIndicator Ω s (A x) := by
  unfold heatPositionIndicator gaussianTranslatedIndicator
  simp_rw [positionIndicator_orthogonalDomain]
  have he (z : Point d) : A (x + heatDisplacement s z) = A x + heatDisplacement s (A z) := by
    simp only [map_add, heatDisplacement, map_smul]
  simp_rw [he]
  exact (orthogonal_stdGaussian_measurePreserving A).integral_comp
    A.toHomeomorph.measurableEmbedding (fun z => positionIndicator Ω (A x + heatDisplacement s z))

theorem dampedPositionFunction_orthogonalDomain (A : Point d ≃ₗᵢ[ℝ] Point d)
    (Ω : Opens (Point d)) (τ : ℝ≥0) (x : Point d) :
    dampedPositionFunction (orthogonalDomain A Ω) τ x = dampedPositionFunction Ω τ (A x) := by
  rw [dampedPositionFunction, positionIndicator_orthogonalDomain,
    heatPositionIndicator_orthogonalDomain]
  rfl

theorem heatPairing_orthogonalPullback (A : Point d ≃ₗᵢ[ℝ] Point d)
    (s : ℝ≥0) (f : FreeL2 d) :
    heatPairing s (orthogonalPullback A f) = heatPairing s f := by
  unfold heatPairing
  rw [fourier_orthogonalPullback]
  calc
    _ = ∫ ξ, heatSymbol s (A ξ) * ‖(𝓕 f) (A ξ)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [orthogonalPullback_coeFn A (𝓕 f)] with ξ hξ
      rw [hξ]
      simp only [heatSymbol, A.norm_map]
    _ = _ := A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding
      (fun ξ => heatSymbol s ξ * ‖(𝓕 f) ξ‖ ^ 2)

theorem normalizedHeatLoss_orthogonalDomain (A : Point d ≃ₗᵢ[ℝ] Point d)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hrot : volume (orthogonalDomain A Ω : Set (Point d)) < ∞) (s : ℝ≥0) :
    normalizedHeatLoss (orthogonalDomain A Ω) hrot s = normalizedHeatLoss Ω hfinite s := by
  rw [normalizedHeatLoss, orthogonalDomain_domainVolume,
    orthogonalDomain_domainIndicator A Ω hfinite hrot, heatPairing_orthogonalPullback]
  rfl

theorem relativeHeatMass_orthogonalDomain (A : Point d ≃ₗᵢ[ℝ] Point d)
    (Ω : Opens (Point d)) (hfinite : volume (Ω : Set (Point d)) < ∞)
    (hrot : volume (orthogonalDomain A Ω : Set (Point d)) < ∞) :
    relativeHeatMass (orthogonalDomain A Ω) hrot = relativeHeatMass Ω hfinite := by
  rw [relativeHeatMass, orthogonalDomain_domainVolume, normalizedHeatLoss_orthogonalDomain]
  rfl

end HighDimensionalNeumannPolya
