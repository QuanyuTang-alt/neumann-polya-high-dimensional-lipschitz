module

public import HighDimensionalNeumannPolya.FiniteSpectralCountMeasurability
public import HighDimensionalNeumannPolya.FiniteCompressedAverageAssembly

/-!
Measurable real self-adjoint compressed families and an integrable
density discharge all count and signed-trace integrability premises
in the two-sign spectral tail estimate and four-sign pair estimate.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace HighDimensionalNeumannPolya

variable {P H K : Type*} [MeasurableSpace P]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [FiniteDimensional ℂ K]

theorem integral_compressedAbsoluteSpectralCount_le_signed_averages
    (μ : Measure P) {A : P → H →L[ℂ] H}
    (hA : Measurable A) (hreal : ∀ p, IsSelfAdjoint (A p))
    (C : K →L[ℂ] H) {ρ : P → ℝ} (hρ : Integrable ρ μ)
    (hρpos : ∀ p, 0 ≤ ρ p) {T : ℝ} (hT : 0 < T) :
    (∫ p, ρ p * (finiteAbsoluteSpectralCount (compressedResolvent (A p) C)
      (compressedResolvent_selfAdjoint (hreal p) C) T : ℝ) ∂μ) ≤
      ‖∫ p, (ρ p : ℂ) * operatorTrace
        (signedDampedResolvent (compressedResolvent (A p) C) T⁻¹ (-1)) ∂μ‖ +
      ‖∫ p, (ρ p : ℂ) * operatorTrace
        (signedDampedResolvent (compressedResolvent (A p) C) T⁻¹ 1) ∂μ‖ := by
  have hρc : Integrable (fun p => (ρ p : ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp hρ
  exact integral_finiteAbsoluteSpectralCount_le_signed_averages μ
    (fun p => compressedResolvent_selfAdjoint (hreal p) C) hρpos hT
    (integrable_density_finiteAbsoluteSpectralCount μ (measurable_compressedResolvent hA C)
      (fun p => compressedResolvent_selfAdjoint (hreal p) C) hρ hT.le)
    (integrable_density_signedCompressedTrace μ hA hreal C hρc
      (inv_nonneg.mpr hT.le) (by norm_num))
    (integrable_density_signedCompressedTrace μ hA hreal C hρc
      (inv_nonneg.mpr hT.le) (by norm_num))

variable {H₂ K₂ : Type*}
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
  [FiniteDimensional ℂ K₂]

theorem integral_positiveCompressedPairTrace_le_four_measured_signed_averages
    (μ : Measure P) {A : P → H →L[ℂ] H} {A₂ : P → H₂ →L[ℂ] H₂}
    (hA : Measurable A) (hA₂ : Measurable A₂)
    (hreal : ∀ p, IsSelfAdjoint (A p)) (hreal₂ : ∀ p, IsSelfAdjoint (A₂ p))
    (C : K →L[ℂ] H) (C₂ : K₂ →L[ℂ] H₂) (U : K₂ →L[ℂ] K)
    {ρ : P → ℝ} (hρ : Integrable ρ μ) (hρpos : ∀ p, 0 ≤ ρ p)
    {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ ∫ p, ρ p * (positiveCompressedPairTrace (compressedResolvent (A p) C)
      (compressedResolvent (A₂ p) C₂) U a).re ∂μ ∧
    (∫ p, ρ p * (positiveCompressedPairTrace (compressedResolvent (A p) C)
      (compressedResolvent (A₂ p) C₂) U a).re ∂μ) ≤
      (‖∫ p, (ρ p : ℂ) * signedCompressedPairTrace (compressedResolvent (A p) C)
          (compressedResolvent (A₂ p) C₂) U a (-1) (-1) ∂μ‖ +
        ‖∫ p, (ρ p : ℂ) * signedCompressedPairTrace (compressedResolvent (A p) C)
          (compressedResolvent (A₂ p) C₂) U a (-1) 1 ∂μ‖ +
        ‖∫ p, (ρ p : ℂ) * signedCompressedPairTrace (compressedResolvent (A p) C)
          (compressedResolvent (A₂ p) C₂) U a 1 (-1) ∂μ‖ +
        ‖∫ p, (ρ p : ℂ) * signedCompressedPairTrace (compressedResolvent (A p) C)
          (compressedResolvent (A₂ p) C₂) U a 1 1 ∂μ‖) / 4 := by
  have hρc : Integrable (fun p => (ρ p : ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp hρ
  apply integral_positiveCompressedPairTrace_le_four_signed_averages μ
    (fun p => compressedResolvent_selfAdjoint (hreal p) C)
    (fun p => compressedResolvent_selfAdjoint (hreal₂ p) C₂) U hρpos ha <;>
    exact integrable_density_signedCompressedPairTrace μ hA hA₂ hreal hreal₂
      C C₂ U hρc ha (by norm_num) (by norm_num)

end HighDimensionalNeumannPolya
