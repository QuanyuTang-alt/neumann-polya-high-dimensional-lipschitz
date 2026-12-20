module

public import HighDimensionalNeumannPolya.FrequencyProjection

/-!
The momentum kernel of an actual position multiplier.
All integrals in this file use mathlib's `2π` Fourier convention.
-/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace FourierTransform
open scoped FourierTransform ENNReal NNReal InnerProductSpace

namespace HighDimensionalNeumannPolya

open NeumannProduct (Point)

variable {d : ℕ}

def forwardPhase (y ξ : Point d) : ℂ := Real.fourierChar (-⟪y, ξ⟫_ℝ)

theorem norm_forwardPhase (y ξ : Point d) : ‖forwardPhase y ξ‖ = 1 :=
  Circle.norm_coe _

theorem continuous_forwardPhase (ξ : Point d) :
    Continuous (fun y => forwardPhase y ξ) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)

theorem inversePhase_mul_forwardPhase (y ξ η : Point d) :
    ((Real.fourierChar ⟪y, η⟫_ℝ : Circle) : ℂ) * forwardPhase y ξ =
      forwardPhase y (ξ - η) := by
  change ((Real.fourierChar ⟪y, η⟫_ℝ : Circle) : ℂ) *
    ((Real.fourierChar (-⟪y, ξ⟫_ℝ) : Circle) : ℂ) =
    ((Real.fourierChar (-⟪y, ξ - η⟫_ℝ) : Circle) : ℂ)
  rw [← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul]
  congr 2
  rw [inner_sub_right]
  ring

theorem integrable_forwardModulation {q : Point d → ℂ} (hq : Integrable q)
    (ξ : Point d) : Integrable (fun y => forwardPhase y ξ * q y) := by
  apply hq.norm.mono'
  · exact (continuous_forwardPhase ξ).aestronglyMeasurable.mul hq.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => by
      rw [norm_mul, norm_forwardPhase, one_mul]

theorem inverseFourier_forwardModulation (q : Point d → ℂ) (ξ η : Point d) :
    𝓕⁻ (fun y => forwardPhase y ξ * q y) η = 𝓕 q (ξ - η) := by
  rw [Real.fourierInv_eq, Real.fourier_eq]
  change (∫ y, ((Real.fourierChar ⟪y, η⟫_ℝ : Circle) : ℂ) *
      (forwardPhase y ξ * q y)) = ∫ y, forwardPhase y (ξ - η) * q y
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    exact (mul_assoc _ _ _).symm.trans
      (congrArg (fun z : ℂ => z * q y) (inversePhase_mul_forwardPhase y ξ η))

theorem fourier_mul_inverseFourier {q f : Point d → ℂ}
    (hq : Integrable q) (hf : Integrable f) (ξ : Point d) :
    𝓕 (fun y => q y * 𝓕⁻ f y) ξ = ∫ η, 𝓕 q (ξ - η) * f η := by
  change (∫ y, forwardPhase y ξ * (q y * 𝓕⁻ f y)) = _
  calc
    _ = ∫ y, (forwardPhase y ξ * q y) * 𝓕⁻ f y := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun _ => (mul_assoc _ _ _).symm
    _ = ∫ η, 𝓕⁻ (fun y => forwardPhase y ξ * q y) η * f η :=
      inverseFourierIntegral_mul_swap hf (integrable_forwardModulation hq ξ)
    _ = _ := by simp_rw [inverseFourier_forwardModulation]

namespace ComplexNeumann

def positionIndicator (Ω : Opens (Point d)) : Point d → ℂ :=
  (Ω : Set (Point d)).indicator (fun _ => (1 : ℂ))

theorem integrable_positionIndicator (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) :
    Integrable (positionIndicator Ω) :=
  (integrable_indicator_iff Ω.isOpen.measurableSet).mpr
    (integrableOn_const hfinite.ne)

def positionKernel (Ω : Opens (Point d)) (ξ η : Point d) : ℂ :=
  𝓕 (positionIndicator Ω) (ξ - η)

theorem positionMultiplier_inverseFourier_coeFn (Ω : Opens (Point d))
    (f : FreeL2 d) (hf : Integrable (f : Point d → ℂ)) :
    positionMultiplier Ω (𝓕⁻ f) =ᵐ[volume]
      (fun y => positionIndicator Ω y * 𝓕⁻ (f : Point d → ℂ) y) := by
  filter_upwards [positionMultiplier_coeFn Ω (𝓕⁻ f),
    inverseFourierL2_ae_eq_integral f hf] with y hm hi
  rw [hm]
  by_cases h : y ∈ (Ω : Set (Point d)) <;> simp [positionIndicator, h, hi]

theorem integrable_positionMultiplier_inverseFourier (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (f : FreeL2 d) (hf : Integrable (f : Point d → ℂ)) :
    Integrable (positionMultiplier Ω (𝓕⁻ f) : Point d → ℂ) := by
  have hi : Integrable (fun y => positionIndicator Ω y *
      𝓕⁻ (f : Point d → ℂ) y) :=
    (integrable_positionIndicator Ω hfinite).mul_bdd
      (continuous_inverseFourierIntegral hf).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.fourierInv_eq_fourier_neg]
        exact Real.norm_fourier_le_integral_norm _ _)
  exact hi.congr (positionMultiplier_inverseFourier_coeFn Ω f hf).symm

theorem positionProjection_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞)
    (f : FreeL2 d) (hf : Integrable (f : Point d → ℂ)) :
    positionProjection Ω f =ᵐ[volume]
      (fun ξ => ∫ η, positionKernel Ω ξ η * f η) := by
  rw [positionProjection_apply]
  refine (fourierL2_ae_eq_integral _
    (integrable_positionMultiplier_inverseFourier Ω hfinite f hf)).trans ?_
  exact Filter.Eventually.of_forall fun ξ => by
    calc
      _ = 𝓕 (fun y => positionIndicator Ω y * 𝓕⁻ (f : Point d → ℂ) y) ξ :=
        Real.fourier_congr_ae (positionMultiplier_inverseFourier_coeFn Ω f hf) ξ
      _ = _ := fourier_mul_inverseFourier (integrable_positionIndicator Ω hfinite) hf ξ

theorem positionProjection_coefficient_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (f : frequencySpace (d := d) R) :
    positionProjection Ω f.val =ᵐ[volume]
      (fun ξ => ∫ η, positionKernel Ω ξ η * f.val η) :=
  positionProjection_kernel Ω hfinite f.val
    (frequency_integrable (frequencySpace_hasSupport f))

theorem coefficientGram_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (f : frequencySpace (d := d) R) :
    (FrozenTrial.gram (coefficientRestriction Ω R) f).val =ᵐ[volume]
      (Metric.closedBall 0 (R : ℝ)).indicator
        (fun ξ => ∫ η, positionKernel Ω ξ η * f.val η) := by
  rw [coefficientGram_eq_projection]
  filter_upwards [frequencyProjection_coeFn R (positionProjection Ω f.val),
    positionProjection_coefficient_kernel Ω hfinite R f] with ξ hp hk
  change (frequencyProjection R (positionProjection Ω f.val)).val ξ = _
  rw [hp]
  by_cases h : ξ ∈ Metric.closedBall 0 (R : ℝ) <;> simp [h, hk]

theorem weightedGram_kernel (Ω : Opens (Point d))
    (hfinite : volume (Ω : Set (Point d)) < ∞) (R : ℝ≥0)
    (k : FrequencyWeight d R) (f : frequencySpace (d := d) R) :
    (FrozenTrial.gram (weightedRestriction Ω R k) f).val =ᵐ[volume]
      (Metric.closedBall 0 (R : ℝ)).indicator
        (fun ξ => (k.symbol ξ : ℂ) *
          ∫ η, positionKernel Ω ξ η * (k.symbol η : ℂ) * f.val η) := by
  have hg := FrozenTrial.gram_composition (coefficientRestriction Ω R)
    k.operator k.operator_selfAdjoint
  change (FrozenTrial.gram ((coefficientRestriction Ω R).comp k.operator) f).val =ᵐ[volume] _
  rw [hg]
  have hint (ξ : Point d) :
      (∫ η, positionKernel Ω ξ η * (k.operator f).val η) =
        ∫ η, positionKernel Ω ξ η * (k.symbol η : ℂ) * f.val η := by
    apply integral_congr_ae
    filter_upwards [k.operator_coeFn f] with η hk
    rw [hk, mul_assoc]
  filter_upwards [k.operator_coeFn
      (FrozenTrial.gram (coefficientRestriction Ω R) (k.operator f)),
    coefficientGram_kernel Ω hfinite R (k.operator f)] with ξ hk hp
  change (k.operator (FrozenTrial.gram (coefficientRestriction Ω R) (k.operator f))).val ξ = _
  rw [hk, hp]
  by_cases h : ξ ∈ Metric.closedBall 0 (R : ℝ)
  · simp only [Set.indicator_of_mem h, hint]
  · simp [h]

end ComplexNeumann

end HighDimensionalNeumannPolya
